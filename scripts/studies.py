#!/usr/bin/env python3
"""The manifest of the simulation and data studies (`studies/manifest.json`), and a rerun command.

One manifest row per saved output (and per script without one): the script, its arguments, the seeds seen in its
source, a hash of the output (`sha`), the commit whose copy of the repo gives the saved output, and what a rerun showed.

  python3 scripts/studies.py --check                 every script and saved output has a row (CI)
  python3 scripts/studies.py ci                      rerun the quick reference rows ("ci": true) on the working files; they must be identical
  python3 scripts/studies.py show blup-price         one row in words, with the short reference
  python3 scripts/studies.py rerun blup-price        rerun on the recorded commit, compare with the saved output
  python3 scripts/studies.py save my-study.js 400            run a committed script at HEAD, save its output and add its row
        [--as NAME]  name of the output (default: the script's)   [-- --flag ...]  flags for the study itself
  python3 scripts/studies.py rerun blup-price --at HEAD      the same script and arguments on another commit
        [--at WORK]  the files as they are now (uncommitted changes included)
        [--limit S]  stop after S seconds (default 600)   [--keep FILE]  write the new output there   [--record]  store the result

A rerun works in a temporary copy (git archive), so it never touches a saved output. Rows are compared character for
character, except lines that only print the running time ("(12 s)") and the engine commit in the runner's
"Reference: ..." line. `commit` is "verified" when a rerun gave the saved
output, "saved" when `save` made the output on that commit, "inferred" when it is only the commit that last changed the
output (renames followed), "no saved output" when there is none.
Statuses: identical / different / timeout (ran out of time: untested, not "fine") / failed / no-output (nothing saved).
"""
import argparse, difflib, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUNS, MANIFEST = ROOT / 'studies/runs', ROOT / 'studies/manifest.json'
LOCAL_DATA = ['studies/data/lgpif', 'studies/data/rma', 'studies/data/swbus']  # not in git: downloaded (see the scripts' headers)
TIMING = re.compile(r'^\s*\(\d+(\.\d+)? s\)\s*$')
NUM = re.compile(r'[-−+]?\d+(?:\.\d+)?(?:e[-+]?\d+)?')


def git(*a, **k):
    return subprocess.run(['git', *a], cwd=ROOT, capture_output=True, text=True, check=True, **k).stdout


def load():
    return json.loads(MANIFEST.read_text(encoding='utf8'))


def save(rows):
    rows.sort(key=lambda r: (r['script'], r['out'] or ''))
    MANIFEST.write_text('[\n' + ',\n'.join(json.dumps(r, ensure_ascii=False) for r in rows) + '\n]\n', encoding='utf8')


def digest(out):
    return hashlib.sha256((RUNS / f'{out}.out.txt').read_bytes()).hexdigest()[:12]


def key(r):
    return r['out'] or r['script']


def sandbox(at, dest):
    """A copy of the repo's code and data at a commit (or the working files) in dest."""
    dest.mkdir(parents=True)
    if at == 'WORK':
        for d in ('app', 'studies', 'scripts', 'paper'):
            shutil.copytree(ROOT / d, dest / d, symlinks=True, ignore=shutil.ignore_patterns('lgpif', 'rma', 'swbus', '__pycache__'))
    else:
        have = [d for d in ('app', 'studies', 'scripts', 'paper') if git('ls-tree', '--name-only', at, d).strip()]
        p = subprocess.Popen(['git', 'archive', at, *have], cwd=ROOT, stdout=subprocess.PIPE)
        subprocess.run(['tar', 'x', '-C', str(dest)], stdin=p.stdout, check=True)
        if p.wait():
            raise RuntimeError(f'git archive {at} failed')
    for d in LOCAL_DATA:
        if (ROOT / d).is_dir() and not (dest / d).exists():
            (dest / d).parent.mkdir(parents=True, exist_ok=True)
            os.symlink(ROOT / d, dest / d)


def normal(text):
    return '\n'.join(l.rstrip() for l in text.strip('\n').split('\n') if not TIMING.match(l))


REF = re.compile(r'^Reference: .*$', re.M)


def compare(saved, new):
    """None if identical, else a short description of the difference. The engine commit in the reference line may differ,
    its seed, arguments and data not; outputs from before the library have no such line."""
    ra, rb = REF.search(saved), REF.search(new)
    bare = lambda m: re.sub(r', engine \w+\+?', '', m[0])
    if ra and (not rb or bare(ra) != bare(rb)):
        return f'the reference line differs: "{rb[0] if rb else "none"}"'
    saved, new = REF.sub('', saved), REF.sub('', new)
    a, b = normal(saved).split('\n'), normal(new).split('\n')
    if a == b:
        return None
    ch = sum(1 for l in difflib.ndiff(a, b) if l[:2] == '- ') if len(a) < 3000 else sum(x != y for x, y in zip(a, b))
    msg = f'{ch} of {len(a)} lines'
    num = lambda s: float(s.replace('−', '-'))
    na, nb = [NUM.findall(l) for l in a], [NUM.findall(l) for l in b]
    if [NUM.sub('#', l) for l in a] == [NUM.sub('#', l) for l in b]:
        d = max((abs(num(x) - num(y)) / max(abs(num(x)), abs(num(y)), 1e-300) for p, q in zip(na, nb) for x, y in zip(p, q)
                 if num(x) != num(y)), default=0)
        msg += f', same text, numbers differ by at most {d:.2g} (relative)'
    else:
        msg += ', text or layout differs' if len(a) == len(b) else f', {len(b)} lines now'
    return msg


def execute(row, at, limit=600, jobs=None):
    """Run a manifest row on a commit in a temporary copy. Returns (status, detail, seconds, output)."""
    tmp = Path(tempfile.mkdtemp(prefix='study-'))
    try:
        box = tmp / 'repo'
        sandbox(at, box)
        d = box / 'studies/runs'
        if not (d / row['script']).exists():
            d = box / 'studies'  # before the move into runs/ (7943961)
        script = d / row['script']
        if not script.exists():
            return 'failed', f'{row["script"]} does not exist at {at}', 0, ''
        own = d / f'{row["out"]}.out.txt' if row['out'] else None
        if own and own.exists():
            own.unlink()  # so that a script that writes its own file is seen to have done so
        base = ['node'] if script.suffix == '.js' else ['python3']
        env = dict(os.environ, STUDY_COMMIT=at if at == 'WORK' else git('rev-parse', '--short=7', at).strip())
        src, text, t0 = script.read_text(encoding='utf8'), '', time.time()
        extra = [f'--jobs={jobs}'] if jobs and script.suffix == '.js' and re.search(r'--jobs|\bL\.args\(|lib\.args\(', src) else []
        for args in row.get('runs') or [[]]:
            left = limit - (time.time() - t0)
            p = subprocess.Popen([*base, str(script), *args, *extra], cwd=box, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                 text=True, encoding='utf8', start_new_session=True)
            try:
                o, e = p.communicate(timeout=max(left, 0.1))
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, 9)
                p.communicate()
                return 'timeout', f'stopped after {limit:.0f} s', time.time() - t0, text
            text += o
            if p.returncode:
                err = [l for l in e.strip().split('\n') if 'Error' in l] or e.strip().split('\n')
                return 'failed', err[0][:200], time.time() - t0, text
        secs = time.time() - t0
        if own and own.exists():
            text = own.read_text(encoding='utf8')
        if not own:
            return 'no-output', 'runs; no saved output to compare with', secs, text
        diff = compare((RUNS / f'{row["out"]}.out.txt').read_text(encoding='utf8'), text)
        return ('different', diff, secs, text) if diff else ('identical', '', secs, text)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def save_run(script, args, name, limit):
    """Run a committed script at HEAD, save what it prints, add its manifest row. Never replaces a saved output."""
    name = name or Path(script).stem
    if not re.fullmatch(r'[\w.-]+', name):
        print('--as takes a plain name (letters, digits, . _ -)')
        return 1
    out, src = RUNS / f'{name}.out.txt', RUNS / Path(script).name
    dirty = git('status', '--porcelain', '--', 'app', 'studies/runs/lib.js', str(src)).strip()
    if dirty:
        print(f'commit first (the output must belong to a commit):\n{dirty}')
        return 1
    if subprocess.run(['git', 'merge-base', '--is-ancestor', 'HEAD', 'origin/main'], cwd=ROOT).returncode:
        print('push first: a rebase would change the commit the output is named after')
        return 1
    if out.exists():
        print(f'{out.name} exists: a saved output is the record. Use --as another-name.')
        return 1
    row, sha = {'out': None, 'script': src.name, 'runs': [args]}, git('rev-parse', '--short=7', 'HEAD').strip()  # fixed now: HEAD may move during the run
    st, detail, secs, text = execute(row, sha, limit)
    if st != 'no-output':
        print(f'{st}: {detail}')
        return 1
    ref = re.search(r'^Reference: (\S+), seed (.*?), engine (\w+)', text, re.M)
    out.write_text(text, encoding='utf8')
    rows = [r for r in load() if not (r['out'] is None and r['script'] == src.name)]
    rows.append({'out': name, **{k: row[k] for k in ('script', 'runs')}, 'S': [ref[1]] if ref and ref[1][:1] == 'S' else [], 'seed': ref[2] if ref else '',
                 'commit': sha, 'basis': 'saved', 'sha': digest(name)})
    save(rows)
    print(f'saved {out.relative_to(ROOT)} ({secs:.0f} s)' + (f'\n{ref[0]}' if ref else '; no reference line: S-number and seed are missing in the manifest'))
    return 0


def check():
    rows, bad = load(), []
    outs, scripts = [r['out'] for r in rows if r['out']], {r['script'] for r in rows}
    for f in sorted(RUNS.iterdir()):
        if f.name.endswith('.out.txt'):
            n = outs.count(f.name[:-8])
            if n != 1:
                bad.append(f'{f.name}: {n} rows in studies/manifest.json')
        elif f.suffix in ('.js', '.py') and f.name not in scripts:
            bad.append(f'{f.name}: no row in studies/manifest.json')
    for r in rows:
        if not (RUNS / r['script']).exists() or (r['out'] and not (RUNS / f'{r["out"]}.out.txt').exists()):
            bad.append(f'{key(r)}: the script or the output is gone')
        elif r['out']:
            if r.get('sha') != digest(r['out']):
                bad.append(f'{key(r)}: the saved output is not the one recorded (sha); a saved output is never edited')
            ref = re.search(r'^Reference: (.*)$', (RUNS / f'{r["out"]}.out.txt').read_text(encoding='utf8'), re.M)
            for x in ([f'engine {r["commit"]}', *([f'seed {r["seed"]}'] if r.get('seed') else []), *r.get('S', []), *(['args ' + ' '.join(r['runs'][0])] if r['runs'][0] else [])] if ref else []):
                if x not in ref[1]:
                    bad.append(f'{key(r)}: "{x}" is not in the output\'s Reference line')
    print('\n'.join(bad) or f'studies.py: {len(rows)} rows cover every script and saved output')
    return 1 if bad else 0


def ci(limit=120):
    """The guard: the rows marked "ci" give their saved output on the code as it is now, or a fit changed its meaning."""
    bad, rows = 0, [r for r in load() if r.get('ci')]
    if not rows:
        print('no row is marked "ci": the guard would check nothing')
        return 1
    for r in rows:
        st, detail, secs, text = execute(r, 'WORK', limit)
        print(f'{key(r)}: {st}{" — " + detail if detail else ""} ({secs:.1f} s)')
        if st != 'identical':
            bad += 1
            a, b = [normal(t).split('\n') for t in ((RUNS / f'{r["out"]}.out.txt').read_text(encoding='utf8'), text)]
            print('\n'.join(list(difflib.unified_diff(a, b, 'saved', 'now', lineterm='', n=0))[:40]))
    if bad:
        print('A changed number: if it is meant, give the fit a new name and keep the old one (studies/ENGINE.md, "Guard"). Never edit the saved output.')
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cmd', nargs='?', choices=['show', 'rerun', 'save', 'ci'])
    ap.add_argument('id', nargs='?')
    ap.add_argument('args', nargs='*')
    ap.add_argument('--as', dest='name')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--at')
    ap.add_argument('--limit', type=float, default=600)
    ap.add_argument('--keep')
    ap.add_argument('--record', action='store_true')
    argv, extra = sys.argv[1:], []
    if '--' in argv:  # everything after -- goes to the study, flags included
        argv, extra = argv[:argv.index('--')], argv[argv.index('--') + 1:]
    o = ap.parse_intermixed_args(argv)
    o.args += extra
    if o.check:
        return check()
    if o.cmd == 'ci':
        return ci()
    if not o.cmd or not o.id:
        ap.print_help()
        return 2
    if o.cmd == 'save':
        return save_run(o.id, o.args, o.name, o.limit)
    rows = load()
    want = re.sub(r'(\.out\.txt|\.js|\.py)$', '', Path(o.id).name)
    hit = [r for r in rows if key(r) == want or key(r) == Path(o.id).name] or [r for r in rows if want in r.get('S', [])] \
        or [r for r in rows if r['script'].rsplit('.', 1)[0] == want]
    if not hit:
        print(f'no study {o.id} in studies/manifest.json')
        return 2
    code = 0
    for r in hit:
        args = ' ; '.join(' '.join([r['script'], *a]) for a in r.get('runs') or [[]])
        print(f'{key(r)}: {args}\n  {", ".join(r.get("S", [])) or "no S-number"}, seed {r.get("seed") or "see script"}, engine {r.get("commit")} ({r.get("basis")})')
        if r.get('note'):
            print('  ' + r['note'])
        if o.cmd == 'show':
            print('  today: ' + json.dumps(r.get('today'), ensure_ascii=False))
            continue
        at = o.at or r['commit']
        st, detail, secs, text = execute(r, at, o.limit)
        print(f'  on {at}: {st}{" — " + detail if detail else ""} ({secs:.0f} s)')
        if o.keep:
            Path(o.keep).write_text(text, encoding='utf8')
        if o.record and at != 'WORK':
            sha = git('rev-parse', '--short=7', at).strip()
            if sha == r['commit'] and st == 'identical':
                r['basis'] = 'verified'
            else:
                r['today'] = {'commit': sha, 'result': st, **({'detail': detail} if detail else {}), 'secs': round(secs)}
            save(rows)
        code |= st not in ('identical', 'no-output')
    return code


if __name__ == '__main__':
    sys.exit(main())
