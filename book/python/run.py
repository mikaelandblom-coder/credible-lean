"""Run the boxes "In Python" of the book: every line with a result in a comment must give that result.

    python3 run.py          all chNN.py in this folder; fails if a line gives something else, or shows no result

The book prints these files as they are, so every command in it has been run.
"""
import ast
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "python"))
NUMBER = r"-?\d+(?:\.\d+)?"


def run(path):
    text = path.read_text(); lines = text.splitlines(); names = {}; shown = wrong = 0
    for node in ast.parse(text).body:
        code = ast.unparse(node)
        if not isinstance(node, ast.Expr):
            exec(code, names)
            continue
        value = eval(code, names); said = lines[node.end_lineno - 1][node.end_col_offset:].strip().lstrip("# ")
        values = list(value) if hasattr(value, "__len__") else [value]
        numbers = said.split()
        ok = (len(numbers) == len(values) and all(re.fullmatch(NUMBER, n) for n in numbers)
              and all(f"{v:.{len(n.partition('.')[2])}f}" == n for v, n in zip(values, numbers)))
        shown += 1; wrong += not ok
        if not ok:
            print(f"{path.name}:{node.lineno}: {code} gives {value}, the book says {said or 'nothing'}")
    print(path.name, f"{shown - wrong} of {shown} results as printed")
    return wrong == 0 and shown > 0


if __name__ == "__main__":
    sys.exit(not all([run(p) for p in sorted(HERE.glob("ch*.py"))]))
