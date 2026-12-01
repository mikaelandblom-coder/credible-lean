// Real data: US federal crop insurance, corn, county by year (USDA RMA "Summary of Business", state/county/crop
// files). Prepares studies/data/rma/corn-county.csv for studies/runs/rma-corn.js.
//
// Sources (downloaded 2026-12-01; raw files in studies/data/rma/, gitignored):
//   https://pubfs-rma.fpac.usda.gov/pub/Web_Data_Files/Summary_of_Business/state_county_crop/sobcov_YYYY.zip,
//     YYYY = 2001..2024 (one '|'-separated text file per year, 28 fields; 2025+ still developing)
//   https://cdn.jsdelivr.net/npm/us-atlas@3.0.1/counties-10m.json (Census cartographic boundaries as TopoJSON,
//     ids = 5-digit FIPS), for county centroids
// Fields used (0-based): 0 year, 1 state FIPS, 2 state abbr., 3 county FIPS, 5 commodity code (0041 = corn),
// 20 liability, 21 total premium, 26 indemnity. Rows are per plan × coverage level × delivery type and are summed
// over all of them; county code 999 ("All Other Counties") is dropped.
// Run: node studies/runs/rma-prep.js
'use strict';
const fs = require('fs'), path = require('path'), { execFileSync } = require('child_process');
const dir = path.join(__dirname, '../data/rma');
const Y0 = 2001, Y1 = 2024;

const agg = new Map();
for (let y = Y0; y <= Y1; y++) {
  const txt = execFileSync('unzip', ['-p', path.join(dir, 'raw', `sobcov_${y}.zip`)], { maxBuffer: 1 << 30 }).toString('latin1');
  for (const line of txt.split('\n')) {
    const f = line.split('|');
    if (f.length < 28 || f[5].trim() !== '0041' || f[3].trim() === '999') continue;
    const key = `${f[1].trim()}${f[3].trim()}|${y}`;
    const a = agg.get(key) || { st: f[2].trim(), liab: 0, prem: 0, ind: 0 };
    a.liab += +f[20]; a.prem += +f[21]; a.ind += +f[26];
    agg.set(key, a);
  }
}

// County centroids: area-weighted centroid of the largest ring, in lon/lat (fine at county scale).
const topo = JSON.parse(fs.readFileSync(path.join(dir, 'counties-10m.json'), 'utf8'));
const [sx, sy] = topo.transform.scale, [tx, ty] = topo.transform.translate;
const arcs = topo.arcs.map((arc) => { let x = 0, y = 0; return arc.map(([dx, dy]) => { x += dx; y += dy; return [x * sx + tx, y * sy + ty]; }); });
const ring = (r) => { const pts = []; for (const i of r) { const a = i >= 0 ? arcs[i] : arcs[~i].slice().reverse(); pts.push(...(pts.length ? a.slice(1) : a)); } return pts; };
const cent = new Map();
for (const g of topo.objects.counties.geometries) {
  const polys = g.type === 'Polygon' ? [g.arcs] : g.type === 'MultiPolygon' ? g.arcs : [];
  let best = null;
  for (const p of polys) {
    const pts = ring(p[0]); let A = 0, cx = 0, cy = 0;
    for (let i = 0; i < pts.length - 1; i++) { const [x0, y0] = pts[i], [x1, y1] = pts[i + 1], c = x0 * y1 - x1 * y0; A += c; cx += (x0 + x1) * c; cy += (y0 + y1) * c; }
    if (A !== 0 && (!best || Math.abs(A) > best.A)) best = { A: Math.abs(A), lon: cx / (3 * A), lat: cy / (3 * A) };
  }
  if (best) cent.set(g.id, best);
}

const out = ['fips,state,year,liability,premium,indemnity,lat,lon'];
let miss = new Set();
for (const [key, a] of [...agg.entries()].sort()) {
  const [fips, y] = key.split('|'), c = cent.get(fips);
  if (!c) { miss.add(fips); continue; }
  out.push([fips, a.st, y, a.liab.toFixed(0), a.prem.toFixed(0), a.ind.toFixed(0), c.lat.toFixed(4), c.lon.toFixed(4)].join(','));
}
fs.writeFileSync(path.join(dir, 'corn-county.csv'), out.join('\n') + '\n');
console.log(`${out.length - 1} county-years written; ${miss.size} counties without a centroid dropped: ${[...miss].slice(0, 20).join(' ')}`);
