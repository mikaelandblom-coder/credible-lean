// Offline support for the app (studies/PLAN.md §7, step 4). Network first, so a reload always gets the deployed
// copy (the project avoids stale caches, see blueprint/latest); the cache is only the fallback when offline.
// Precached: the page, its scripts, the manifest and icons. The "Lean" links go to ../find/ and need the network.
'use strict';
const CACHE = 'credibility-lab-v1';
const SHELL = [
  './', 'index.html', 'engine.js', 'monthly.js', 'crossed.js', 'layers.js', 'lines.js', 'development.js', 'ultimates.js', 'monthly-ultimates.js', 'slices.js', 'data-sets.js', 'ui-development.js', 'ui-monthly.js', 'ui-layers.js', 'ui-crossed.js', 'ui-lines.js', 'holdout.js',
  'manifest.webmanifest', 'icons/icon.svg', 'icons/icon-192.png', 'icons/icon-512.png', 'icons/favicon-32.png', 'icons/apple-touch-icon.png',
];

self.addEventListener('install', (e) => {
  e.waitUntil(caches.open(CACHE).then((c) => c.addAll(SHELL)).then(() => self.skipWaiting()));
});

self.addEventListener('activate', (e) => {
  e.waitUntil(caches.keys().then((ks) => Promise.all(ks.filter((k) => k !== CACHE).map((k) => caches.delete(k)))).then(() => self.clients.claim()));
});

self.addEventListener('fetch', (e) => {
  const req = e.request, url = new URL(req.url);
  if (req.method !== 'GET' || url.origin !== self.location.origin || !url.pathname.startsWith(new URL(self.registration.scope).pathname)) return;
  e.respondWith(
    fetch(req).then((res) => {
      if (res.ok) { const copy = res.clone(); caches.open(CACHE).then((c) => c.put(req, copy)); }
      return res;
    }).catch(() => caches.match(req, { ignoreSearch: true }).then((hit) => hit || (req.mode === 'navigate' ? caches.match('index.html') : Response.error()))),
  );
});
