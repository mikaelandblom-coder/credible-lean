// EXPLORATION, post hoc after a review of S267 (2026-12-29). Follows pull-equal-volumes.js. 100 cohorts, 5 years, chi-square claims.
// A: corrBS/3 and BS/1 in other units (values x 3), volumes 1 to 1 + spread: root mean square change of the rates over their spread (40 portfolios).
// B: the same claims with two random draws of nearly equal volumes: does the weight on the own variance stay put? (100 portfolios)
'use strict';
const E=require('./lib.js').E;let u=7;const R=()=>{u=(u*48271)%2147483647;return u/2147483647},chi=()=>{const z=Math.sqrt(-2*Math.log(R()))*Math.cos(2*Math.PI*R());return z*z};
for(const sp of [0,1e-6,1e-3,.02,1,9]) for (const fit of ['corrBS/3','BS/1']){u=7;const ds=[];for(let r=0;r<40;r++){const X=Array.from({length:100},()=>{const l=10+.4*chi();return Array.from({length:5},()=>l+chi())}),w=X.map((x,j)=>x.map(()=>1+sp*j/99));
const p=E.FITS[fit]({X,w}).rates,q=E.FITS[fit]({X:X.map(x=>x.map(y=>3*y)),w}).rates.map(y=>y/3),m=p.reduce((s,x)=>s+x,0)/100;ds.push(Math.sqrt(p.reduce((s,x,j)=>s+(x-q[j])**2,0)/p.reduce((s,x)=>s+(x-m)**2,0)))}ds.sort((a,b)=>a-b);console.log(fit,'volume spread',sp,'median',ds[20].toExponential(1),'max',ds[39].toExponential(1))}
u = 7;
for(const sp of [1e-6,.02,.2,1,2.3]){let c=0;const d=[];for(let r=0;r<100;r++){const X=Array.from({length:100},()=>{const l=10+.4*chi();return Array.from({length:5},()=>l+chi())});const w=()=>X.map(x=>{const a=Math.exp(sp*R());return x.map(()=>a)});const z=()=>{const v=E.vcEstimate({X,w:w()});return v.zeta.reduce((s,x)=>s+x,0)/100};const g=Math.abs(z()-z());d.push(g);if(g>.1)c++}console.log('log-volume range',sp,': two random volume draws, mean weight differs by >0.1 in',c,'of 100')}
