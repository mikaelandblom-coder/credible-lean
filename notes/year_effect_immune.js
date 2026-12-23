// Purpose: checks for Finding 143 (roadmap §2i item 1). (1) Identities on random data: with volumes v_j·u_t and any effect e_t added to
// every cohort, eq. (39)'s τ̂² and the year-centred σ̂² do not move and equal the forms proved in Credibility/Fitting/YearShift.lean.
// (2) An illustration, not a ranking: error of the relativities (MSE of rate_j - mean rate, BS without an effect = 100) of
// Bühlmann–Straub (BS), BS with the year-centred σ̂² (BSy), and the one-correlation fit with own variances (rho), as the effect grows.
// Normal data, τ = 1, σ² = 9, volumes 1..8 times 1, J = 8, T = 5; 4000 draws, seed 143. Run: node notes/year_effect_immune.js (seconds)
'use strict';
const r=require('../app/engine.js').rng(143),sum=a=>a.reduce((x,y)=>x+y,0),g=()=>Math.sqrt(-2*Math.log(1-r()))*Math.cos(2*Math.PI*r());
function solve(A,b){const n=A.length,M=A.map((x,i)=>[...x,b[i]]);for(let c=0;c<n;c++){let p=c;for(let k=c;k<n;k++)if(Math.abs(M[k][c])>Math.abs(M[p][c]))p=k;[M[c],M[p]]=[M[p],M[c]];for(let k=c+1;k<n;k++){const f=M[k][c]/M[c][c];for(let q=c;q<=n;q++)M[k][q]-=f*M[c][q];}}const x=new Array(n);for(let i=n-1;i>=0;i--){let s=M[i][n];for(let q=i+1;q<n;q++)s-=M[i][q]*x[q];x[i]=s/M[i][i];}return x;}
function stats(X,v,u){const J=v.length,T=u.length,U=sum(u),V=sum(v),W=v.map(a=>a*U),w=V*U,m=X.map(x=>sum(x.map((y,t)=>u[t]*y))/U),mb=sum(m.map((x,j)=>v[j]*x))/V;
 const S=X.map((x,i)=>X.map((y,j)=>sum(u.map((a,t)=>a*(x[t]-m[i])*(y[t]-m[j])))/(U*(T-1)))),n0=w-sum(W.map(a=>a*a))/w,btw=sum(m.map((x,j)=>W[j]*(x-mb)**2));
 const own=sum(W.map((a,j)=>a*S[j][j]))/J,xt=u.map((_,t)=>sum(v.map((a,j)=>a*(X[j][t]-m[j])))/V),yc=sum(v.map((a,j)=>sum(u.map((b,t)=>a*b*(X[j][t]-m[j]-xt[t])**2))))/((J-1)*(T-1));
 const c39=sum(W.map((a,j)=>a*sum(W.map((b,i)=>((i===j)-b/w)*S[i][j]))));return{J,T,W,m,S,own,yc,tau39:(btw-c39)/n0,tauY:(btw-(J-1)*yc)/n0,tauBS:(btw-(J-1)*own)/n0};}
const bs=(q,s2,t2)=>{if(!(t2>0)){const m=sum(q.W.map((a,j)=>a*q.m[j]))/sum(q.W);return q.m.map(()=>m);}const z=q.W.map(a=>t2/(t2+s2/a)),mu=sum(z.map((a,j)=>a*q.m[j]))/sum(z);return z.map((a,j)=>a*q.m[j]+(1-a)*mu);};
function oneRho(q){const J=q.J,sd=q.S.map((x,i)=>Math.sqrt(x[i]));let a=0,b=0;for(let i=0;i<J;i++)for(let j=0;j<J;j++)if(i!==j){const c=Math.sqrt(q.W[i]*q.W[j]);a+=c*q.S[i][j];b+=c*sd[i]*sd[j];}
 const rho=Math.min(Math.max(a/b,0),1-1e-9),t2=q.tau39;const K=sd.map((x,i)=>sd.map((y,j)=>i===j?x*x+Math.max(t2,0):rho*x*y));
 const k=solve(K,sd.map(()=>1)),d=sum(k),B=k.map(x=>x/d),mu=sum(B.map((x,j)=>x*q.m[j]));return{rates:t2>0?q.m.map((x,j)=>{const z=(1-B[j])*t2/(K[j][j]-1/d);return z*x+(1-z)*mu;}):q.m.map(()=>mu),B:sum(B.map(Math.abs))};}
let e1=0,e2=0,e3=0;
for(let k=0;k<2000;k++){const J=2+Math.floor(r()*6),T=2+Math.floor(r()*5),v=Array.from({length:J},()=>r()+.1),u=Array.from({length:T},()=>r()+.1),X=v.map(()=>u.map(()=>g())),e=u.map(()=>5*g()),p=stats(X,v,u),q=stats(X.map(x=>x.map((y,t)=>y+e[t])),v,u),s=1+Math.abs(p.tau39)+p.yc;
 e1=Math.max(e1,Math.abs(p.tau39-q.tau39)/s);e2=Math.max(e2,Math.abs(p.yc-q.yc)/s);e3=Math.max(e3,Math.abs(p.tau39-p.tauY)/s);}
console.log('identities, largest relative deviation over 2000 random portfolios: tau39 moved',e1.toExponential(1),'| year-centred sigma2 moved',e2.toExponential(1),'| tau39 against BS formula with it',e3.toExponential(1));
const v=[1,2,3,4,5,6,7,8],u=[1,1,1,1,1],N=4000,sizes=[0,1,3,10,30],D=Array.from({length:N},()=>({th:v.map(()=>g()),x:v.map(a=>u.map(()=>3*g()/Math.sqrt(a))),e:u.map(()=>g())}));
const base={};console.log('sd of the effect | MSE of relativities, % of BS without an effect: BS, BSy, rho | mean sum|b| of rho | share of draws with BS tau2 = 0');
for(const s of sizes){const M={BS:0,BSy:0,rho:0};let B=0,zero=0;for(const d of D){const X=d.x.map((x,j)=>x.map((y,t)=>d.th[j]+y+s*d.e[t])),q=stats(X,v,u),tb=sum(d.th)/8;const err=R=>{const a=sum(R)/8;return sum(R.map((x,j)=>(x-a-d.th[j]+tb)**2))/8;};
  M.BS+=err(bs(q,q.own,q.tauBS))/N;M.BSy+=err(bs(q,q.yc,q.tauY))/N;const o=oneRho(q);M.rho+=err(o.rates)/N;B+=o.B/N;zero+=(q.tauBS<=0)/N;}
 if(s===0)base.b=M.BS;console.log(String(s).padStart(3),'|',['BS','BSy','rho'].map(k=>(100*M[k]/base.b).toFixed(1).padStart(8)).join(' '),'|',B.toFixed(1).padStart(7),'|',zero.toFixed(2));}
