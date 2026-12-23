// Purpose: check of an algebraic claim (notes/roadmap.md §2i, S144), not a simulation study: with a constant c added to every entry
// of the noise table Σ, the GLS weights b, credibilities z, BLUP weights and the τ̂² corrections of eq. (39) and one-step MINQUE do not
// change, and the MSE of every rule with weights summing to 1 rises by exactly c. Prints the largest deviation over random tables.
// Run: node notes/const_shock_identity.js
'use strict';
const r=require('../app/engine.js').rng(144);const inv=A=>{const n=A.length,M=A.map((x,i)=>[...x,...A.map((_,j)=>+(i===j))]);for(let c=0;c<n;c++){let p=c;for(let k=c;k<n;k++)if(Math.abs(M[k][c])>Math.abs(M[p][c]))p=k;[M[c],M[p]]=[M[p],M[c]];const v=M[c][c];M[c]=M[c].map(x=>x/v);for(let k=0;k<n;k++)if(k!==c){const f=M[k][c];M[k]=M[k].map((x,q)=>x-f*M[c][q]);}}return M.map(x=>x.slice(n));};
const mul=(A,B)=>A.map(a=>B[0].map((_,j)=>a.reduce((s,x,k)=>s+x*B[k][j],0)));const tr=A=>A.reduce((s,x,i)=>s+x[i],0);
let e={b:0,z:0,mse:0,minque:0,eq39:0,dAny:0,blup:0};
for(let q=0;q<3000;q++){const n=2+Math.floor(r()*7),G=Array.from({length:n},()=>Array.from({length:n},()=>r()*2-1));const Sg=mul(G,G[0].map((_,j)=>G.map(x=>x[j]))).map((x,i)=>x.map((v,j)=>v+(i===j?.3:0)));const t2=.1+r(),c=5*r();
 const f=(Sig)=>{const K=Sig.map((x,i)=>x.map((v,j)=>v+(i===j?t2:0))),Ki=inv(K),u=Ki.map(x=>x.reduce((a,b)=>a+b)),d=u.reduce((a,b)=>a+b),b=u.map(x=>x/d),s2=1/d,z=b.map((bj,j)=>(1-bj)*t2/(K[j][j]-s2));
  const R=Ki.map((x,i)=>x.map((v,j)=>v-u[i]*u[j]/d)),R2=mul(R,R),m=mm,Rm=R.map(x=>x.reduce((s,v,j)=>s+v*m[j],0)),mq=(Rm.reduce((s,x)=>s+x*x,0)-tr(mul(R2,Sig)))/tr(R2);
  const W=ww.reduce((a,b)=>a+b),c39=Sig.map((_,j)=>Sig.reduce((s,row,i)=>s+((i===j)-ww[i]/W)*row[j],0));
  const mseOf=(d,j)=>d.reduce((s,x,i)=>s+d.reduce((a,y,k)=>a+x*y*Sig[i][k],0),0)+t2*(d.reduce((s,x)=>s+x*x,0)-2*d[j]+1);
  const j=0,db=b.map((x,i)=>(i===j?z[j]:0)+(1-z[j])*x),bl=Ki.map((x,i)=>x[j]*t2+(1-t2*u[j])*b[i]);return{b,z,mq,c39,best:mseOf(db,j),any:mseOf(dd,j),bl};};
 const mm=G.map(()=>r()*3),ww=G.map(()=>r()+.1);let dd=G.map(()=>r()*2-.5);const sd=dd.reduce((a,b)=>a+b);if(Math.abs(sd)<.2)continue;dd=dd.map(x=>x/sd);
 const A=f(Sg),B=f(Sg.map(x=>x.map(v=>v+c)));const mx=(a,b)=>Math.max(...a.map((x,i)=>Math.abs(x-b[i])));
 e.b=Math.max(e.b,mx(A.b,B.b));e.z=Math.max(e.z,mx(A.z,B.z)/(1+Math.max(...A.z.map(Math.abs))));e.blup=Math.max(e.blup,mx(A.bl,B.bl));e.minque=Math.max(e.minque,Math.abs(A.mq-B.mq)/(1+Math.abs(A.mq)));e.eq39=Math.max(e.eq39,mx(A.c39,B.c39));e.dAny=Math.max(e.dAny,Math.abs(B.any-A.any-c)/(1+A.any));e.mse=Math.max(e.mse,Math.abs(B.best-A.best-c)/(1+A.best));}
console.log(e);
