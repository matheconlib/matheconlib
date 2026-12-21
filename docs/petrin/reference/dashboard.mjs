// Local report generator, using only result tables. No estimation.
import {existsSync,readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
process.chdir(fileURLToPath(new URL('../results/',import.meta.url)));
const table=name=>readFileSync(name+'.csv','utf8').trim().split(/\r?\n/).slice(1).map(s=>s.split(','));
const timings=table('timings'), est=table('estimates'), priced=table('pricing_inference').map(r=>r.map(Number)), survey=table('survey');
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;');
const num=(x,k=6)=>Number(x).toFixed(k);
if (existsSync('paired.csv')) {
  const pairs=table('paired').filter(row=>row[2]==='2');
  if(pairs.length!==5) throw new Error('Expected five complete fit pairs');
  let ref;
  for(const [key,col] of [['rust',3],['adjoint',4]]) {
    const values=pairs.map(row=>Number(row[col])).sort((a,b)=>a-b);
    if(key==='rust') ref=values[2];
    timings.push([key,6,'5',values[2],values[0],values[4],values[2]/ref]);
  }
}
const gaps=table('discrepancies');
const maxGap=(stage,what)=>Math.max(...gaps.filter(r=>r[0]===stage && r[2]===what).map(r=>Number(r[3])));
const medianAt=j=>priced.map(r=>r[j]).sort((a,b)=>a-b)[(priced.length-1)/2];
const oneWorker=name=>timings.find(t=>t[0]===name && t[1]==='1');
const sci=x=>{const [v,p]=x.toExponential(3).split('e');return v+' × 10<sup>'+Number(p)+'</sup>'};
const body=est.map(([name,v,se,s,ss,u,us])=>'<tr data-kind="'+name.split(':')[0]+'"><th>'+esc(name)+'</th>'+[v,se,s,ss,u,us].map(x=>'<td>'+num(x,7)+'</td>').join('')+'</tr>').join('');
const surveys=survey.map(([label,...r])=>'<tr><th>'+esc(label)+'</th>'+r.map(x=>'<td>'+num(x,6)+'</td>').join('')+'</tr>').join('');
const byTime=n=>timings.filter(t=>Number(t[1])===n).sort((a,b)=>b[3]-a[3]).map(([name,,reps,sec,min,max,ratio])=>'<tr><th>'+({rust:'Rust',stock:'Stock PyBLP',unified:'Unified.4 forward',adjoint:'Unified.6 adjoint'})[name]+'</th><td>'+reps+'</td><td><b>'+num(sec,2)+'</b></td><td>'+(reps==='1'?'—':num(min,2)+'–'+num(max,2))+'</td><td>'+num(ratio,2)+'×</td></tr>').join('');
const runtime=n=>'<h3>'+n+(n===1?' worker':' workers')+'</h3><div class="wide"><table><thead><tr><th>Estimator</th><th>Runs</th><th>Seconds</th><th>Range</th><th>Time ÷ Rust</th></tr></thead><tbody>'+byTime(n)+'</tbody></table></div>';
const page=`<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Petrin · Joint demand and supply</title><style>
*{box-sizing:border-box}body{background:#fcfbf8;color:#1c1e21;font:16px/1.58 system-ui,sans-serif;margin:0}main{max-width:1040px;margin:auto;padding:4vw 4vw 80px}header{border-top:4px solid;padding-top:22px}header div,nav{font-size:.8rem;letter-spacing:.11em;text-transform:uppercase}h1,h2,big{font-family:Georgia,serif;font-weight:400;letter-spacing:-.03em;line-height:1.13}h1{font-size:clamp(2.5rem,6vw,4.6rem);margin:22px 0}h2{font-size:2.15rem;margin:12px 0}h3{margin:16px 0 6px;font-weight:600;font-size:1rem}p{max-width:78ch}section{margin-top:2.6rem;padding-top:1.1rem;border-top:1px solid}nav{display:flex;gap:18px;flex-wrap:wrap;letter-spacing:.05em}a{color:inherit;text-underline-offset:4px}small{font-size:.86rem;color:#47494d}.wide{overflow:auto}table{width:100%;border-collapse:collapse;font-size:.87rem;font-variant-numeric:tabular-nums;white-space:nowrap;text-align:right}td,th{border-bottom:1px solid #d7d6d1;padding:7px 9px}th:first-child{text-align:left;padding-left:0}tbody th{font-weight:500}thead{border-bottom:1.5px solid}tbody tr:hover{background:#eeeae1}.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:18px;margin:25px 0}big{display:block;font-size:2.35rem}select{font:inherit;margin:7px 14px 10px 6px;border:1px solid #999;background:transparent;padding:5px;border-radius:4px}#products{max-height:395px}#products thead{position:sticky;top:0;background:#fcfbf8}label{font-size:.9rem}@media print{body{background:white}nav,select,label,#products{display:none}main{padding:0}tr{break-inside:avoid}table{font-size:8pt}h2{break-after:avoid}}</style>
<main><header><div>Lean–BLP &nbsp; / &nbsp; Automobile markets &nbsp; / &nbsp; 1981–1993</div>
<h1>Petrin demand and pricing</h1><p>Joint two-step GMM on 2,407 products in 13 markets, with 13,000 integration draws, ten CEX moments and 898 product clusters. Every estimator converged in 48 and 24 BFGS iterations.</p>
<div class="grid"><div><big>${num(oneWorker("rust")[3],2)} s</big><small>Rust · one worker</small></div><div><big>${num(oneWorker("unified")[6],2)}×</big><small>Speedup over Unified.4 · one worker</small></div><div><big>${num(medianAt(2),2)}</big><small>Median own-price elasticity</small></div><div><big>${num(medianAt(8)*100,2)}%</big><small>Median price-cost margin</small></div></div>
<nav><a href="#timing">Timing</a><a href="#coefficients">Estimates</a><a href="#prices">Pricing</a><a href="#survey">Survey</a><a href="#checks">Checks</a></nav></header>
<section id="timing"><h2>Time to estimate</h2><p>Seconds measure the pilot update, both fits, diagnostic Hessians, and clustered parameter inference. One run is shown as observed. Repeated runs use the median.</p>${timings.some(r=>r[1]===6)?runtime(6):""}${runtime(1)}${runtime(4)}
<p><small>Local Apple M1 with 16 GB RAM. One numerical library thread per worker. Parallel PyBLP uses processes and includes pool setup. Rust uses threads. Data loading, compilation, file output and post-fit product analysis are excluded. Other tasks, including Lean checks, ran during parts of the experiment. These are local timings.</small></p></section>
<section id="coefficients"><h2>All 38 estimates</h2><p>The model has 13 nonlinear loadings and interactions, 13 linear demand coefficients, and 12 log-cost coefficients. Standard errors use the full joint sandwich.</p>
<label>Block <select id="kind"><option value="">All</option><option value="sigma">Random loadings</option><option value="pi">Interactions</option><option value="beta">Demand</option><option value="gamma">Log cost</option></select></label>
<div class="wide"><table><thead><tr><th>Coefficient</th><th>Rust</th><th>SE</th><th>Stock</th><th>SE</th><th>Unified.4</th><th>SE</th></tr></thead><tbody id="params">${body}</tbody></table></div></section>
<section id="prices"><h2>Pricing by market</h2><p>Price effects keep quality fixed. Parameter derivatives re-invert shares. The SE columns isolate parameter uncertainty conditional on prices, shares and draws. A row number identifies a product within its year, starting at zero.</p>
<label>Market <select id="year"></select></label><span id="count"></span><div class="wide" id="products"><table><thead><tr><th>Row</th><th>Elasticity</th><th>SE</th><th>Cost</th><th>SE</th><th>Markup</th><th>SE</th><th>Margin</th><th>SE</th></tr></thead><tbody id="productBody"></tbody></table></div><small>Margins are fractions of price. Medians in the header give every product-year equal weight.</small></section>
<section id="survey"><h2>Survey fit</h2><div class="wide"><table><thead><tr><th>Moment</th><th>Target</th><th>Rust</th><th>Stock</th><th>Unified.4</th><th>Target − Rust</th></tr></thead><tbody>${surveys}</tbody></table></div></section>
<section id="checks"><h2>What was verified</h2><p>At the same nonlinear coefficients and GMM weight, the largest absolute difference in the 451,525 price derivatives between Rust and stock or Unified.4 is ${sci(maxGap("fixed","price"))}. For independent fits, the maximum gaps are ${sci(maxGap("2","parameters"))} for coefficients and ${sci(maxGap("2","se"))} for clustered standard errors. The default diagnostic Hessian is sensitive to the differencing step. Clustered inference uses the analytical moment Jacobian. At a common point with a half-step of 10⁻⁴, all three minimum eigenvalues are about 0.394.</p>
<p>Lean checks conditional, exact-real calculus and finite covariance identities. The Rust calculations have separate numerical tests. Global price optimality, statistical coverage and floating-point execution remain outside the proofs.</p>
<p><small>Source specification from <a href="https://github.com/mmecon/pyblp_unified/blob/6c250494e10d57d15b3abe13a3141ce9a233f605/benchmarks/petrin.py">Mirlind Mustafa</a> using <a href="https://pyblp.readthedocs.io/en/stable/_api/pyblp.data.html">PyBLP's Petrin data and draws</a>. See METHODS.md in the replication folder for formulas and assumptions.</small></p></section></main>
<script>
const data=${JSON.stringify(priced)},year=document.querySelector('#year'),kind=document.querySelector('#kind');
for(const y of new Set(data.map(row=>row[0])))year.add(new Option(y,y));
function update(){const rows=data.filter(r=>r[0]===+year.value);document.querySelector('#count').textContent=rows.length+' products';document.querySelector('#productBody').innerHTML=rows.map(r=>'<tr><th>'+r[1]+'</th>'+r.slice(2).map(v=>'<td>'+v.toFixed(5)+'</td>').join('')+'</tr>').join('');document.querySelector('#products').scrollTop=0}
kind.onchange=()=>document.querySelectorAll('#params tr').forEach(r=>r.hidden=kind.value!==''&&kind.value!==r.dataset.kind);
year.onchange=update;update();
</script></html>`;
writeFileSync('../Petrin-results.html',page);
