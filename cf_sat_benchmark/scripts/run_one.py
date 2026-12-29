"""One configuration; prints one JSON line per length. Uses cfg_sat.search unmodified."""
import sys, json, time, resource
from lib import *
resource.setrlimit(resource.RLIMIT_AS,(6_500_000_000,)*2)
problem,name,variant,K = sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4])
import os
from pysat.solvers import Solver
if os.environ.get('SOLVER'): cfg_sat.Solver=lambda name: Solver(name=os.environ['SOLVER'])
T0=time.perf_counter()
r1=cfg_sat.read(f'../g/{name}.cfg'); raws=[r1]
if problem in ('include','equiv','intersect'):
    if variant=='same': r2=r1
    elif variant=='renamed': r2=renamed(*r1)
    elif variant=='rightrec': r2=right_recursive(*r1)[:2]
    else:
        r2=mutant(*r1,int(variant[6:])); print(json.dumps({'note':r2[2]})); r2=r2[:2]
    raws.append(r2)
gs=[cfg_sat.Grammar(*r) for r in raws]
chars=set().union(*(g.alphabet for g in gs))
sat=[0.0]; orig=cfg_sat.Encoding.solve
def timed(self,a):
    t=time.perf_counter(); w=orig(self,a); sat[0]+=time.perf_counter()-t; return w
cfg_sat.Encoding.solve=timed
print(json.dumps({'setup':time.perf_counter()-T0,'N':[len(g.N) for g in gs],
  'bin':[sum(map(len,g.bin.values())) for g in gs],'sigma':len(chars)}),flush=True)
for n,(w,e) in enumerate(cfg_sat.search(problem,gs,chars,K)):
    rec={'n':n,'total':time.perf_counter()-T0,'sat':sat[0],'clauses':e.clauses,'vars':len(e.ids),
         'conflicts':(e.s.accum_stats() or {}).get('conflicts',0),
         'rss_gb':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,'witness':w is not None}
    if w is not None:
        m=[earley(*r,w) for r in raws]
        rec['verified']={'universal':lambda:not m[0],'include':lambda:m[0] and not m[1],
            'intersect':lambda:m[0] and m[1],'equiv':lambda:m[0]!=m[1]}[problem]()
    print(json.dumps(rec),flush=True)
    if w is not None: break
print(json.dumps({'done':True}))
