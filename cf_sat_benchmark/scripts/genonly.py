import sys,time,resource
from lib import *
resource.setrlimit(resource.RLIMIT_AS,(6_500_000_000,)*2)
name=sys.argv[1]; r=cfg_sat.read(f'../g/{name}.cfg'); gs=[cfg_sat.Grammar(*r),cfg_sat.Grammar(*renamed(*r))]
t=time.perf_counter(); e=cfg_sat.Encoding(set(gs[0].alphabet),gs,cfg_sat.PROBLEMS['include'][0])
try:
    for n in range(1,23):
        e.grow()
        if n in(15,22): print(name,n,f'{time.perf_counter()-t:.1f}s clauses={e.clauses:,} vars={len(e.ids):,} rss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.2f}GB',flush=True)
except MemoryError: print(name,'MemoryError at n',e.n)
