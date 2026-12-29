import subprocess, sys, os, json, time
CAP=300; seeds=[int(x) for x in sys.argv[1].split(',')]; tasks=[t.split(':') for t in sys.argv[2:]]
for s in seeds:
    for problem,g,v in tasks:
        out=f'../res/{problem}_{g}_{v}_h{s}.jsonl'
        with open(out,'w') as f:
            try:
                p=subprocess.run([sys.executable,'run_one.py',problem,g,v,'22'],stdout=f,stderr=subprocess.PIPE,
                                 timeout=CAP,env={**os.environ,'PYTHONHASHSEED':str(s)})
                if p.returncode: f.write(json.dumps({'error':p.stderr.decode()[-300:]})+'\n')
            except subprocess.TimeoutExpired: f.write(json.dumps({'timeout':CAP})+'\n')
        last=[json.loads(l) for l in open(out)]
        r=[x for x in last if 'n' in x]
        print(out[7:], 'n=%d %.1fs sat=%.1fs w=%s'%(r[-1]['n'],r[-1]['total'],r[-1]['sat'],r[-1]['witness']) if r else 'none', list(last[-1])[0],flush=True)
