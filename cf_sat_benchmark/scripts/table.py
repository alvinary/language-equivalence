import json,glob,os,collections
R=collections.defaultdict(dict)
for f in glob.glob('../res/*_h[0-9].jsonl'):
    key,h=os.path.basename(f)[:-6].rsplit('_h',1); R[key][int(h)]=[json.loads(l) for l in open(f)]
def reach(rows,cap):
    r=[x for x in rows if 'n' in x and x['total']<=cap]; return r[-1]['n'] if r else None
for k in sorted(R):
    runs=R[k]; out=[]
    for h,rows in sorted(runs.items()):
        r=[x for x in rows if 'n' in x]; last=r[-1]
        at={x['n']:x['total'] for x in r}
        end=[l for l in rows if 'timeout' in l or 'done' in l or 'error' in l]
        out.append(f"h{h}: n120={reach(rows,120)} last={last['n']}@{last['total']:.1f}s w={last['witness']} t10={at.get(10,0):.1f} confl={last['conflicts']} rss={last['rss_gb']:.2f} {'' if end and 'error' not in end[-1] else end}")
    print(k,' | '.join(out))
