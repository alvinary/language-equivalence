python3 run_all.py 1,2 include:ansic:renamed include:ansic:rightrec equiv:ansic:renamed equiv:ansic:rightrec equiv:sqlite:mutant2 equiv:sqlite:mutant5
for s in cadical195 glucose4 minisat22; do
  for t in "include ansic renamed 13" "equiv sqlite mutant5 22"; do set -- $t
    SOLVER=$s PYTHONHASHSEED=0 timeout 300 python3 run_one.py $1 $2 $3 $4 > ../res/solver_${s}_$1_$2_$3.jsonl
    echo "$s $t exit=$? $(grep '"n"' ../res/solver_${s}_$1_$2_$3.jsonl | tail -1)"
  done
done
echo ALLDONE
