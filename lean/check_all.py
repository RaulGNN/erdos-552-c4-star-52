"""check_all.py [jobs]            -- checks the formulas of all cases with the proved checker; results go to results.txt.
check_all.py again [i1 i2 ...] -- checks the given cases again (default: 24 cases of all kinds) without using or changing results.txt.
For each case i:   star52 dimacs i | solver - - | star52 check i       (nothing is stored; an interrupted run can be continued)
"star52" is the compiled Lean program; it prints VERIFIED only from a proof (in Lean) of the unsatisfiability of the formula.  The solver is not trusted.
Each line of results.txt has the SHA-256 of the formula.  A case with a line is not solved again, but its formula is written and hashed again and must agree.
So if results.txt is complete this program checks nothing except that the file belongs to these formulas; delete the file to repeat the work."""
import sys, os, re, subprocess, time, random, hashlib
from concurrent.futures import ThreadPoolExecutor, as_completed
os.chdir(os.path.dirname(os.path.abspath(__file__)))
LEAN, SOLVER, RES = '.lake/build/bin/star52', './solver', 'results.txt'
LINE = re.compile(r'(0|[1-9][0-9]*) VERIFIED steps=[0-9]+ sha256=([0-9a-f]{64}) seconds=[0-9.]+\n')
N = int(subprocess.run([LEAN, 'count'], capture_output=True, text=True, check=True).stdout.split()[0])
def formula(i): return subprocess.run([LEAN, 'dimacs', str(i)], stdout=subprocess.PIPE, check=True).stdout
def one(i):                                            # (i, ok, line)
    try:
        t = time.time(); F = formula(i); h = hashlib.sha256(F).hexdigest()
        b = subprocess.Popen([SOLVER, '-', '-'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        c = subprocess.Popen([LEAN, 'check', str(i)], stdin=b.stdout, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True); b.stdout.close()
        try: b.stdin.write(F); b.stdin.close()
        except BrokenPipeError: pass
        w = c.communicate()[0]; b.wait(); m = re.fullmatch(r'VERIFIED ([0-9]+) steps=([0-9]+)\n', w)
        if c.returncode == 0 and m and int(m[1]) == i: return i, True, f'{i} VERIFIED steps={m[2]} sha256={h} seconds={time.time()-t:.1f}\n'
        return i, False, f'{i} failed: {w.strip()!r} exit={c.returncode}\n'
    except Exception as e: return i, False, f'{i} failed: {e!r}\n'
def load():                                            # case -> hash; every line must be well formed, in range and unique
    done = {}
    if os.path.exists(RES):
        for n, l in enumerate(open(RES), 1):
            m = LINE.fullmatch(l)
            if not m or int(m[1]) >= N or int(m[1]) in done: sys.exit(f'ERROR: {RES} line {n} is damaged, out of range or repeated; remove it: {l!r}')
            done[int(m[1])] = m[2]
    return done
def main():
    a = sys.argv[1:]
    if a[:1] == ['again']:
        L = [int(x) for x in a[1:]] or [0, 20, 35, 36, 37, 38, 39, 42, 45, 47, 48, 49, 50, 51, 84, 252, 419, 458, 1250, 1591, 2589, 2708, 3082, 3592]
        if any(not 0 <= i < N for i in L): sys.exit(f'cases go from 0 to {N-1}')
        with ThreadPoolExecutor(os.cpu_count()) as ex: R = list(ex.map(one, L))
        print(''.join(l for _, _, l in R), end=''); return 0 if all(ok for _, ok, _ in R) else 1
    jobs = int(a[0]) if a else os.cpu_count(); old = load(); todo = [i for i in range(N) if i not in old]; random.Random(1).shuffle(todo); t0 = time.time(); bad = []
    print(f'{N} cases, {len(old)} in {RES}, {len(todo)} to do, {jobs} jobs', flush=True)
    with ThreadPoolExecutor(jobs) as ex:
        for i, h in zip(old, ex.map(lambda i: hashlib.sha256(formula(i)).hexdigest(), old)):
            if h != old[i]: bad.append(i); print(f'{i}: the formula is not the one of {RES}', flush=True)
        print(f'{len(old) - len(bad)} formulas agree with {RES} ({time.time()-t0:.0f} s)', flush=True)
        with open(RES, 'a') as out:
            for k, f in enumerate(as_completed([ex.submit(one, i) for i in todo]), 1):
                i, ok, l = f.result()
                if ok: out.write(l); out.flush()
                else: bad.append(i); print(l, end='', flush=True)
                if k % 100 == 0: print(f'{k}/{len(todo)} after {(time.time()-t0)/60:.1f} min', flush=True)
    good = set(load()) - set(bad)
    print(f'checked now: {len(todo) - len(set(bad) & set(todo))}; read from {RES}: {len(old)}')
    print(f'ALL {N} CASES VERIFIED' if good == set(range(N)) else f'NOT COMPLETE: {N - len(good)} cases missing or wrong'); return 0 if good == set(range(N)) else 1
if __name__ == '__main__': sys.exit(main())
