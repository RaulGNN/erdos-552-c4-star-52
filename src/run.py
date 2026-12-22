"""run.py a|b [jobs] [name ...] -- solve the formulas of data/cases_a.txt or cases_b.txt that are not yet VERIFIED in data/results_X.txt.
Each formula is solved by bin/sat2, which writes its DRUP proof into a pipe read by bin/rupcheck2 (no cube argument).  Results are saved as they come.  Build first:
  mkdir -p bin && gcc -O3 -march=native -o bin/sat2 src/sat2.c -lm && gcc -O3 -march=native -o bin/rupcheck2 src/rupcheck2.c"""
import hashlib, os, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor, as_completed
D = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIELDS = {'a': ('MISS', 'P7', 'P8'), 'b': ('LINES', 'OPEN', 'POS1')}; ARGS = {'a': ['encode_a.py', '60', '8', '3'], 'b': ['encode_b.py', '60', '8']}
def cases(c): return [l.split() for l in open(f'{D}/data/cases_{c}.txt')]
def formula(c, row, out):
    """write the formula of one case; returns the first 16 hex digits of its SHA-256"""
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG')}
    if c == 'b': env.update(EV='0', TRI='R')
    env.update({k: v for k, v in zip(FIELDS[c], row[1:]) if not (c == 'a' and v == '-')})
    subprocess.run([sys.executable, f'{D}/src/{ARGS[c][0]}', *ARGS[c][1:], out], env=env, check=True, stdout=subprocess.DEVNULL)
    return hashlib.sha256(open(out, 'rb').read()).hexdigest()[:16]
def solve(c, row):
    with tempfile.TemporaryDirectory(dir='/dev/shm' if os.path.isdir('/dev/shm') else None) as d:
        h = formula(c, row, f'{d}/f.cnf'); a, b = os.pipe(); t = time.time()        # if one of the two programs dies, the other one sees a closed pipe
        k = subprocess.Popen([f'{D}/bin/rupcheck2', f'{d}/f.cnf', f'/dev/fd/{a}', ''], stdout=subprocess.PIPE, text=True, pass_fds=(a,)); os.close(a)
        q = subprocess.Popen([f'{D}/bin/sat2', f'{d}/f.cnf', f'/dev/fd/{b}', '1', '1000000'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, pass_fds=(b,)); os.close(b); r = q.wait()
        v = k.communicate()[0].split('\n')[0]
        return f'{row[0]} rc={r} check={k.returncode} {v} total={time.time()-t:.0f}s sha={h}\n'
if __name__ == '__main__':
    c = sys.argv[1]; jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 4; only = set(sys.argv[3:]); f = f'{D}/data/results_{c}.txt'
    done = {l.split()[0] for l in open(f) if ' rc=20 check=0 VERIFIED ' in l} if os.path.exists(f) else set()
    unknown = only - {r[0] for r in cases(c)}
    if unknown: sys.exit(f'unknown cases: {sorted(unknown)}')
    todo = [r for r in cases(c) if (r[0] in only if only else r[0] not in done)]; print(len(todo), 'formulas to solve', flush=True)
    with ThreadPoolExecutor(jobs) as ex:
        for x in as_completed([ex.submit(solve, c, r) for r in todo]):
            line = x.result()
            if only: print(line, end='')
            else: open(f, 'a').write(line)
