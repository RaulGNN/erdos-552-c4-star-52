"""gen_data.py -- writes Star52/Data.lean: the representatives of the case lists of ../src/cases_b.py as lists of line codes (144 a + 12 b + c).
Nothing here needs to be trusted: Lean proves that the lists are complete."""
import sys; sys.path.insert(0, '../src')
import cases_b as cb
def code(L):
    a, b, c = sorted(x[1] if x[0] == 0 else 9 + x[1] for x in L); return 144*a + 12*b + c
out = ['/-\nCopyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.\nWritten by `gen_data.py`.\n-/\n', '/-! Representatives of the systems of lines through the three far vertices (`t = 4`). -/\n', 'namespace Star52\n']
for nm, f in (('r0', cb.r0), ('r1', cb.r1), ('r2', cb.r2), ('r3', cb.r3)):
    S = [sorted(map(code, s)) for s, op, P in f()]; P = {tuple(tuple(sorted(d.items())) for d in P) for s, op, P in f()}
    print(nm, len(S), P, file=sys.stderr)
    out.append(f'def reps{nm[1]} : List (List Nat) := [\n' + ',\n'.join('  [' + ', '.join(map(str, s)) + ']' for s in S) + ']\n')
out.append('end Star52'); open('Star52/Data.lean', 'w').write('\n'.join(out) + '\n')
