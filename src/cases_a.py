"""cases_a.py -- the 408 formulas of case A: name MISS P7 P8 (groups numbered from 0, "-" = not set).  See PROOF.md, section 2."""
import itertools as it
print("c1a 0:6,1:7,2:4,4:2,3:5,5:3 - -"); print("c1b 0:6,2:7,1:4,4:1,3:5,5:3 - -")
P = ['+'.join(p) for p in it.combinations(['own', 'other'] + list(map(str, range(6))), 2)]
for i, p in enumerate(P):
    for j, q in enumerate(P):
        if i <= j: print(f"c0_{i}_{j} 0:2,2:0,1:4,4:1,3:5,5:3 {p} {q}")
