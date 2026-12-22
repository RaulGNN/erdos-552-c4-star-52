# Lean verification of R(C₄, K₁,₅₂) = 60

Lean 4.35.0 with Mathlib. The proof has two parts.

**1. A theorem** (`Star52/Main.lean`), with the axioms `propext`, `Classical.choice`, `Quot.sound` only:

```lean
theorem graphRamsey_cycleFour_star52_of_unsat (H : ∀ c ∈ cases, Unsat c.formula) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 52)) = 60
```

`cases` is a list of 3653 cases written in Lean, and `c.formula` is a list of clauses computed from `c` by a Lean function. The lower bound (`lower`) does not use `H`.

**2. The hypothesis `H`** is checked by running a program, `star52`, compiled from Lean. For each case it computes the formula, reads the steps of a proof found by an ordinary SAT solver, and checks every step.
The checker (`St.step` in `Star52/Sat.lean`) carries a proof that its answer is right: `St.unsat : done = true → Unsat F`. `Main.lean` can print `VERIFIED i` only through a function that asks for a proof of
`Unsat c.formula`. So neither the solver nor the format of its output needs to be trusted.

**What has to be trusted.** For part 1: the Lean kernel, and that the statement means what it should (read `graphRamsey` in `Star52/Main.lean` and the Mathlib definitions it uses). For part 2, also: the Lean
compiler and runtime and the C compiler; the short program `Main.lean`; `check_all.py` and Python, which count the cases; and that the runs recorded in `results.txt` took place.
Part 2 is a run of a verified program, not a term checked by the kernel: the kernel has not seen the 3653 refutations, and there is no Lean theorem without the hypothesis `H`.

## Check it

```
lake exe cache get && lake build                       # the theorem: about 3 min after the download of Mathlib; at most about 2.5 GB per file, plus Mathlib
lake build star52 && gcc -O3 -march=native -o solver solver.c
python3 check_all.py again                             # solves and checks 24 cases of all kinds again
python3 check_all.py                                   # compares the SHA-256 of the 3653 formulas with results.txt; solves only cases without a line
rm results.txt && python3 check_all.py 12              # everything again: about 2.5 hours on 12 threads; it can be interrupted and continued
```

With the complete `results.txt` of this repository the fourth command checks only that the file belongs to these formulas. It could not detect invented results; the third and the last can.
(The recorded run was made with an earlier version of `check_all.py`, which did not write the hashes; they were added when it finished, computed by the same `star52` program. Since the start of the run only comments
were changed in the files from which `star52` is built.)

## Files

| file | content |
|---|---|
| `Star52/Sat.lean` | clauses, the checker and its proof |
| `Star52/Formula.lean` | the formula of a case |
| `Star52/Data.lean`, `Star52/Cases.lean` | the list of cases: 39 + 11 that show that the lists are complete, 408 with three triangles at the root, 3195 with four triangles at every vertex |
| `Star52/Graph.lean`, `Star52/Sound.lean` | a graph with the assumptions of a case satisfies the formula of the case (`Case.sat`) |
| `Star52/Frame.lean`, `Star52/Root.lean` | every graph can be named around a root (`layout`) |
| `Star52/Names.lean`, `Star52/Normal.lean` | changes of names, and the normal form of the labels |
| `Star52/Table.lean`, `Star52/Witness.lean`, `Star52/Tables*.lean` | each of the about 17 000 combinations of lines or misses is carried to a listed case; tables checked by the kernel |
| `Star52/Apply.lean`, `Star52/Three.lean`, `Star52/Four.lean` | the two halves of the upper bound |
| `Star52/Main.lean` | regularity, the graph on 59 vertices, the theorem |
| `Main.lean` | the program `star52` |
| `solver.c` | the solver of `../src/sat2.c`, changed to write proofs with hints; not trusted |
| `Gen.lean`, `gen_data.py` | write `Witness.lean` and `Data.lean`; not trusted |
| `check_all.py`, `results.txt` | runs all cases; the results |

## Notes

- A formula that is contradictory by construction does no harm: `Case.sat` proves that a graph with the assumptions of the case would satisfy the formula. For example, 282 of the cases with the three far vertices on a line
  already contain a 4-cycle. Not every listed case is needed either: the proof uses only 79 of the 406 cases with the pattern `pat0`.
- A hostile proof can make `star52 check` use much memory, because the length of a clause is not bounded, or fail; it cannot make it print `VERIFIED`. A case index that is not a number is read as 0.
- Review: another instance of the model that wrote the proof, given no opinion on whether the claim was right, rebuilt the project, wrote its own encoder (25 formulas agree clause by clause), broke the formulas on purpose (the Lean
  proof then fails), attacked the checker with about 400 false proofs of satisfiable formulas (none accepted), and solved 103 formulas with CaDiCaL (all unsatisfiable). It found no error in the proof; it found
  defects in `check_all.py`, in the automatic checks and in this file, which were repaired. No human expert has refereed the work.

The case lists and the encoding differ in details from those of `../src`, which were not used as a source of truth: here the completeness of the lists is proved in Lean, partly by means of the first 50 formulas.
