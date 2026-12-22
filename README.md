# R(C₄, K₁,₅₂) = 60

**Raul Gonzalez-Nicolas**, December 2026. One value, new to our knowledge, for Erdős Problems
[#552](https://www.erdosproblems.com/552) and [#85](https://www.erdosproblems.com/85). Computer-assisted proof.
Archived at Zenodo: [10.5281/zenodo.25541246](https://doi.org/10.5281/zenodo.25541246) (version 1.0, without the Lean part). The DOI
[10.5281/zenodo.25541245](https://doi.org/10.5281/zenodo.25541245) always leads to the latest version.

**Theorem.** Every graph on 60 vertices with minimum degree at least 8 contains a 4-cycle. Hence R(C₄, K₁,₅₂) = 60.

**Corollary.** The smallest bipartite graph of girth 10 with degrees 4 on one side and 3 on the other has 147 vertices.

The full argument is in [`PROOF.md`](PROOF.md). In short: such a graph must be 8-regular; around a fixed vertex only one or three vertices are left over; following how these few
vertices are attached splits the problem, up to symmetry, into 408 + 3195 finite cases; and each case is a Boolean formula whose unsatisfiability has a machine-checked proof. No symmetry of the graph is assumed.

## Check it

Needs Python 3 and gcc, no other package.

```
python3 src/check.py 8        # about 35 min of CPU time (2.5 min on 16 threads): the two explicit examples, the case lists, and the hash of all 3603 formulas against data/results_*.txt
```

The value is also verified in Lean 4, in [`lean/`](lean/README.md): a theorem says that R(C₄, K₁,₅₂) = 60 if 3653 listed formulas are unsatisfiable, and a checker that is proved correct in Lean checks those formulas.
Two things there come from `src/`, and neither has to be trusted: the solver is derived from `src/sat2.c`, and the list of representatives was generated with `src/cases_b.py` (Lean proves that it is complete).

`src/check.py` does not repeat the solver runs, so it could not detect invented results; the next commands can. To repeat the runs (some hours on 16 threads; delete `data/results_*.txt` first, or give case names to redo a few):

```
mkdir -p bin && gcc -O3 -march=native -o bin/sat2 src/sat2.c -lm && gcc -O3 -march=native -o bin/rupcheck2 src/rupcheck2.c
python3 src/run.py b 2 r3_60 r2_10      # two cases
python3 src/control.py 8                # positive control of the encoders, 20 s
python3 src/run.py a 12 && python3 src/run.py b 12
```

| file | content |
|---|---|
| `src/cases_a.py`, `src/cases_b.py`, `src/linecase.py` | generate the case lists `data/cases_a.txt`, `data/cases_b.txt` |
| `src/encode_a.py`, `src/encode_b.py` | write the formula of one case |
| `src/sat2.c` | our SAT solver; it does not need to be trusted |
| `src/rupcheck2.c` | the proof checker, about 120 lines; it does need to be trusted, together with the encoders and the programs that make the case lists |
| `data/results_a.txt`, `data/results_b.txt` | verdict of the checker and hash of the formula, for every case |
| `src/control.py`, `data/control40.txt` | positive control: the encoders must accept C₄-free regular graphs that exist, on 40 and 63 vertices, from every root |
| `data/g59.txt` | C₄-free graph on 59 vertices with minimum degree 7 (lower bound) |
| `data/lines63.txt` | 84 triples on 63 points (the graph of the corollary) |
| `lean/` | the Lean verification; its README says what is proved and what has to be trusted |

The proofs themselves are not stored: they are checked while they are written, and `run.py` produces them again.

## What was known

- Boza, [arXiv:2409.12770v2](https://arxiv.org/abs/2409.12770) (June 2026), gives R(C₄, K₁,₅₂) ∈ {60, 61} in the table. The upper bound 61 is due to Parsons (1975). The lower bound is therefore not new.
- Waddle, [c4-star-ramsey](https://github.com/zach7036/c4-star-ramsey), proves R(C₄, K₁,₃₉) = 46 and R(C₄, K₁,₅₁) = 59 and says that f(52) and beyond are work in progress and not claimed there.
- Canli, [quantavane-erdos552](https://github.com/arhancanli/quantavane-erdos552), gives independent SAT-based proofs of the same two values and does not treat n = 52.
- For the corollary: Araujo-Pardo, Ramos-Rivera and Jajcay ([arXiv:1907.11568](https://arxiv.org/abs/1907.11568)) quote a theorem of Filipovski, Ramos-Rivera and Jajcay (Discrete Math. 342, 2019) that excludes bipartite
  (m, n; g)-graphs of excess at most 4 for g ≥ 10 not divisible by 4. The case of 140 vertices has excess 7 over the counting bound 133. Erskine and Tuite ([arXiv:2201.07117](https://arxiv.org/abs/2201.07117))
  give the lower bound 57 for 4-regular 3-uniform hypergraphs of girth 5. We found no source for the exact value 63 (147).

To our knowledge, as of 22 December 2026, neither value had been published. Corrections are welcome.

## What this does not show

It does not solve Problem #552 or Problem #85, which concern all n or all large n. In the notation of #85 it gives f(60) = 8 (see `PROOF.md`). It says nothing about 51, 61, 62 or 64 vertices.

## Use of AI

The argument, the programs and the text were produced by Claude (Opus 5.6, Anthropic) running in Claude Code, under the author's direction. A second instance of the same model, given no opinion
on whether the claim was right, reviewed the work in two rounds. In the first, before the runs had finished, it enumerated the cases with its own programs, matched every clause of the 3603
formulas to a rule derived from `PROOF.md`, and tried to make the checker accept false proofs. In the second it reviewed the corollary, the final results, `check.py`, `run.py` and `control.py`, and solved 15
formulas again. It found no error in the argument; it found two incomplete justifications in the text, one incomplete subcase in the corollary, and defects in the package, which were repaired. A third instance reviewed the Lean part, see `lean/README.md`. Two harmless
remarks on `rupcheck2.c` remain open: it accepts a contradictory cube (`run.py` never gives it a cube), and its reader assumes a well-formed formula file. No human expert has refereed the work.

## Licence

Code: MIT. Text and data: CC BY 4.0.
