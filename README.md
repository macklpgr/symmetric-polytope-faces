# Centrally symmetric polytopes have more than 2.4^d faces

Count the nonempty faces of a polytope, including the polytope itself. A cube has 27 in dimension three and 3^d in dimension d. In 1989 Gil Kalai conjectured that every centrally symmetric d-polytope has at least that many.

> **Theorem.** Every centrally symmetric convex polytope of dimension d ≥ 1 has more than **2.403^d** nonempty faces.

The proof at 2.403 uses ordinary mathematics and an [exact rational calculation](check/priced.py). Lean proves the bound at 2.4028988. The improvement in the base is small, 0.0001012.

A complete flag is a chain with one face of each dimension. The proof uses symmetry only to obtain at least 2^d d! flags. K. Kitamura proved this flag bound in Lean. It also follows from the symmetric Mahler inequality and a theorem of M. Winter. The passage from flags to faces applies to every convex polytope.

**What flags alone can tell us.** For every sufficiently large d, some d-dimensional section of a cyclic polytope has at least 2^d d! flags and fewer than 2.4353^d nonempty faces. No symmetry is claimed for these examples. Kalai’s conjecture remains open.

- [Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Hexagon](https://hexagonmath.org/2612.10292) · [Interactive example](https://onlytheorems.com/paper/symmetric-polytope-faces)
- [Lean statements](lean/Main.lean) · [Axiom report](lean/audit.txt) · [Exact checks](check/certificate.py) · [Examples](check/polytopes.py)

[Bondarenko and Poliakova](https://arxiv.org/abs/2612.40105) proved the first bound with base above 2 in all dimensions. Their paper is the starting point for this work. They also announce 2.4^d without giving the proof. Their argument may overlap with ours.

## What changed in v1.2.0

The final section of the paper improves the flag-to-face bound. At each step of a flag, we allow several choices of vertex. If few choices are available, we can often recover a face after removing some of those vertices. Counting these faces with weights improves 40 of the 62 estimates used in the new calculation. The [previous edition](https://github.com/macklpgr/symmetric-polytope-faces/releases/tag/v1.1.0) and this one have identical Lean sources.

## What changed in v1.1.0

Theorem 4 now has a Lean proof. The new counting argument uses four lists of exits with fixed multiplicities. Concatenating the resulting walks and appending one-block loops gives the required dimension directly. The base in Theorem 1 is unchanged from the [first edition](https://github.com/macklpgr/symmetric-polytope-faces/releases/tag/v1.0.0), which gave 2.40286 in eight steps and 2.4028988 in 296.

| Result | Where to look |
| --- | --- |
| Symmetric and flag bounds, including the fine version | [Main.lean](lean/Main.lean), theorem names ending in `_fine` |
| Moment curve, polynomial map and positive weights | [Moments.lean](lean/Kalai/Moments.lean) |
| Recovering and counting section faces | [Carrier.lean](lean/Kalai/Carrier.lean), [Slice.lean](lean/Kalai/Slice.lean) |
| Distinct complete flags and their dimensions | [Survival.lean](lean/Kalai/Survival.lean), [SectionFlags.lean](lean/Kalai/SectionFlags.lean) |
| Circulation and padding to every large dimension | [Tours.lean](lean/Kalai/Tours.lean), [Paths.lean](lean/Kalai/Paths.lean) |
| Explicit sections and the final statement | [Kalai.Section.obstruction](lean/Kalai/Obstruction.lean), [flag_count_obstruction](lean/Main.lean) |

Lean proves Theorems 1–4. It uses the case of Lemma 15 with r − J ≥ M and a positive first mark. The general lemma is proved in the paper. The alternative deduction from Kuperberg and Winter and the floating-point limiting estimates are outside the formal proof.

## Check the proofs

Install [Lean](https://lean-lang.org/install/). The package pins Lean and Mathlib 4.37.1. Run from a clean checkout.

```sh
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Kalai Main Audit Funk OAI
```

The build checks the proofs. The audit reports only `propext`, `Classical.choice` and `Quot.sound`. The last command separately replays project and vendored declarations against their imports with Lean’s kernel.

From the repository root, with Python 3.11 or later and no extra packages, run

```sh
python3 check/fine.py
python3 check/certificate.py
python3 check/polytopes.py
python3 check/priced.py
```

The first command regenerates all 296 rows. Divide the seven columns by 10^18 to get the two ranks, the incoming and outgoing heights, the intercept, the tangent point parameter and the slope, in that order. Pages 12–13 derive the two sign cases and the endpoint tests. The second command checks the saved rows with rational intervals, compares them with the regenerated rows and verifies the circulation in Table 2. The third tests 44 polytopes, three products and six small sections. The fourth checks 850 derivative rectangles, the 62 estimates and a positive final margin above 0.000005. The expected results for the second and third commands are [certificate.txt](check/certificate.txt) and [polytopes.txt](check/polytopes.txt).

To rebuild the paper, extract the release asset `source.zip` and run `SOURCE_DATE_EPOCH=1798632000 tectonic main.tex` with Tectonic 0.17.0.

## Who did what

The mathematics was found and written by AI systems run by Mack Grenfell. GPT-6.3 Astra, working in Codex, found the inequalities, the constants and the examples, wrote the Lean proof and adapted Kitamura's to a newer version of Lean. Claude Opus 5.6 checked the arguments again, wrote the paper and the tests, and rebuilt the Lean proof for the first edition. OpenAI Codex developed the finite count, formalized the obstruction and prepared the revised manuscript and certificate checks. Codex agents wrote the new flag comparison and the exact checker for v1.2.0. Other Codex agents checked the arguments and the arithmetic.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The folder [lean/ThirdParty](lean/ThirdParty) has 158 files from [Kitamura's repository](https://github.com/KitaKen1/funk-volume-kalai-flags) and 228 from [OpenAI's library](https://github.com/openai/math), both under Apache 2.0. The licences are in [upstream](lean/ThirdParty/upstream), and [port.patch](lean/ThirdParty/port.patch) shows what we changed.
