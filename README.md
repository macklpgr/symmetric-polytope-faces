# Centrally symmetric polytopes have more than 2.4^d faces

In 1989 Gil Kalai conjectured that a centrally symmetric convex polytope of dimension d has at least 3^d nonempty faces, counting the polytope itself. The cube has exactly that many. The conjecture is known up to dimension five and open from dimension six.

> **Theorem.** Every centrally symmetric convex polytope of dimension d ≥ 1 has more than **2.40286^d** nonempty faces.

With a longer list of steps, checked only in Lean, the number becomes **2.4028988^d**.

Symmetry is used only once, through the number of complete flags (chains vertex ⊂ edge ⊂ … ⊂ polytope). A centrally symmetric polytope has at least 2^d d! of them. That is Kalai's flag conjecture, and other people proved it: K. Kitamura in Lean, and it also follows from the symmetric Mahler inequality with a theorem of M. Winter. What is new here is the step from flags to faces, which holds for every convex polytope. The paper also shows how far this route can go: there are polytopes in all large dimensions with that many flags and fewer than 2.4353^d faces.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10292](https://hexagonmath.org/2612.10292), [interactive page](https://onlytheorems.com/paper/symmetric-polytope-faces)
- The Lean proof: [Main.lean](lean/Main.lean) states the theorems with Mathlib's own notions
- Tests: [certificate.py](check/certificate.py), [polytopes.py](check/polytopes.py)

A. Bondarenko and D. Poliakova were the first to get a base above 2 in all dimensions, and [their paper](https://arxiv.org/abs/2612.40105) is the starting point of this one. They also announce the bound 2.4^d, without a proof. We don't know their argument, and it may overlap with ours.

## Check it yourself

You need [Lean](https://lean-lang.org/install/). The first build takes a while.

```sh
cd lean
lake exe cache get
lake build
```

The build ends with the axioms behind each theorem. They should be `propext`, `Classical.choice` and `Quot.sound`, the standard three. Our build of this folder on 28 December 2026 passed, with the output in [lean/audit.txt](lean/audit.txt). Lean covers the bounds, including Kitamura's theorem on flags. It does not cover the examples with fewer than 2.4353^d faces.

The tests need only Python 3.

```sh
cd check
python3 certificate.py   # every number in the proof, in exact arithmetic, under a second
python3 polytopes.py     # the lemmas on 44 small polytopes, about half a minute
```

Both ran on this version, with the output in the `.txt` files next to them.

## Who did what

The mathematics was found and written by AI systems run by Mack Grenfell. GPT-6.3 Astra, working in Codex, found the inequalities, the constants and the examples, wrote the Lean proof and adapted Kitamura's to a newer version of Lean. Claude Opus 5.6 checked the arguments again, wrote the paper and the tests, and rebuilt the Lean proof.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The folder [lean/ThirdParty](lean/ThirdParty) has 158 files from [Kitamura's repository](https://github.com/KitaKen1/funk-volume-kalai-flags) and 228 from [OpenAI's library](https://github.com/openai/math), both under Apache 2.0. The licences are in [upstream](lean/ThirdParty/upstream), and [port.patch](lean/ThirdParty/port.patch) shows what we changed.
