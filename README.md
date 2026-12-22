# Stable Gaussian projections and adaptive linear measurements

Verification companion to Joshua Nunley’s paper. It studies the empirical law of the rows of $XQ$ for an iid Gaussian $n$ by $d$ matrix and a fitted orthonormal frame of fixed width. The two restrictions are stability under small Gaussian perturbations and access through $o(nd)$ adaptive scalar linear measurements. Equality refers to confinement and attainability at every fixed positive tolerance in quadratic Wasserstein distance.

## What is proved in Lean

[Theorems.lean](lean/Theorems.lean) states the results on matrix products along sequences of dimensions. [Region.lean](lean/Region.lean) and [Procedure.lean](lean/Procedure.lean) contain the definitions they rest on, namely the prediction problem, both regions of laws, quadratic Wasserstein distance and measurable procedures with a seed. [Seedwise.lean](lean/Seedwise.lean) states confinement for noise-stable procedures, with the stability condition of [Stable.lean](lean/Stable.lean). [Loss.lean](lean/Loss.lean) and [Strict.lean](lean/Strict.lean) state the results on sparse extremes. The score is defined in [Score.lean](lean/Score.lean) and the unrestricted region in [Fits.lean](lean/Fits.lean). No theorem below assumes an unproved result.

| Paper | Lean | Status |
|---|---|---|
| Theorem 2, confinement for a fixed number of rounds of width $o(d)$ | `rounds_confined`, with the exponential bound in `rounds_upper` | Proved |
| Theorem 2, attainment in $m$ rounds of width at most $r$ | `rounds_attained`, `rounds_lower` | Proved |
| Theorem 1, confinement for $o(d)$ products in any number of rounds | `products_confined`, with the exponential bound in `products_upper` | Proved |
| Theorem 1, attainment by a deterministic procedure with a constant number of products | `products_attained`, `products_lower` | Proved |
| Theorem 1, confinement for $o(nd)$ scalar measurements | | Written proof, using a theorem of Zhang and Sun |
| Theorem 1, confinement for noise-stable procedures, with a seed | `stable_confined` | Proved |
| Theorem 1, Lipschitz bound and operation count of the algorithm, hence attainment by a stable procedure | | Written proof |
| Theorem 3, limit for the restricted region with coefficient $2\sqrt2/3$ | `restricted_score` | Proved |
| Theorem 3, limit for unrestricted fits with coefficient 1 | `free_score` | Proved |
| Theorem 3, sample statements | `sample_score` for the unrestricted maximum, `products_score_upper` and `products_score_lower` for matrix products | Proved. The upper bounds for stable procedures and for scalar measurements are not stated in Lean |
| Theorem 3, explicit laws (Proposition 8) and strict inclusion for every $r\ge1$ | `explicit_fit`, `region_strict` | Proved |
| One schedule (Theorem 7) | | Written proof |

The [proof map](PROOFS.md) follows the argument module by module and lists the exact inputs of the partial results.

## Reproduce

From this directory with Python 3.10+, Bash, Git and Lean via elan installed, run

~~~sh
python3 -B verify.py
~~~

The script uses the pinned Mathlib cache, compiles 133 project modules in order, checks 306 named axiom reports, audits selected proof dependencies, and runs small deterministic tests. A fresh dependency fetch needs network access. See [verification details](VERIFY.md) for the offline procedure, versions and trust assumptions.

For a quick inspection, [clean.log](evidence/clean.log) contains the replay, including explicit proof paths and negative controls. [Source hashes](evidence/sources.sha256) cover all proof and test inputs. [Record hashes](evidence/records.sha256) cover the source manifest, guides, environment check and saved replay.

The [exact examples](tests/exact.py) use integers and rational numbers. They illustrate what failures the hypotheses rule out. The paper relies on no simulation or fitted constant. There are no external datasets.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) developed the first version of this companion. Claude (Anthropic) formalized the matrix product, noise-stable confinement and sparse extreme results in Lean (104 of 133 modules), working from written proofs by OpenAI Codex (GPT-6), which also wrote the remaining modules.
