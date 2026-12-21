# Stable Gaussian projections and adaptive linear measurements

Verification companion to Joshua Nunley’s paper. It studies the empirical law of the rows of $XQ$ for an iid Gaussian $n$ by $d$ matrix and a fitted orthonormal frame of fixed width. The two restrictions are stability under small Gaussian perturbations and access through $o(nd)$ adaptive scalar linear measurements. Equality refers to confinement and attainability at every fixed positive tolerance in quadratic Wasserstein distance.

## What the checks establish

- [Predictable decomposition](lean/Seed.lean) builds the orthonormal directions needed for the algorithm from conditional second-moment inequalities. It allows singular, noncommuting covariance increments.
- [Transcript bound](lean/Transcript.lean) proves the stronger first-block budget and accounts for exactly which blocks can enter a predictor.
- [Complex tests](lean/Tests.lean) detect cross Grams outside the positive interval. [Rotation](lean/Rotation.lean) checks the sign after symmetrization.
- [Tree estimate](lean/TreeFrame.lean) derives the node loss from literal finite paths and a common linear map. [Fresh increments](lean/Fresh.lean) proves independence through two weak limits with measurable past records that may depend on all children.
- [Sparse search](lean/Second.lean) derives the finite second-moment estimate from a joint Gaussian tail bound. This includes a uniform signed-overlap count.

**The three main theorems have written proofs.** The formal results cover selected steps. For the precise inputs, conclusions, unverified links and equation numbers, read the [proof map](PROOFS.md). In particular the formalization does not derive the full Gaussian comparison, the asymptotics, the scalar-query simulator, or the price characterization.

## Reproduce

From this directory with Python 3.10+, Bash, Git and Lean via elan installed, run

~~~sh
python3 -B verify.py
~~~

The script uses the pinned Mathlib cache, compiles 29 project modules in order, checks 86 named axiom reports, audits selected proof dependencies, and runs small deterministic tests. A fresh dependency fetch needs network access. See [verification details](VERIFY.md) for the offline procedure, versions and trust assumptions.

For a quick inspection, [clean.log](evidence/clean.log) contains the replay, including explicit proof paths and negative controls. [Source hashes](evidence/sources.sha256) cover all proof and test inputs. [Record hashes](evidence/records.sha256) cover the source manifest, guides, environment check and saved replay.

The [exact examples](tests/exact.py) use integers and rational numbers. They illustrate what failures the hypotheses rule out. The paper relies on no simulation or fitted constant. There are no external datasets.

Joshua Nunley directed the research. OpenAI Codex (GPT-6) developed this companion.
