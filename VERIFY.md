# Replaying and auditing the companion

## Clean run

Use a fresh checkout or extract the source archive into an empty directory on a case-sensitive filesystem. Run the following from the directory containing this file.

~~~sh
python3 -B verify.py
~~~

This requires Python 3.10 or newer with the standard library, Git, Bash, and Lean with Lake. With elan, local toolchain selection uses [lean-toolchain](lean/lean-toolchain). The pinned compiler is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. [lakefile.toml](lean/lakefile.toml) requires Mathlib v4.33.1. [lake-manifest.json](lean/lake-manifest.json) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and eight other packages. Leave the manifest intact.

If the Mathlib cache is absent the driver runs `lake exe cache get` in `lean/`. To use existing offline dependencies, set `MATHLIB_PACKAGES` to the absolute path of the directory containing the nine Git checkouts and their cached build trees. Put the pinned Lean binary on PATH or set `LEAN_BIN` to its absolute path. The archived run used this offline path with Python 3.12.11 and Linux x86-64. The network bootstrap was not exercised in that run.

The [driver](verify.py) checks the source manifest and import order, runs the independent examples and invokes [check.sh](lean/check.sh). [dependencies.py](lean/dependencies.py) compares each checkout HEAD against the manifest. The checker verifies the compiler commit and creates a fresh temporary output directory. Its search path begins with that directory and otherwise contains the dependency libraries. No previously compiled companion files are used. [modules.txt](lean/modules.txt) lists the exact compilation order. Warnings are fatal. The temporary files are removed on exit. Success ends with `Fresh Lean and exact checks passed.`

## What the evidence says

1. Each checked source prints the axiom dependencies of named declarations. [inspect_reports.py](lean/inspect_reports.py) checks the exact sequence of reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The driver also exercises that parser against a forbidden dependency, a renamed result, a missing report and duplicate output. Those are mutations of saved text.
2. [Routes.lean.in](lean/Routes.lean.in) traverses project constants referenced in declaration bodies, including opaque theorem bodies. It requires selected links and also checks deliberate gaps. It traces the four theorems on matrix products to the transcript law, the escaping-moment lemma and the algorithm, the results on sparse extremes to the timing bound, the second-moment estimate and concentration, `stable_confined` to Lemmas 5 and 6 and the finite tree argument, `scalar_confined` to the bound for matrix products and the simulation theorem, `stable_attained` to the Lipschitz bound and the choice of the seeds, and `Band.pricedRegion_eq` to both directions of the one-schedule theorem. The tree bound does not invoke the analytic interpolation, and the proof of the sign does not establish that the tilt achieves its premise. This diagnostic does not check semantic correspondence to the manuscript.
3. [exact.py](tests/exact.py) uses rational Gram calculations, literal path arrays, and exhaustive signed-support counts through nine sites. These tests include examples that would fail if the initial information were delayed, the round budget ignored, the suffix dropped, the skew part overlooked, or the signs traded for deterministic positive values. The examples are independent of Lean. They provide no substitute for an unproved probabilistic step.
4. [clean.log](evidence/clean.log) records a fresh project build on an allocated Big Red 200 compute node. For I/O efficiency it used a node-local copy of compiler and dependency binaries. [mirror.py](evidence/mirror.py) is the site-specific comparison script, and [mirror.log](evidence/mirror.log) records its environment and per-directory results. Each mirrored file was compared bytewise via SHA-256 with the corresponding installed file. The directory digests combine the hexadecimal file digests in sorted path order. The optional `LEAN_BINARY_MIRROR` setting is reserved for such an independently checked search path. Leave it unset for a normal replay.
5. A Git HEAD check cannot certify that a cache was faithfully compiled from those sources. The usual trusted inputs include the pinned compiler, package sources, installed dependency artifacts and execution environment. The archived build recompiled all companion code and relied on cached dependencies.

## Shorter checks

~~~sh
python3 -B verify.py records
python3 -B verify.py tests
~~~

The first checks both digest inventories and parses the archived log, including the mutation tests. It runs no proof checker. The second checks the source inventory and runs just the exact examples. To examine the two hash lists use [sources.sha256](evidence/sources.sha256) and [records.sha256](evidence/records.sha256). The driver can also print each list in canonical order using `source-list` and `record-list`. Compare against a trusted copy before regenerating any evidence. A digest list stored with the files checks consistency. Compare with an independently obtained digest to establish authenticity.
