# Proof map

Equation and section numbers refer to *Stable Gaussian projections and adaptive linear measurements*. All Lean names below have prefix `Access.`, except those written with `Band.`. The [replay](evidence/clean.log) reports the axioms of 369 named declarations. Its final section traces selected dependencies in the proof terms. Follow the source links for the hypotheses.

## Matrix products

Theorem 2 and the part of Theorem 1 about products are proved from the definitions, with no assumption beyond the three standard axioms. The statements to read are `rounds_confined`, `rounds_attained`, `products_confined` and `products_attained` in [Theorems](lean/Theorems.lean).

**Definitions.** [Region](lean/Region.lean) defines `Schedule`, the inputs (a uniform seed and independent Gaussian increments), the sigma-fields `before`, the two inequalities of (2) as `Delayed`, the output law (3), the distances `W2` and `distW2`, and the regions `region r u` and `roundRegion r m u` as closures. [Procedure](lean/Procedure.lean) defines a procedure with a seed. In each round it requests $XV$ and then $X^\top H$, both of width $w$, through arbitrary measurable functions of the seed and all earlier replies. It then returns an orthonormal frame. An empty request is the zero matrix. The theorems use $\sqrt{d/n}\to u$ with $d\to\infty$. The real number $u$ is otherwise unrestricted in Lean, where zero is allowed.

**Confinement** (`rounds_upper`, `products_upper`). For each tolerance there is $\kappa>0$ with failure probability at most $e^{-\kappa d}$, uniformly over all procedures whose widths are at most $\kappa d$, respectively whose total number of columns is at most $\kappa d$.

| Step of Section 4 or 2 | Modules |
|---|---|
| Conditional law of the unseen part (6), and an exact simulation of the transcript of any adaptive sequence of requests | [Reveal](lean/Reveal.lean), [Micro](lean/Micro.lean), [Machine](lean/Machine.lean), [Run](lean/Run.lean), [Path](lean/Path.lean), [Persist](lean/Persist.lean) |
| Length, column and staircase bounds with exponential tails | [Tail](lean/Tail.lean), [Net](lean/Net.lean), [Size](lean/Size.lean) |
| Empirical test averages, uniformly over the coefficients chosen last | [Past](lean/Past.lean), [Sums](lean/Sums.lean), [Mesh](lean/Mesh.lean), [Good](lean/Good.lean), [Event](lean/Event.lean), [Trials](lean/Trials.lean) |
| Additional information, small violations and escaping second moment (Lemma 4) | [Marks](lean/Marks.lean), [Slack](lean/Slack.lean), [Escape](lean/Escape.lean), with [Couple](lean/Couple.lean), [Normal](lean/Normal.lean), [Cross](lean/Cross.lean) |
| Weak limit of increments and shifts, and its uniform form | [Limit](lean/Limit.lean), [Triangle](lean/Triangle.lean), [Cells](lean/Cells.lean) |
| Blocks for fixed rounds, groups of small trace otherwise | [Block](lean/Block.lean), [Passes](lean/Passes.lean), [Transfer](lean/Transfer.lean), [Groups](lean/Groups.lean) |
| Conclusion | [Confine](lean/Confine.lean) |

The Lean proof exposes one direction at a time, where the paper reveals blocks and uses the polar factor of a block. Uniformity comes from a compactness argument. It gives no explicit value of $\kappa$.

**Attainment** (`rounds_lower`, `products_lower`). For each member of a region and each tolerance, a deterministic procedure succeeds with probability tending to one.

| Step of Section 3 | Modules |
|---|---|
| Completion and orthogonal directions, (4) | [Seed](lean/Seed.lean) and its imports, [Decompose](lean/Decompose.lean), [Timely](lean/Timely.lean) |
| Chronological orthogonalization, (5), and approximation by bounded continuous functions | [Chrono](lean/Chrono.lean), [Approx](lean/Approx.lean), [Frame](lean/Frame.lean), [Member](lean/Member.lean), [Assemble](lean/Assemble.lean), [Attain](lean/Attain.lean) |
| The algorithm as a procedure, and its transcript | [Plan](lean/Plan.lean), [Replay](lean/Replay.lean) |
| Computed increments follow the ideal ones | [Samples](lean/Samples.lean), [Small](lean/Small.lean), [Follow](lean/Follow.lean), [Rows](lean/Rows.lean), [Reach](lean/Reach.lean) |
| At most $r$ columns in every request | [Slim](lean/Slim.lean) |
| Choice of the seed, and the passage from finitely many increments to rounds | [Achieve](lean/Achieve.lean), [Prepend](lean/Prepend.lean) |

**Lipschitz bound and noise stability** (`stable_attained`). The row functions of a plan are Lipschitz, as in the paper.

| Step of "Stability and cost" | Modules |
|---|---|
| Normalizing and one orthogonalization step are stable away from zero | [Nudge](lean/Nudge.lean) |
| The frame is a Lipschitz function of the matrix while no normalized vector is short | [Nearby](lean/Nearby.lean) |
| For suitable fixed seeds no normalized vector is short, with probability tending to one | [Firm](lean/Firm.lean), [Typical](lean/Typical.lean) |
| The operator norm of a Gaussian matrix | [Spread](lean/Spread.lean) |
| Conclusion, noise stability and the sample lower bound of Theorem 3 | [Lipschitz](lean/Lipschitz.lean) |

`Near.finish_lip` is stronger than the bound in the paper: the Frobenius distance of two frames is at most $C/\sqrt n$ times the operator norm of the difference of the two matrices. With it, noise stability follows at once, since a matrix and its noisy copy are both in the good set with high probability and differ by little in operator norm. So Lean does not use the Kirszbraun extension or the Hermite expansion of the paper. [Nudge](lean/Nudge.lean), [Firm](lean/Firm.lean), [Typical](lean/Typical.lean), the tail bound in [Spread](lean/Spread.lean) and the definitions in [Nearby](lean/Nearby.lean) are copied from the empty bands companion at commit b8ae4b0. The operation count is not formalized.

## Noise-stable procedures

`stable_confined` in [Seedwise](lean/Seedwise.lean) is the part of Theorem 1 about stable procedures. It is proved from the definitions, with no assumption beyond the three standard axioms. The frame may depend on all of the data and on a seed with an arbitrary law, and `stable` is condition (1) of the paper written with `defect` from [Stable](lean/Stable.lean). The dimensions satisfy $\sqrt{d/n}\to u>0$ with $d\to\infty$. The conclusion is that the $W_2$ distance from the law of the rows to `region r u` tends to zero in probability. There is no rate.

| Step | Modules |
|---|---|
| Averaging the frame over fresh noise makes it insensitive to one of many blocks of the data | [Smooth](lean/Smooth.lean), [Influence](lean/Influence.lean) |
| One record cell and one overlap path for all leaves of a tree (Lemma 5) | [Nodes](lean/Nodes.lean), [Axes](lean/Axes.lean), [Foliage](lean/Foliage.lean), [Shadow](lean/Shadow.lean), [Shade](lean/Shade.lean), [Cuts](lean/Cuts.lean), [Energy](lean/Energy.lean), [Raster](lean/Raster.lean), [Thicket](lean/Thicket.lean), [Branching](lean/Branching.lean), [Stable](lean/Stable.lean) |
| Overlaps are nearly nonnegative after a small random tilt | [Gibbs](lean/Gibbs.lean), [Positive](lean/Positive.lean), [Positivity](lean/Positivity.lean), [Cone](lean/Cone.lean) |
| The common rotation (Lemma 6) | [Hull](lean/Hull.lean), [Fields](lean/Fields.lean), [Stride](lean/Stride.lean), [Common](lean/Common.lean), [Absorb](lean/Absorb.lean), [Alignment](lean/Alignment.lean), with [Rotation](lean/Rotation.lean), [Powers](lean/Powers.lean), [Hermitian](lean/Hermitian.lean), [Tests](lean/Tests.lean) |
| The tree, its displacement and the row law read from it (Section 7) | [Canopy](lean/Canopy.lean), [Lift](lean/Lift.lean), [Timber](lean/Timber.lean), [Arbor](lean/Arbor.lean), with [PathSum](lean/PathSum.lean), [Average](lean/Average.lean), [Node](lean/Node.lean) |
| Conclusion, then the seed | [Gauge](lean/Gauge.lean), [Twin](lean/Twin.lean), [Steady](lean/Steady.lean), [Summit](lean/Summit.lean), [Seedwise](lean/Seedwise.lean) |

Lean takes a different route from the paper in two places. For Lemma 5 it averages the frame over fresh noise and uses the Maurey and Pisier inequality, where the paper truncates a Hermite expansion and uses hypercontractivity. It also picks the coordinates of the tree at finite dimension, by an energy increment, without passing to weak limits. For Lemma 6 it moves the Gaussian field in many small steps over a finite net of states, where the paper uses a continuous interpolation, and it derives the positivity of overlaps directly from Gaussian integration by parts.

## Scalar measurements

`scalar_confined` and `scalar_attained` in [Scalar](lean/Scalar.lean) are the two directions of Theorem 1 for adaptive scalar linear measurements, and `scalar_upper` is the exponential bound. A procedure is a `Multi.Survey` of [Survey](lean/Survey.lean). Question $j$ is a matrix chosen from the seed and the earlier answers, the answer is exact, and the frame is returned after $k$ questions. Choices are arbitrary measurable functions.

| Step | Modules |
|---|---|
| Few scalar questions are replaced by few matrix products on a coupled matrix (the role of Theorem 10 of Zhang and Sun) | [Stretch](lean/Stretch.lean), [Tensor](lean/Tensor.lean), [Grow](lean/Grow.lean), [Pick](lean/Pick.lean), [Adaptive](lean/Adaptive.lean), [State](lean/State.lean), [Inv](lean/Inv.lean), [Moves](lean/Moves.lean), [Chain](lean/Chain.lean), [Walk](lean/Walk.lean), [Rounding](lean/Rounding.lean), [Opnorm](lean/Opnorm.lean), [Cover](lean/Cover.lean), [Coupled](lean/Coupled.lean), [Protocol](lean/Protocol.lean), [Simulation](lean/Simulation.lean), [Questions](lean/Questions.lean) |
| The bound for matrix products applies to the coupled matrix, and the rows move by little | [Scalar](lean/Scalar.lean) |

`Simulate.questions_by_products` is [Zhang and Sun](https://arxiv.org/abs/2612.24697)'s Theorem 10 without explicit rates, by a different proof. It and the modules it needs are copied from the multiclass margins companion at commit 1a3e89b, with `Couple` renamed to `Coupled` and two definitions restated in [Stretch](lean/Stretch.lean). For attainment, a fixed number of rounds of products with $r$ columns is a list of $O(n+d)$ scalar questions.

## Sparse extremes

Theorem 3 is proved from the definitions. The statements to read are `restricted_score`, `products_score_upper` and `products_score_lower` in [Loss](lean/Loss.lean), `stable_score_upper`, `scalar_score_upper` and `scalar_score_lower` in [Sampling](lean/Sampling.lean), `stable_score_lower` in [Lipschitz](lean/Lipschitz.lean) and `explicit_fit`, `free_score`, `sample_score` and `region_strict` in [Strict](lean/Strict.lean).

**Definitions.** [Score](lean/Score.lean) defines $F_p$ as a supremum over weights in $[0,1]$ with mean $p$, which splits ties. `gain p` is $\sqrt{H_p}$. [Fits](lean/Fits.lean) defines `free r n d`, the region $\mathcal U_r(u)$ along given dimensions. `threeNormal r p a` in [Witness](lean/Witness.lean) is a standard Gaussian vector in dimension $r+1$ whose first coordinate is shifted by $\pm a/\sqrt p$ with probability $p/2$ each.

| Step of Section 9 | Modules |
|---|---|
| $F_p$ is 1-Lipschitz in $W_2$ | [Score](lean/Score.lean) |
| How early the exceptional points must be known (§9.1), directly on the finite schedule in place of Brownian motion | [Partial](lean/Partial.lean), [Peak](lean/Peak.lean), [Timing](lean/Timing.lean), [Hitting](lean/Hitting.lean), [Ceiling](lean/Ceiling.lean) |
| The matching restricted displacement | [Quantile](lean/Quantile.lean), [Floor](lean/Floor.lean) |
| Limit for the restricted region and samples of product procedures | [Loss](lean/Loss.lean) |
| Unrestricted upper bound by a union bound over signed supports | [Joint](lean/Joint.lean), [Extreme](lean/Extreme.lean), [Longest](lean/Longest.lean) |
| Proposition 8: one signed choice, all choices together through the second moment, and concentration | [Mixture](lean/Mixture.lean), [Lucky](lean/Lucky.lean), [Witness](lean/Witness.lean), [Window](lean/Window.lean), [Moment](lean/Moment.lean), [Lottery](lean/Lottery.lean), [Blowup](lean/Blowup.lean), [Fits](lean/Fits.lean), [Chance](lean/Chance.lean) |
| Limits and strict inclusion | [Strict](lean/Strict.lean) |

Lean proves Proposition 8 in every rank at once. The remaining axes are fixed coordinate vectors, so the law is the mixture times independent standard normals. Concentration uses the interpolation argument of Maurey and Pisier with exponent $2s^2/\pi^2$, which is enough here.

## Partial results

| Paper step | Lean conclusion | Essential inputs still supplied |
|---|---|---|
| §6, Lemma 6, (10)–(12) | [Rotation.finite_tests](lean/Tests.lean), [Rotation.interpolation](lean/Rotation.lean) | Compact exceptional set and Gram realizations for the first. Regular polar factors and corrected overlap for the second |
| §7, (13) to (14) | [Tree.from_rotation](lean/TreeFrame.lean) | Common rotation data, directional Gram lower bounds and finite tree paths |
| §7, freshness after (15) | [Tree.fresh](lean/Fresh.lean) | Law of the uniform draw from an independent child array, existence of the iterated weak limits |

[Design.predictable](lean/Seed.lean) and [Product.grouped](lean/Transcript.lean) are statements about finite data that belong to Sections 3 and 4. The full proofs above reuse the construction behind the first and replace the second by their own version.

## From the two prediction bounds to orthogonal directions

Use the real space $X=\mathbb R^r$ in Lean. Here $X$ is the type of a test vector, distinct from the data matrix. Map $x$ to $D^\top x$ in real $L^2$. Write the rows of $L_j=(S_j-S_{j-1})^{1/2}$ in chronological order as linear forms $\ell_i$, starting at index zero. Call their number $N$. In the ordinary construction the total squared row sum on $x$ is $\|x\|^2$. For fixed rounds omit the first block. The total is then $x^\top(I-S_1)x$. The initial empty function block is reserved separately in the paper.

For every row of block $j$ use the same sigma-field $\mathcal F_{j-1}$. Extend the sequence constantly after the last row. The second hypothesis in [Seed.lean](lean/Seed.lean) concerning errors uses Mathlib's `condExpL2`. The squared prediction loss must be at most the total row sum minus the sum **through the current row**. Since the sum through the entire block is larger, (2) implies this in both variants. The first bound is precisely the total Gram bound in that variant. The additional seed input is a countably infinite list of disjoint measurable events in the first available field with positive mass. For a uniform initial seed take the intervals $(2^{-j-1},2^{-j}]$.

The conclusion `Built` in [Realize.lean](lean/Realize.lean) gives a finite auxiliary summand, a completion and unit vectors satisfying [Selection](lean/Residual.lean). The vectors are mutually orthogonal, their function parts are available at the specified dates, they have the prescribed cross inner products, and their weighted sum is the completed displacement. Projecting onto the function summand recovers the original displacement.

- [Seed](lean/Seed.lean) derives infinite dimension from indicator functions. [Predict](lean/Predict.lean) passes from conditional expectations to the nested subspaces.
- [Defect](lean/Defect.lean) factors a nonnegative difference of Grams. [Augment](lean/Augment.lean) proves that making the extra coordinates available initially preserves the squared prediction errors.
- [Direction](lean/Direction.lean), [Residual](lean/Residual.lean) and [Select](lean/Select.lean) justify choosing each new unit vector, including rank-deficient cases. [Construct](lean/Construct.lean) proves exact exhaustion. The proofs are existential and noncomputable.

The modules listed under attainment supply the square roots, the row indexing, the seed events and everything after this decomposition.

## Finite charge bound and tests for stability

In [Transcript.lean](lean/Transcript.lean), fix a unit vector $x$. The Lean variable `L i` is $L_i x$ in (7), padded with zero coordinates to a common width. The contraction `U i` selects the leading transpose coordinates, or is zero for the first block. The isometries `D i` are the left blocks $B_{i-1}$ for $i>1$. For the zero first block one can adjoin a separate orthogonal summand and embed there. Thus `h i` is $H_i x/\sqrt n$ in the original summand and the summed squared coefficients are one. The two finite sets are the prefix just before and through the group. For a singleton set `known = true`, since its shift is available before its Gaussian draw. Otherwise the group weight is at most the trace mesh. The conclusion includes both the delayed bound and the sharper total $1-\|L_1x\|^2$. Only the latter needs the zero first block.

The modules listed under confinement prove the probabilistic part of this section for products, and those under scalar measurements reduce to it.

For the common rotation, [Powers](lean/Powers.lean) detects nonreal values by a negative real part of some positive power. [Hermitian](lean/Hermitian.lean) applies this to $(x+iy)^*B(x+iy)$, deriving symmetry, positivity and the upper bound $B\preceq K$ from all tests and the two Grams. [Tests](lean/Tests.lean) extracts a finite family with a strictly positive margin for each test on its open set. The input is any compact set of compatible cross Grams disjoint from the desired interval. The paper gives compactness via the two-state block Gram and normalizes the detecting tests. Lean obtains the positivity of overlaps in its own way, in the modules listed under noise-stable procedures.

[Rotation](lean/Rotation.lean) works pointwise with isometries $U$ satisfying $UU^\top A=A$ and the analogous second draw. It proves equality of the two gradient Grams expressed by $V=A-UD$, $W=-U^\top V$. For a corrected cross Gram in $[0,K]$ it proves the nonnegative sign of the symmetrized pairing. The paper's polar formulas and continuous interpolation are not formalized. The small-step proof of Lemma 6 replaces them.

## Tree

For [TreeFrame.lean](lean/TreeFrame.lean), use the map $-H^\top/(u\sqrt n)$, the common isometric embedding $U$, and $q_\alpha=Q_\alpha x$ for a fixed unit direction. The scalar argument `r` is $x^\top R_jx$, a lower bound on the inner products in the node, and `t` is $1/\sqrt m$. The node's leaves are indexed by a child and a within-child index. List the nonroot vertices as block indices. Supply the common prefix, the full sets of $m$ path vertices and disjoint child subtrees. The conclusion gives the raw second moment and the squared error in (14), already divided by the row count.

[PathSum](lean/PathSum.lean) proves contraction and the disjoint suffix budget. [Average](lean/Average.lean) proves the pairwise variance identity. [Node](lean/Node.lean) combines them, retaining the $1/\sqrt b$ term.

For [Tree.Draw](lean/Branch.lean) include a uniform row and a uniform parent node at the given depth in the sample space. The array lists the next increments at its children. Conditional on either choice of indices the joint law is the same product law, so the mixed array still has independent entries. The past record can depend on this whole array. The integral identity is the law of the past paired with a uniform child chosen after the array is drawn. [Child](lean/Child.lean) bounds the discrepancy for bounded product tests by a variance calculation. [Fresh](lean/Fresh.lean) first takes weak limits at fixed branching factor and then along branching factors tending to infinity. It proves the specified marginal law and independence from the recorded past. No prelimit independence of the past from all children is required.

[TreeFrame](lean/TreeFrame.lean), [Child](lean/Child.lean), [Branch](lean/Branch.lean) and [Fresh](lean/Fresh.lean) follow the paper's wording of this section. `stable_confined` does not use them and builds a finite tree directly.

## Signed sparse search

Fix the first signed support $S$ of size $k>0$ in $U$ of size $n$. Set $q=k/n$, $L=\log(1/p)$, $d$ equal to the column count and $s$ equal to the relative chi-square excess. For the second support $T$ sum over all $k$-subsets. Give every site an independent relative sign. On the intersection multiply it by the first sign to obtain the second sign and use it directly elsewhere. Unused bits off $T$ repeat each choice equally often. In Lean take the finite index type to be $U$ itself. The denominator `count U S` is $\binom nk2^n$. The absolute value of the signed sum on the intersection divided by $k$ is $t=|\rho|$.

- [Pair](lean/Pair.lean) proves (19) in per-coordinate units. Its `single s` is $nI_n(s)/d$ and `pair s (t^2)` is $nJ_n/d$. The separate lemma `small_tilt` checks the Gaussian transform's parameter range.
- [Support](lean/Support.lean) and [Expand](lean/Expand.lean) count inclusions without replacement and expand the product over $S$. [Signs](lean/Signs.lean) sums over Boolean assignments. [Uniform](lean/Uniform.lean) uses the positive power series and $q e^L\le1$ to match the exponent at $v=2tL/(1+t^2)$. [Overlap](lean/Overlap.lean) proves (20) in counts.
- [Compensate](lean/Compensate.lean) cancels the pair saving against overlap rarity when $ds^2/4\le k(L-1)$. [Second](lean/Second.lean) sums over $0,1/k,\ldots,1$. Supply $0\le s\le1/2$ and a joint success probability `J T σ` bounded by $\exp(-d\,\mathrm{pair}(s,t^2))$ for every choice. This is the paper's Gaussian Chernoff input. The theorem bounds the sum by the count times $2(k+1)\exp(-2d\,\mathrm{single}(s))$. Dividing and averaging over the first signed choice gives the paper's second-moment bound. [Joint](lean/Joint.lean) and [Lottery](lean/Lottery.lean) supply the Gaussian input and use the bound.

## One schedule

`Band.pricedRegion_eq` in [OneSchedule](lean/OneSchedule.lean) is Theorem 7. `Band.pricedRegion r u` is the set of laws for which one continuous schedule passes every price, with the past of the motion generated by its seed and path, and the theorem says that it equals `region r u`. `Band.one_schedule` shows that it does not matter on which motion along the schedule the prices are tested. `Band.one_sequence` gives the one sequence of displacements with the exact output law, and `Band.reach_nonempty` gives exact couplings from the seed when $u\ne0$.

| Step of Section 8 | Modules |
|---|---|
| Schedules, prices, the budget and integration by parts | [StieltjesSum](lean/StieltjesSum.lean), [MatrixPrice](lean/MatrixPrice.lean), [MatrixParts](lean/MatrixParts.lean) |
| Gaussian motions along a schedule, the cost of a displacement, and existence of such motions | [PathMotion](lean/PathMotion.lean), [Isogauss](lean/Isogauss.lean), [PathVectors](lean/PathVectors.lean), [PathExists](lean/PathExists.lean) |
| Every law of the region passes all prices on one schedule | [CoarseView](lean/CoarseView.lean), [CoarseRows](lean/CoarseRows.lean), [PathWalk](lean/PathWalk.lean), [PathRows](lean/PathRows.lean), [PathRealize](lean/PathRealize.lean), [RowLimits](lean/RowLimits.lean), [PathLimit](lean/PathLimit.lean), [PathJoin](lean/PathJoin.lean), [PathForward](lean/PathForward.lean) |
| A law that passes all prices on one schedule is in the region | [PathSplit](lean/PathSplit.lean), [PathRamp](lean/PathRamp.lean), [PathConverse](lean/PathConverse.lean) |

These modules are copied from the [empty bands companion](https://github.com/joshnunley/empty-bands) at commit 454d7fe, which needs the same theorem. [RowLimits](lean/RowLimits.lean) keeps only the lemmas of its `RegionCompact` that are used here, with four lemmas of its `Compact`, so the projection pursuit library is not needed. A few files change an import, and two lemmas moved, one from its `MotionExists` to [PathExists](lean/PathExists.lean) and one from its `NextStep` to [CoarseView](lean/CoarseView.lean). Each copied file records this in a comment.

## Further boundaries

The operation count in §3 and the cited unrestricted comparison in §8 remain written. This project imports no declarations from the previous unrestricted projection companion. It proves no statement about the earlier pressure formula.
