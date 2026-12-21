# Proof map

Equation and section numbers refer to *Stable Gaussian projections and adaptive linear measurements*. All Lean names below have prefix `Access.`. The [replay](evidence/clean.log) reports the axioms of 86 named declarations. Its final section traces selected dependencies in the proof terms. Follow the source links for the hypotheses.

| Paper step | Lean conclusion | Essential inputs still supplied |
|---|---|---|
| §3.1, (2) to (4) | [Design.predictable](lean/Seed.lean) | Ordered rows of the covariance factors, their budget inequalities, positive-mass initial seed events |
| §4.1–2, (8) and grouped predictors | [Product.grouped](lean/Transcript.lean) | Orthogonal transcript blocks, normalized coefficients, retained indices and mesh bound |
| §6, Lemma 6, (10)–(12) | [Rotation.finite_tests](lean/Tests.lean), [Rotation.interpolation](lean/Rotation.lean) | Compact exceptional set and Gram realizations for the first. Regular polar factors and corrected overlap for the second |
| §7, (13) to (14) | [Tree.from_rotation](lean/TreeFrame.lean) | Common rotation data, directional Gram lower bounds and finite tree paths |
| §7, freshness after (15) | [Tree.fresh](lean/Fresh.lean) | Law of the uniform draw from an independent child array, existence of the iterated weak limits |
| §9.2, Proposition 8, (19), (20) and second moment | [Sparse.second](lean/Second.lean) | Joint Gaussian exponential upper bound per pair, finite parameter inequalities |

## From the two prediction bounds to orthogonal directions

Use the real space $X=\mathbb R^r$ in Lean. Here $X$ is the type of a test vector, distinct from the data matrix. Map $x$ to $D^\top x$ in real $L^2$. Write the rows of $L_j=(S_j-S_{j-1})^{1/2}$ in chronological order as linear forms $\ell_i$, starting at index zero. Call their number $N$. In the ordinary construction the total squared row sum on $x$ is $\|x\|^2$. For fixed rounds omit the first block. The total is then $x^\top(I-S_1)x$. The initial empty function block is reserved separately in the paper.

For every row of block $j$ use the same sigma-field $\mathcal F_{j-1}$. Extend the sequence constantly after the last row. The second hypothesis in [Seed.lean](lean/Seed.lean) concerning errors uses Mathlib's `condExpL2`. The squared prediction loss must be at most the total row sum minus the sum **through the current row**. Since the sum through the entire block is larger, (2) implies this in both variants. The first bound is precisely the total Gram bound in that variant. The additional seed input is a countably infinite list of disjoint measurable events in the first available field with positive mass. For a uniform initial seed take the intervals $(2^{-j-1},2^{-j}]$.

The conclusion `Built` in [Realize.lean](lean/Realize.lean) gives a finite auxiliary summand, a completion and unit vectors satisfying [Selection](lean/Residual.lean). The vectors are mutually orthogonal, their function parts are available at the specified dates, they have the prescribed cross inner products, and their weighted sum is the completed displacement. Projecting onto the function summand recovers the original displacement.

- [Seed](lean/Seed.lean) derives infinite dimension from indicator functions. [Predict](lean/Predict.lean) passes from conditional expectations to the nested subspaces.
- [Defect](lean/Defect.lean) factors a nonnegative difference of Grams. [Augment](lean/Augment.lean) proves that making the extra coordinates available initially preserves the squared prediction errors.
- [Direction](lean/Direction.lean), [Residual](lean/Residual.lean) and [Select](lean/Select.lean) justify choosing each new unit vector, including rank-deficient cases. [Construct](lean/Construct.lean) proves exact exhaustion. The proofs are existential and noncomputable.

The spectral square roots and row indexing, chronological orthogonalization of the function parts in (5), approximation, Gaussian sampling, QR limit, cost, seed fixing and stability of the implemented algorithm are written arguments.

## Transcript and stability

In [Transcript.lean](lean/Transcript.lean), fix a unit vector $x$. The Lean variable `L i` is $L_i x$ in (7), padded with zero coordinates to a common width. The contraction `U i` selects the leading transpose coordinates, or is zero for the first block. The isometries `D i` are the left blocks $B_{i-1}$ for $i>1$. For the zero first block one can adjoin a separate orthogonal summand and embed there. Thus `h i` is $H_i x/\sqrt n$ in the original summand and the summed squared coefficients are one. The two finite sets are the prefix just before and through the group. For a singleton set `known = true`, since its shift is available before its Gaussian draw. Otherwise the group weight is at most the trace mesh. The conclusion includes both the delayed bound and the sharper total $1-\|L_1x\|^2$. Only the latter needs the zero first block.

The enhanced transcript, polar and Gaussian error estimates, uniformity over adaptively chosen coefficients, compactness, and the reduction from scalar measurements by Zhang and Sun's Theorem 10 are written. No concentration or algorithmic result follows from the finite charge bound alone.

For the common rotation, [Powers](lean/Powers.lean) detects nonreal values by a negative real part of some positive power. [Hermitian](lean/Hermitian.lean) applies this to $(x+iy)^*B(x+iy)$, deriving symmetry, positivity and the upper bound $B\preceq K$ from all tests and the two Grams. [Tests](lean/Tests.lean) extracts a finite family with a strictly positive margin for each test on its open set. The input is any compact set of compatible cross Grams disjoint from the desired interval. The paper gives compactness via the two-state block Gram and normalizes the detecting tests. The scalar tilt theorem, its application to tensor powers and the tilt cost are written.

[Rotation](lean/Rotation.lean) works pointwise with isometries $U$ satisfying $UU^\top A=A$ and the analogous second draw. It proves equality of the two gradient Grams expressed by $V=A-UD$, $W=-U^\top V$. For a corrected cross Gram in $[0,K]$ it proves the nonnegative sign of the symmetrized pairing. The regularity and polar formulas, Hessian bound, replacement error, Gaussian interpolation, smoothing and limit operations remain written. In particular the sign and the finite exceptional-set tests are separate implications.

## Tree

For [TreeFrame.lean](lean/TreeFrame.lean), use the map $-H^\top/(u\sqrt n)$, the common isometric embedding $U$, and $q_\alpha=Q_\alpha x$ for a fixed unit direction. The scalar argument `r` is $x^\top R_jx$, a lower bound on the inner products in the node, and `t` is $1/\sqrt m$. The node's leaves are indexed by a child and a within-child index. List the nonroot vertices as block indices. Supply the common prefix, the full sets of $m$ path vertices and disjoint child subtrees. The conclusion gives the raw second moment and the squared error in (14), already divided by the row count.

[PathSum](lean/PathSum.lean) proves contraction and the disjoint suffix budget. [Average](lean/Average.lean) proves the pairwise variance identity. [Node](lean/Node.lean) combines them, retaining the $1/\sqrt b$ term.

For [Tree.Draw](lean/Branch.lean) include a uniform row and a uniform parent node at the given depth in the sample space. The array lists the next increments at its children. Conditional on either choice of indices the joint law is the same product law, so the mixed array still has independent entries. The past record can depend on this whole array. The integral identity is the law of the past paired with a uniform child chosen after the array is drawn. [Child](lean/Child.lean) bounds the discrepancy for bounded product tests by a variance calculation. [Fresh](lean/Fresh.lean) first takes weak limits at fixed branching factor and then along branching factors tending to infinity. It proves the specified marginal law and independence from the recorded past. No prelimit independence of the past from all children is required.

The stable branching event in Lemma 5, lifting to exact Grams, existence of the common map and tree increments, subsequence selection, second-moment and predictability transfers and slack removal are written.

## Signed sparse search

Fix the first signed support $S$ of size $k>0$ in $U$ of size $n$. Set $q=k/n$, $L=\log(1/p)$, $d$ equal to the column count and $s$ equal to the relative chi-square excess. For the second support $T$ sum over all $k$-subsets. Give every site an independent relative sign. On the intersection multiply it by the first sign to obtain the second sign and use it directly elsewhere. Unused bits off $T$ repeat each choice equally often. In Lean take the finite index type to be $U$ itself. The denominator `count U S` is $\binom nk2^n$. The absolute value of the signed sum on the intersection divided by $k$ is $t=|\rho|$.

- [Pair](lean/Pair.lean) proves (19) in per-coordinate units. Its `single s` is $nI_n(s)/d$ and `pair s (t^2)` is $nJ_n/d$. The separate lemma `small_tilt` checks the Gaussian transform's parameter range.
- [Support](lean/Support.lean) and [Expand](lean/Expand.lean) count inclusions without replacement and expand the product over $S$. [Signs](lean/Signs.lean) sums over Boolean assignments. [Uniform](lean/Uniform.lean) uses the positive power series and $q e^L\le1$ to match the exponent at $v=2tL/(1+t^2)$. [Overlap](lean/Overlap.lean) proves (20) in counts.
- [Compensate](lean/Compensate.lean) cancels the pair saving against overlap rarity when $ds^2/4\le k(L-1)$. [Second](lean/Second.lean) sums over $0,1/k,\ldots,1$. Supply $0\le s\le1/2$ and a joint success probability `J T σ` bounded by $\exp(-d\,\mathrm{pair}(s,t^2))$ for every choice. This is the paper's Gaussian Chernoff input. The theorem bounds the sum by the count times $2(k+1)\exp(-2d\,\mathrm{single}(s))$. Dividing and averaging over the first signed choice gives the paper's second-moment bound.

The Gaussian transforms, single success rate, parameter limits, first-to-second moment comparison, concentration and limiting fitted mixture are written. The restricted Brownian estimates in §9.1 are written in full in the paper.

## Further boundaries

The escaping-moment and fixed-round correction in §2, the continuous schedule and separation argument in §8, and the cited unrestricted comparison all remain written. This project imports no declarations from the previous unrestricted projection companion. It proves no statement about the earlier pressure formula.
