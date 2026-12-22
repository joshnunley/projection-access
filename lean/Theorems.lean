import Prepend

/-! The theorems on matrix products in the form of the paper, along sequences of dimensions.

`Procedure Ω n d w r` is a measurable procedure with a seed in `Ω`. In round `j` it asks for `X V`
with `V` of width `w`, and then for `Xᵀ H` with `H` of width `w`. Requests may use the seed and all
earlier replies. After the last round it returns a frame with `r` orthonormal columns.
`P.fitted m (ω, X)` is the empirical law of the rows of `X Q` after `m` rounds. `gmat` is the law of a
matrix with independent standard normal entries, `W2` the quadratic Wasserstein distance, `region r u`
the set of laws of Theorem 1 and `roundRegion r m u` that of Theorem 2. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

/-- Dimensions tending to infinity with a limiting ratio. -/
structure Growing (n d : ℕ → ℕ) (u : ℝ) : Prop where
  pos : ∀ k, 0 < n k
  large : Tendsto d atTop atTop
  ratio : Tendsto (fun k => √(d k / n k : ℝ)) atTop (𝓝 u)

lemma Growing.eventually {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u) {κ : ℝ} (hκ : 0 < κ) (D : ℕ) :
    ∀ᶠ k in atTop, D ≤ d k ∧ |√(d k / n k : ℝ) - u| ≤ κ := by
  filter_upwards [h.large.eventually_ge_atTop D, (Metric.tendsto_nhds.1 h.ratio) κ hκ] with k h1 h2
  exact ⟨h1, by rw [← Real.dist_eq]; exact h2.le⟩

/-- A family of failure probabilities below every positive level tends to zero. -/
lemma tendsto_of_small {f : ℕ → ℝ≥0∞}
    (h : ∀ η > (0 : ℝ), ∀ᶠ k in atTop, f k ≤ ENNReal.ofReal η) : Tendsto f atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ∞ with rfl | h'
  · exact Eventually.of_forall fun _ => le_top
  · filter_upwards [h ε.toReal (ENNReal.toReal_pos hε.ne' h')] with k hk
    rwa [ENNReal.ofReal_toReal h'] at hk

lemma exp_small {κ : ℝ} (hκ : 0 < κ) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ k in atTop, Real.exp (-(κ * d k)) ≤ η := by
  have h1 : Tendsto (fun k => κ * (d k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop hκ
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  exact (h2.eventually (ge_mem_nhds hη)).mono fun _ h => h

/-- If every level can be reached eventually, one sequence of choices reaches all of them. -/
lemma choose_sequence {A : ℕ → Type*} {f : ∀ k, A k → ℝ≥0∞} (a : ∀ k, A k)
    (h : ∀ η > (0 : ℝ), ∀ᶠ k in atTop, ∃ x : A k, f k x ≤ ENNReal.ofReal η) :
    ∃ x : ∀ k, A k, Tendsto (fun k => f k (x k)) atTop (𝓝 0) := by
  have h1 : ∀ k, ∃ x : A k, f k x ≤ (⨅ y, f k y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    by_cases h2 : (⨅ y, f k y) = ∞
    · exact ⟨a k, by rw [h2]; simp⟩
    · have h3 : (⨅ y, f k y) < (⨅ y, f k y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        ENNReal.lt_add_right h2 (by simpa using by positivity)
      obtain ⟨x, hx⟩ := iInf_lt_iff.1 h3
      exact ⟨x, hx.le⟩
  choose x hx using h1
  refine ⟨x, tendsto_of_small fun η hη => ?_⟩
  have h4 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ η / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (half_pos hη))
  filter_upwards [h (η / 2) (half_pos hη), h4] with k ⟨y, hy⟩ h5
  calc f k (x k) ≤ (⨅ y, f k y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := hx k
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add ((iInf_le _ y).trans hy) (ENNReal.ofReal_le_ofReal h5)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- A procedure that asks nothing, for dimensions in which a frame exists. -/
def trivialProcedure (n : ℕ) {d r : ℕ} (hr : r ≤ d) : Procedure Unit n d r r where
  forward _ _ := 0
  backward _ _ := 0
  frame _ := Plan.spare d r
  forward_meas _ := measurable_const
  backward_meas _ := measurable_const
  frame_meas := measurable_const
  orth _ := Plan.spare_orth hr

section sequences
variable {r : ℕ} {u : ℝ} {n d : ℕ → ℕ}

/-- **Theorem 2, first part.** With `m` rounds of width `o(d)`, the distance of the fitted law to
the region for `m` rounds tends to zero in probability, for every sequence of procedures. -/
theorem rounds_confined (h : Growing n d u) {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℕ}
    (hw : Tendsto (fun k => (w k : ℝ) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | ENNReal.ofReal ε ≤ distW2 ((P k).fitted m x) (roundRegion r m u)}) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, D₀, h1⟩ := rounds_upper r m hm u hε
  refine tendsto_of_small fun η hη => ?_
  filter_upwards [h.eventually hκ (max D₀ 1), hw.eventually (ge_mem_nhds hκ),
    exp_small hκ h.large hη] with k h2 h3 h4
  have hd : (0 : ℝ) < d k := by exact_mod_cast (le_max_right D₀ 1).trans h2.1
  exact (h1 (n k) (d k) (w k) (h.pos k) ((le_max_left _ _).trans h2.1) h2.2
    ((div_le_iff₀ hd).1 h3) (Ω k) (μ k) (P k)).trans (ENNReal.ofReal_le_ofReal h4)

/-- **Theorem 2, second part.** Every law of the region for `m` rounds is fitted to any fixed
accuracy, with probability tending to one, by deterministic procedures with `m` rounds and `r`
columns per request. -/
theorem rounds_attained (h : Growing n d u) (hr : ∀ k, r ≤ d k) {m : ℕ}
    {ν : Measure (Fin r → ℝ)} (hν : ν ∈ roundRegion r m u) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ∀ k, Procedure Unit (n k) (d k) r r,
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal ε ≤ W2 ((P k).fitted m ((), X)) ν}) atTop (𝓝 0) := by
  refine choose_sequence (A := fun k => Procedure Unit (n k) (d k) r r)
    (f := fun k P => gmat (Fin (n k)) (Fin (d k))
      {X | ENNReal.ofReal ε ≤ W2 (P.fitted m ((), X)) ν})
    (fun k => trivialProcedure (n k) (hr k)) fun η hη => ?_
  obtain ⟨κ, hκ, D₀, h1⟩ := rounds_lower r m u hν hε hη
  filter_upwards [h.eventually hκ D₀] with k h2
  exact h1 (n k) (d k) (h.pos k) h2.1 h2.2

/-- **Theorem 1 for matrix products, first part.** If the total number of requested columns is
`o(d)`, the distance of the fitted law to the region tends to zero in probability, for every
sequence of procedures. The number of rounds may grow. -/
theorem products_confined (h : Growing n d u) {m w : ℕ → ℕ}
    (hw : Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | ENNReal.ofReal ε ≤ distW2 ((P k).fitted (m k) x) (region r u)}) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, D₀, h1⟩ := products_upper r u hε
  refine tendsto_of_small fun η hη => ?_
  filter_upwards [h.eventually hκ (max D₀ 1), hw.eventually (ge_mem_nhds hκ),
    exp_small hκ h.large hη] with k h2 h3 h4
  have hd : (0 : ℝ) < d k := by exact_mod_cast (le_max_right D₀ 1).trans h2.1
  exact (h1 (n k) (d k) (w k) (m k) (h.pos k) ((le_max_left _ _).trans h2.1) h2.2
    ((div_le_iff₀ hd).1 h3) (Ω k) (μ k) (P k)).trans (ENNReal.ofReal_le_ofReal h4)

/-- **Theorem 1 for matrix products, second part.** Every law of the region is fitted to any fixed
accuracy, with probability tending to one, by deterministic procedures with a constant number of
rounds and `r` columns per request. -/
theorem products_attained (h : Growing n d u) (hr : ∀ k, r ≤ d k)
    {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) r r),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal ε ≤ W2 ((P k).fitted m ((), X)) ν}) atTop (𝓝 0) := by
  obtain ⟨hνP, hν⟩ := hν
  obtain ⟨ν', h1, h2⟩ := hν (ENNReal.ofReal (ε / 2)) (by simpa using by positivity)
  have hν' := outputs_prob ν' h1
  obtain ⟨m, hm⟩ := outputs_rounds h1
  obtain ⟨P, hP⟩ := rounds_attained h hr (subset_closureW2 roundOutputs_prob hm)
    (by positivity : 0 < ε / 2)
  refine ⟨m, P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_⟩
  rw [Set.mem_ofPred_eq] at hX ⊢
  by_contra h5
  refine absurd hX (not_le.2 ?_)
  calc W2 ((P k).fitted m ((), X)) ν ≤ W2 ((P k).fitted m ((), X)) ν' + W2 ν' ν :=
        W2_triangle _ ν' _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [W2_symm ν' ν]; exact ENNReal.add_lt_add (not_le.1 h5) h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end sequences

end Access

#print axioms Access.rounds_confined
#print axioms Access.rounds_attained
#print axioms Access.products_confined
#print axioms Access.products_attained
