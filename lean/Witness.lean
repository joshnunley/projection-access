import Lucky
import Signs

/-! The explicit law that needs full access: a standard Gaussian vector whose first coordinate is
shifted by `± a/√p` with probability `p/2` each. A signed choice of a fraction `p` of the rows with
nearly balanced signs and a long combination produces this law. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

/-- The sign of a group: rows that are not chosen, and rows with either sign. -/
def val : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

/-- The probabilities of the groups. -/
noncomputable def prior (p : ℝ) : Option Bool → ℝ
  | none => 1 - p
  | some _ => p / 2

/-- The displacement of a group. -/
noncomputable def hoist (r : ℕ) (b : ℝ) (γ : Option Bool) : Fin (r + 1) → ℝ :=
  (b * val γ) • Pi.single 0 1

/-- The mixture of three Gaussian laws in Proposition 8, followed by `r` further independent
standard normal coordinates. -/
noncomputable def threeNormal (r : ℕ) (p a : ℝ) : Measure (Fin (r + 1) → ℝ) :=
  mix (prior p) (hoist r (a / √p))

lemma prior_sum (p : ℝ) : ∑ γ, prior p γ = 1 := by
  simp [prior, Fintype.sum_option]
  ring

lemma threeNormal_prob {r : ℕ} {p a : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (threeNormal r p a) := by
  refine mix_prob (fun γ => ?_) (prior_sum p) _
  rcases γ with _ | b
  · simp only [prior]; linarith
  · simp only [prior]; linarith

section choice
variable {n : ℕ}

/-- The group of a row under a signed choice. -/
def mark (S : Finset (Fin n)) (σ : Fin n → Bool) (i : Fin n) : Option Bool :=
  if i ∈ S then some (σ i) else none

/-- The unit vector of a signed choice. -/
noncomputable def wt (S : Finset (Fin n)) (σ : Fin n → Bool) (i : Fin n) : ℝ :=
  (√(S.card : ℝ))⁻¹ * val (mark S σ i)

lemma val_sq (S : Finset (Fin n)) (σ : Fin n → Bool) (i : Fin n) :
    val (mark S σ i) * val (mark S σ i) = if i ∈ S then 1 else 0 := by
  unfold mark
  by_cases h : i ∈ S
  · rw [if_pos h, if_pos h]; cases σ i <;> simp [val]
  · rw [if_neg h, if_neg h]; simp [val]

lemma val_sum (S : Finset (Fin n)) (σ : Fin n → Bool) :
    ∑ i, val (mark S σ i) * val (mark S σ i) = S.card := by
  simp_rw [val_sq]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma wt_unit {S : Finset (Fin n)} (σ : Fin n → Bool) (hS : 0 < S.card) :
    wt S σ ⬝ᵥ wt S σ = 1 := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS
  have h1 : wt S σ ⬝ᵥ wt S σ = (√(S.card : ℝ))⁻¹ * (√(S.card : ℝ))⁻¹ *
      ∑ i, val (mark S σ i) * val (mark S σ i) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold wt; ring
  rw [h1, val_sum, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']

lemma fiber_none (S : Finset (Fin n)) (σ : Fin n → Bool) :
    ((fiber (mark S σ) none).card : ℝ) = n - S.card := by
  have h1 : fiber (mark S σ) none = Sᶜ := by
    ext i
    simp only [fiber, mark, Finset.mem_compl]
    by_cases h : i ∈ S <;> simp [h]
  rw [h1, Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
  simpa using Finset.card_le_univ S

lemma fiber_some (S : Finset (Fin n)) (σ : Fin n → Bool) (b : Bool) :
    2 * ((fiber (mark S σ) (some b)).card : ℝ) =
      S.card + (if b then 1 else -1) * Sparse.signed S σ := by
  have h1 : ((fiber (mark S σ) (some b)).card : ℝ) =
      ∑ i, if i ∈ S then (if σ i = b then 1 else 0) else 0 := by
    rw [fiber, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold mark
    by_cases h : i ∈ S <;> by_cases h2 : σ i = b <;> simp [h, h2]
  have h2 : (S.card : ℝ) = ∑ i, if i ∈ S then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2, Sparse.signed, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · simp only [if_pos h]
    cases b <;> cases σ i <;> norm_num
  · simp [h]

end choice

/-- The component of a Gaussian array along a unit vector is bounded in probability. -/
lemma component_tail {n r : ℕ} {w : Fin n → ℝ} (hw : w ⬝ᵥ w = 1) {t : ℝ} (ht : 0 < t) :
    gm (Fin n) (Fin (r + 1)) {G | t ≤ (∑ j, w j * G j 0) ^ 2} ≤ ENNReal.ofReal (1 / t) := by
  have h1 : gm (Fin n) (Fin (r + 1)) {G | t ≤ (∑ j, w j * G j 0) ^ 2} =
      gaussianReal 0 1 {x | t ≤ x ^ 2} := by
    have m1 : MeasurableSet {x : ℝ | t ≤ x ^ 2} := measurableSet_le measurable_const (by fun_prop)
    have h2 : (gm (Fin n) (Fin (r + 1))).map (fun G => comb w G 0) = gaussianReal 0 1 := by
      have h3 := (measurePreserving_eval (fun _ : Fin (r + 1) => gaussianReal 0 1) 0).map_eq
      rw [← h3]
      change _ = (gv (Fin (r + 1))).map _
      rw [← comb_law (κ := Fin (r + 1)) hw, Measure.map_map (measurable_pi_apply 0)
        (measurable_comb w)]
      rfl
    rw [← h2, Measure.map_apply (by fun_prop) m1]
    congr 1
    ext G
    simp [comb, Finset.sum_apply]
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x : ℝ => sq_nonneg x) h2 t
  have h4 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h5 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h5
    simpa using h5
  rw [h1, ← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h4] at h3
  rw [le_div_iff₀ ht, mul_comm]
  exact h3

/-- The pushed array of a signed choice is near the shifted array. -/
lemma push_near {n r : ℕ} (hn : 0 < n) {S : Finset (Fin n)} (σ : Fin n → Bool) (hS : 0 < S.card)
    (b l : ℝ) (G : Fin n → Fin (r + 1) → ℝ) :
    W2 (rowLaw (push (wt S σ) l G)) (rowLaw fun i => G i + hoist r b (mark S σ i)) ≤
      ENNReal.ofReal (|l - ∑ j, wt S σ j * G j 0 - b * √(S.card : ℝ)| / √n) := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.2 hS
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set t := ∑ j, wt S σ j * G j 0 with ht
  refine (W2_rowLaw _ _ hn).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h1 : ∀ i, (push (wt S σ) l G i - (G i + hoist r b (mark S σ i))) ⬝ᵥ
      (push (wt S σ) l G i - (G i + hoist r b (mark S σ i))) =
      ((√(S.card : ℝ))⁻¹ * (l - t) - b) ^ 2 * (val (mark S σ i) * val (mark S σ i)) := by
    intro i
    have h2 : push (wt S σ) l G i - (G i + hoist r b (mark S σ i)) =
        (((√(S.card : ℝ))⁻¹ * (l - t) - b) * val (mark S σ i)) •
          (Pi.single 0 1 : Fin (r + 1) → ℝ) := by
      unfold push hoist
      rw [← ht, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      unfold wt
      ring
    rw [h2, smul_dotProduct, dotProduct_smul, single_dotProduct, Pi.single_eq_same, smul_eq_mul,
      smul_eq_mul]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, val_sum]
  have h2 : (n : ℝ)⁻¹ * (((√(S.card : ℝ))⁻¹ * (l - t) - b) ^ 2 * S.card) =
      (|l - t - b * √(S.card : ℝ)| / √n) ^ 2 := by
    rw [div_pow, sq_abs, Real.sq_sqrt hn'.le]
    have h3 : √(S.card : ℝ) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have h4 : (S.card : ℝ) = √(S.card : ℝ) ^ 2 := (Real.sq_sqrt hc.le).symm
    nth_rw 2 [h4]
    field_simp
  rw [h2, Real.sqrt_sq (by positivity)]

section limit
variable {r : ℕ} {p a ε : ℝ} {n : ℕ → ℕ} {S : ∀ k, Finset (Fin (n k))} {σ : ∀ k, Fin (n k) → Bool}
  {l : ℕ → ℝ}

/-- Along growing sizes every nearly balanced choice with the right length produces the law. -/
theorem push_prob (h0 : 0 < p) (h1 : p < 1) (hε : 0 < ε) (hn : ∀ k, 0 < n k)
    (hn' : Tendsto n atTop atTop) (hS : ∀ k, 0 < (S k).card)
    (hp : Tendsto (fun k => ((S k).card / n k : ℝ)) atTop (𝓝 p))
    (hσ : ∀ k, Sparse.signed (S k) (σ k) ^ 2 ≤ 2 * (S k).card)
    (hl : ∀ k, |l k / √(n k : ℝ) - a| ≤ ε / 8) :
    Tendsto (fun k => gm (Fin (n k)) (Fin (r + 1))
      {G | ENNReal.ofReal ε ≤ W2 (rowLaw (push (wt (S k) (σ k)) (l k) G)) (threeNormal r p a)})
      atTop (𝓝 0) := by
  have hN : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn'
  have n0 : ∀ k, (0 : ℝ) < n k := fun k => Nat.cast_pos.2 (hn k)
  -- the signs are balanced in the limit
  have s0 : Tendsto (fun k => Sparse.signed (S k) (σ k) / n k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => √(2 / (n k : ℝ))) atTop (𝓝 0) := by
      simpa using (hN.const_div_atTop 2).sqrt
    refine squeeze_zero_norm (fun k => ?_) h2
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [div_pow, div_le_div_iff₀ (by have := n0 k; positivity) (n0 k)]
    have h3 : ((S k).card : ℝ) ≤ n k := by
      have := Finset.card_le_univ (S k)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith [hσ k, n0 k]
  have hg : ∀ γ, Tendsto (fun k => ((fiber (mark (S k) (σ k)) γ).card / n k : ℝ)) atTop
      (𝓝 (prior p γ)) := by
    intro γ
    rcases γ with _ | b
    · have h2 := hp.const_sub 1
      refine h2.congr fun k => ?_
      rw [fiber_none, sub_div, div_self (n0 k).ne']
    · have h2 := (hp.add (s0.const_mul (if b then 1 else -1 : ℝ))).div_const 2
      rw [mul_zero, add_zero] at h2
      refine h2.congr fun k => ?_
      have h3 := fiber_some (S k) (σ k) b
      have h4 := (n0 k).ne'
      field_simp
      linarith
  have p0 : ∀ γ, 0 < prior p γ := fun γ => by
    rcases γ with _ | b
    · simp only [prior]; linarith
    · simp only [prior]; linarith
  have h2 := groups_prob hn hn' p0 (prior_sum p) hg (hoist r (a / √p)) (half_pos hε)
  have h3 : Tendsto (fun k => ENNReal.ofReal (1 / ((ε / 8) ^ 2 * n k))) atTop (𝓝 0) := by
    have := (hN.const_mul_atTop (show 0 < (ε / 8) ^ 2 by positivity)).const_div_atTop 1
    simpa using ENNReal.tendsto_ofReal this
  have h4 : Tendsto (fun k => a / √p * √((S k).card / n k : ℝ)) atTop (𝓝 a) := by
    have h5 := (hp.sqrt).const_mul (a / √p)
    rwa [div_mul_cancel₀ _ (Real.sqrt_pos.2 h0).ne'] at h5
  have h5 : ∀ᶠ k in atTop, |a / √p * √((S k).card / n k : ℝ) - a| ≤ ε / 8 := by
    have := (Metric.tendsto_nhds.1 h4) (ε / 8) (by positivity)
    exact this.mono fun k hk => by rw [← Real.dist_eq]; exact hk.le
  have h6 := h3.add h2
  rw [add_zero] at h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6
    (Eventually.of_forall fun k => zero_le) ?_
  filter_upwards [h5] with k h5
  refine (measure_mono fun G hG => ?_).trans ((measure_union_le _ _).trans (add_le_add_left
    (component_tail (r := r) (wt_unit (σ k) (hS k)) (mul_pos (by positivity) (n0 k))) _))
  by_contra h7
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h7 hG
  obtain ⟨h7, h8⟩ := h7
  set t := ∑ j, wt (S k) (σ k) j * G j 0 with ht
  have sn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 (n0 k)
  have h9 : |t| / √(n k : ℝ) ≤ ε / 8 := by
    rw [div_le_iff₀ sn]
    refine abs_le_of_sq_le_sq (le_trans h7.le (le_of_eq ?_)) (by positivity)
    rw [mul_pow, Real.sq_sqrt (n0 k).le]
  have h10 : |l k - t - a / √p * √((S k).card : ℝ)| / √(n k : ℝ) ≤ 3 * (ε / 8) := by
    have h11 : (l k - t - a / √p * √((S k).card : ℝ)) / √(n k : ℝ) =
        (l k / √(n k : ℝ) - a) - t / √(n k : ℝ) -
          (a / √p * √((S k).card / n k : ℝ) - a) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
    have h12 : |t / √(n k : ℝ)| ≤ ε / 8 := by rwa [abs_div, abs_of_pos sn]
    have h13 : |l k - t - a / √p * √((S k).card : ℝ)| / √(n k : ℝ) =
        |(l k - t - a / √p * √((S k).card : ℝ)) / √(n k : ℝ)| := by
      rw [abs_div, abs_of_pos sn]
    rw [h13, h11]
    have e1 := abs_le.1 (hl k)
    have e2 := abs_le.1 h12
    have e3 := abs_le.1 h5
    exact abs_le.2 ⟨by linarith [e1.1, e2.2, e3.2], by linarith [e1.2, e2.1, e3.1]⟩
  have h11 := (push_near (hn k) (σ k) (hS k) (a / √p) (l k) G).trans (ENNReal.ofReal_le_ofReal h10)
  have := rowLaw_prob (hn k) (fun i => G i + hoist r (a / √p) (mark (S k) (σ k) i))
  have h12 := (W2_triangle (rowLaw (push (wt (S k) (σ k)) (l k) G))
    (rowLaw fun i => G i + hoist r (a / √p) (mark (S k) (σ k) i)) (threeNormal r p a)).trans_lt
    (ENNReal.add_lt_add_of_le_of_lt (h11.trans_lt ENNReal.ofReal_lt_top).ne h11 h8)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h12
  exact absurd (hG.trans h12.le) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)))

/-- The same uniformly over all nearly balanced choices and lengths. -/
theorem push_uniform (h0 : 0 < p) (h1 : p < 1) (hε : 0 < ε) (hn : ∀ k, 0 < n k)
    (hn' : Tendsto n atTop atTop) {K : ℕ → ℕ} (hK : ∀ᶠ k in atTop, 0 < K k)
    (hp : Tendsto (fun k => (K k / n k : ℝ)) atTop (𝓝 p)) :
    ∀ᶠ k in atTop, ∀ (S : Finset (Fin (n k))) (σ : Fin (n k) → Bool) (l : ℝ), S.card = K k →
      Sparse.signed S σ ^ 2 ≤ 2 * S.card → |l / √(n k : ℝ) - a| ≤ ε / 8 →
      gm (Fin (n k)) (Fin (r + 1))
        {G | ENNReal.ofReal ε ≤ W2 (rowLaw (push (wt S σ) l G)) (threeNormal r p a)} ≤ 1 / 2 := by
  by_contra h
  have h2 := (not_eventually.1 h).and_eventually hK
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop h2
  have h4 : ∀ j, ∃ (S : Finset (Fin (n (φ j)))) (σ : Fin (n (φ j)) → Bool) (l : ℝ),
      S.card = K (φ j) ∧ Sparse.signed S σ ^ 2 ≤ 2 * S.card ∧ |l / √(n (φ j) : ℝ) - a| ≤ ε / 8 ∧
      1 / 2 < gm (Fin (n (φ j))) (Fin (r + 1))
        {G | ENNReal.ofReal ε ≤ W2 (rowLaw (push (wt S σ) l G)) (threeNormal r p a)} := by
    intro j
    have h5 := (h3 j).1
    push Not at h5
    exact h5
  choose S σ l k1 k2 k3 k4 using h4
  have h5 := push_prob (r := r) (n := fun j => n (φ j)) (S := S) (σ := σ) (l := l) h0 h1 hε
    (fun j => hn _) (hn'.comp hφ.tendsto_atTop) (fun j => by rw [k1 j]; exact (h3 j).2)
    ((hp.comp hφ.tendsto_atTop).congr fun j => by simp only [Function.comp_apply, k1 j]) k2 k3
  obtain ⟨j, hj⟩ := (h5.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 / 2 by simp))).exists
  exact absurd hj (not_lt.2 (k4 j).le)

end limit

end Access

#print axioms Access.push_uniform
