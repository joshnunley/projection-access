import Extreme
import Loss

/-! The unrestricted upper bound along growing dimensions: with probability tending to one no
frame has a score above `u + (1 + δ) √(p log (1/p))`. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

/-- The rate of the squared length near its mean. -/
lemma rate_near {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |rate ((1 + y) ^ 2) - y ^ 2| ≤ 2 * y ^ 3 := by
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; linarith) 2
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h2
  have h3 : y ^ (2 + 1) / (1 - y) ≤ 2 * y ^ 3 := by
    rw [div_le_iff₀ (by linarith), show y ^ (2 + 1) = y ^ 3 by norm_num]
    nlinarith [mul_nonneg (pow_nonneg h0 3) (show 0 ≤ 1 - 2 * y by linarith)]
  have h4 := h2.trans h3
  have h5 : rate ((1 + y) ^ 2) - y ^ 2 =
      -(∑ i ∈ Finset.range 2, (-y) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 + y)) := by
    rw [rate, Real.log_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  rw [h5, abs_neg]
  exact h4

lemma gain_sq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : gain p ^ 2 = p * Real.log (1 / p) :=
  Real.sq_sqrt (mul_nonneg h0.le (Real.log_nonneg ((one_le_div h0).2 h1.le)))

/-- The number of signed choices loses against the rate for a displacement above the gain. -/
lemma rate_beats {u β : ℝ} (hu : 0 < u) (hβ : 1 < β) : ∀ᶠ p : ℝ in 𝓝[>] 0,
    p + p * (Real.log (1 / p) + Real.log 2) < u ^ 2 * rate ((1 + β * gain p / u) ^ 2) := by
  have hβ2 : 1 < β ^ 2 := by nlinarith
  obtain ⟨η, hη0, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 1 + η < β ^ 2 * (1 - η) := by
    refine ⟨(β ^ 2 - 1) / (2 * (β ^ 2 + 1)), by apply div_pos <;> nlinarith, ?_⟩
    have h1 : 0 < 2 * (β ^ 2 + 1) := by positivity
    have h2 : (β ^ 2 - 1) / (2 * (β ^ 2 + 1)) * (β ^ 2 + 1) = (β ^ 2 - 1) / 2 := by field_simp
    nlinarith
  have t1 : Tendsto (fun p => β * gain p / u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_gain.const_mul β).div_const u
  have e1 := t1.eventually (gt_mem_nhds (show 0 < min (η / 2) (1 / 2) by positivity))
  have e2 := tendsto_log_inv.eventually (eventually_gt_atTop ((1 + Real.log 2) / η))
  filter_upwards [e1, e2, small_range] with p h1 h2 hp
  set y := β * gain p / u with hy
  set L := Real.log (1 / p) with hL
  have hg : 0 ≤ gain p := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := (h1.trans_le (min_le_right _ _)).le
  have hy2 : y ≤ η / 2 := (h1.trans_le (min_le_left _ _)).le
  have h3 := (abs_le.1 (rate_near hy0 hy1)).1
  have h4 : u ^ 2 * y ^ 2 = β ^ 2 * (p * L) := by
    rw [hL, ← gain_sq hp.1 hp.2, hy]; field_simp
  have h5 : 1 + Real.log 2 < η * L := by
    have := (div_lt_iff₀ hη0).1 h2; linarith
  have hL0 : 0 < L := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    by_contra h
    nlinarith [mul_nonneg hη0.le (neg_nonneg.2 (not_lt.1 h))]
  have hpL : 0 < p * L := mul_pos hp.1 hL0
  have h6 : p + p * (L + Real.log 2) < (1 + η) * (p * L) := by
    have := mul_lt_mul_of_pos_left h5 hp.1
    nlinarith
  have h7 : u ^ 2 * (y ^ 2 * (1 - η)) ≤ u ^ 2 * rate ((1 + y) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
    have : y ^ 2 * (2 * y) ≤ y ^ 2 * η := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg y)
    nlinarith
  calc _ < (1 + η) * (p * L) := h6
    _ < β ^ 2 * (1 - η) * (p * L) := mul_lt_mul_of_pos_right hη1 hpL
    _ = (1 - η) * (β ^ 2 * (p * L)) := by ring
    _ = u ^ 2 * (y ^ 2 * (1 - η)) := by rw [← h4]; ring
    _ ≤ _ := h7

lemma Growing.rows {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u) (hu : 0 < u) :
    Tendsto (fun k => (n k : ℝ)) atTop atTop := by
  -- the number of rows is the number of columns divided by a convergent ratio
  have h1 : Tendsto (fun k => (√(d k / n k : ℝ) ^ 2)⁻¹) atTop (𝓝 (u ^ 2)⁻¹) :=
    (h.ratio.pow 2).inv₀ (by positivity)
  have h2 := h1.pos_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp h.large)
  refine h2.congr' ?_
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with k hk
  have hn : (0 : ℝ) < n k := Nat.cast_pos.2 (h.pos k)
  have hd : (0 : ℝ) < d k := Nat.cast_pos.2 hk
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

lemma Growing.ratio_sq {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u) :
    Tendsto (fun k => (d k / n k : ℝ)) atTop (𝓝 (u ^ 2)) :=
  (h.ratio.pow 2).congr fun k => Real.sq_sqrt (by positivity)

/-- **Theorem 3, samples, unrestricted upper bound.** For small fixed `p`, with probability tending
to one, no frame chosen with full knowledge of the sample has a score above
`u + (1 + δ) √(p log (1/p))`. -/
theorem extreme_upper {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) : ∀ᶠ p : ℝ in 𝓝[>] 0,
    ∀ {n d : ℕ → ℕ}, Growing n d u →
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ∃ Q : Matrix (Fin (d k)) (Fin 1) ℝ,
        Qᵀ * Q = 1 ∧ u + (1 + δ) * gain p < score p (rowLaw (X * Q))}) atTop (𝓝 0) := by
  filter_upwards [rate_beats hu (show 1 < 1 + δ / 2 by linarith), small_range]
    with p hr hp n d hg
  have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  set y := (1 + δ / 2) * gain p / u with hy
  have y0 : 0 < y := by positivity
  set L := Real.log (1 / p) with hL
  have hn := hg.rows hu
  let K : ℕ → ℕ := fun k => ⌈p * n k⌉₊
  have hn0 : ∀ k, (0 : ℝ) < n k := fun k => Nat.cast_pos.2 (hg.pos k)
  have K1 : ∀ k, p * n k ≤ K k := fun k => Nat.le_ceil _
  have K2 : ∀ k, (K k : ℝ) ≤ p * n k + 1 := fun k =>
    (Nat.ceil_lt_add_one (mul_nonneg hp.1.le (hn0 k).le)).le
  have K0 : ∀ k, 0 < K k := fun k => Nat.ceil_pos.2 (mul_pos hp.1 (hn0 k))
  have K3 : ∀ k, K k ≤ n k := fun k => Nat.ceil_le.2 (by nlinarith [hn0 k, hp.2])
  -- the level
  have t1 : Tendsto (fun k => (K k / (p * n k) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => 1 + (p * n k)⁻¹) atTop (𝓝 1) := by
      simpa using ((hn.const_mul_atTop hp.1).inv_tendsto_atTop).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => ?_) fun k => ?_
    · exact (one_le_div (mul_pos hp.1 (hn0 k))).2 (K1 k)
    · have h2 := mul_pos hp.1 (hn0 k)
      simp only
      rw [div_le_iff₀ h2, add_mul, one_mul, inv_mul_cancel₀ h2.ne']
      exact K2 k
  have t2 : Tendsto (fun k => √(K k / (p * n k)) * (√((1 + y) ^ 2) * √(d k / n k : ℝ))) atTop
      (𝓝 (√1 * (√((1 + y) ^ 2) * u))) := t1.sqrt.mul (hg.ratio.const_mul _)
  have lev : √1 * (√((1 + y) ^ 2) * u) < u + (1 + δ) * gain p := by
    rw [Real.sqrt_one, one_mul, Real.sqrt_sq (by linarith), add_mul, one_mul, hy,
      div_mul_cancel₀ _ hu.ne']
    nlinarith
  -- the exponent
  set c := u ^ 2 * rate ((1 + y) ^ 2) - (p + p * (L + Real.log 2)) with hc
  have c0 : 0 < c := sub_pos.2 hr
  have t3 : Tendsto (fun k => p + (p + (n k : ℝ)⁻¹) * (L + Real.log 2) -
      d k / n k * rate ((1 + y) ^ 2)) atTop (𝓝 (-c)) := by
    have h1 := ((hn.inv_tendsto_atTop.const_add p).mul_const (L + Real.log 2)).const_add p
    have h2 := h1.sub (hg.ratio_sq.mul_const (rate ((1 + y) ^ 2)))
    rw [add_zero] at h2
    rw [show -c = p + p * (L + Real.log 2) - u ^ 2 * rate ((1 + y) ^ 2) by rw [hc]; ring]
    exact h2
  have t4 : Tendsto (fun k => Real.exp (-(c / 2 * n k))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop (half_pos c0))
  have t5 : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(c / 2 * n k)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal t4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t5
    (Eventually.of_forall fun k => zero_le) ?_
  filter_upwards [t2.eventually (gt_mem_nhds lev),
    t3.eventually (gt_mem_nhds (show -c < -(c / 2) by linarith))] with k h1 h2
  have h3 := extreme_tail (d := d k) hp.1 hp.2.le (hg.pos k) (K0 k) (K3 k) (K1 k) (K2 k)
    (show 1 < (1 + y) ^ 2 by nlinarith)
  have h4 : p * n k + (p * n k + 1) * (Real.log (1 / p) + Real.log 2) -
      d k * rate ((1 + y) ^ 2) ≤ -(c / 2 * n k) := by
    have h5 := mul_lt_mul_of_pos_right h2 (hn0 k)
    have h6 : (p + (p + (n k : ℝ)⁻¹) * (L + Real.log 2) - d k / n k * rate ((1 + y) ^ 2)) * n k =
        p * n k + (p * n k + 1) * (Real.log (1 / p) + Real.log 2) -
          d k * rate ((1 + y) ^ 2) := by
      have := (hn0 k).ne'
      rw [← hL]
      field_simp
    rw [← h6]
    linarith
  have h5 := h3.trans (Real.exp_le_exp.2 h4)
  refine le_trans (measure_mono fun X hX => ?_) ((ENNReal.ofReal_le_ofReal h5).trans' (le_of_eq
    (ofReal_measureReal (measure_ne_top _ _)).symm))
  obtain ⟨Q, hQ, h6⟩ := hX
  exact ⟨Q, hQ, h1.trans h6⟩

end Access

#print axioms Access.extreme_upper
