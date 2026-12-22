import Floor
import Theorems
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Theorem 3 of the paper for the restricted region: the largest score is
`u + (2√2/3 + o(1)) √(p log (1/p))` as `p` tends to zero, and the same bounds for the samples of
procedures that use few matrix products. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

/-- The scale `√(p log (1/p))` of the score beyond `u`. -/
noncomputable def gain (p : ℝ) : ℝ := √(p * Real.log (1 / p))

lemma tendsto_log_inv : Tendsto (fun p : ℝ => Real.log (1 / p)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

lemma tendsto_gain : Tendsto gain (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).neg
  simp only [Real.rpow_one] at h1
  have h2 : Tendsto (fun p : ℝ => p * Real.log (1 / p)) (𝓝[>] 0) (𝓝 0) := by
    rw [neg_zero] at h1
    refine h1.congr fun p => ?_
    rw [one_div, Real.log_inv]; ring
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3

lemma small_range : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 :=
  Ioo_mem_nhdsGT zero_lt_one

lemma gain_split {p : ℝ} (h0 : 0 < p) : gain p = √p * √(Real.log (1 / p)) :=
  Real.sqrt_mul h0.le _

lemma sqrt_two_le : √2 ≤ (3 / 2 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- Every output law is square integrable. -/
lemma output_memLp {r J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule J S) (u : ℝ)
    {B : Matrix (Fin r) (Fin r) ℝ} {D : Input r J → Fin r → ℝ} (hD : Delayed J S B D) :
    MemLp (fun x : Fin r → ℝ => x) 2 (outputLaw J S u D) := by
  have h2 : Measurable fun x : Input r J => ∑ j, x.2 j := by fun_prop
  have mZ : MemLp (fun x : Input r J => ∑ j, x.2 j) 2 (inputs J S) := by
    have h1 := gauss_memLp (1 : Matrix (Fin r) (Fin r) ℝ)
    rw [← sum_inputs hS] at h1
    exact h1.comp_measurePreserving ⟨h2, rfl⟩
  have h3 : Measurable fun x : Input r J => ∑ j, x.2 j + u • D x := h2.add (hD.meas.const_smul u)
  exact (memLp_map_measure_iff (g := fun x : Fin r → ℝ => x) aestronglyMeasurable_id
    h3.aemeasurable).2 (mZ.add (hD.sq.const_smul u))

lemma outputs_integrable {u : ℝ} {ν : Measure (Fin 1 → ℝ)} (hν : ν ∈ outputs 1 u) :
    Integrable (fun x : Fin 1 → ℝ => x 0) ν := by
  obtain ⟨J, S, D, hS, hD, rfl⟩ := hν
  have := outputs_prob (outputLaw J S u D) ⟨J, S, D, hS, hD, rfl⟩
  exact ((memLp_pi_iff.1 (output_memLp hS u hD)) 0).integrable (by norm_num)

/-- A law near the region has nearly the score of some output law. -/
lemma score_near {u p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) {μ : Measure (Fin 1 → ℝ)}
    [IsProbabilityMeasure μ] {ε c : ℝ} (hε : 0 < ε) (hc : ∀ ν ∈ outputs 1 u, score p ν ≤ c)
    (h : distW2 μ (region 1 u) < ENNReal.ofReal ε) : score p μ ≤ c + ε := by
  rw [region, distW2_closure _ _ outputs_prob, distW2] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨ν, hν, h2⟩ := h
  have := outputs_prob ν hν
  exact (score_lipschitz h0 h1 (outputs_integrable hν) hε.le h2.le).trans
    (by linarith [hc ν hν])

section limits
variable {u : ℝ}

/-- The upper bound for output laws in the form of the paper. -/
lemma outputs_upper (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ ν ∈ outputs 1 u, score p ν ≤ u + (2 * √2 / 3 + η) * gain p := by
  obtain ⟨k, hk⟩ := exists_nat_gt (9 / η)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 0 < k := Nat.cast_pos.1 hk0
  have hkη : 1 / (k : ℝ) ≤ η / 9 := by
    rw [div_le_iff₀ hk0]
    have := (div_lt_iff₀ hη).1 hk
    linarith
  have hδ : 0 < η / 9 := by positivity
  let θ : ℝ → ℝ := fun p => √p * (√(2 * Real.log (1 / p)) + 1) / u
  have t1 : Tendsto (fun p : ℝ => √p) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.sqrt_zero] at this
  have t2 : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_gain.const_mul √2).add t1).div_const u
    rw [mul_zero, zero_add, zero_div] at h
    refine h.congr' ?_
    filter_upwards [small_range] with p hp
    simp only [θ]
    rw [gain_split hp.1, Real.sqrt_mul zero_le_two]
    ring
  have t3 : Tendsto (fun p => 2 * θ p + 2 * √(2 * θ p)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := t2.const_mul 2
    have h2 := ((Real.continuous_sqrt.tendsto (2 * 0)).comp h1).const_mul 2
    have h3 := h1.add h2
    simpa using h3
  have t4 : Tendsto (fun p : ℝ => √(Real.log (1 / p))) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_inv
  filter_upwards [small_range, t3.eventually (ge_mem_nhds hδ),
    t4.eventually_ge_atTop (((k + 1) + 1 / √(η / 9)) / (η / 2))] with p hp h2 h3 ν hν
  obtain ⟨J, S, D, hS, hD, rfl⟩ := hν
  have h4 := output_score hu hS hD hp.1 hp.2.le hk1 hδ (θ := θ p) rfl
  refine h4.trans ?_
  rw [gain_split hp.1, Real.sqrt_mul zero_le_two]
  set b := √(Real.log (1 / p)) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have h5 : (k + 1) + 1 / √(η / 9) ≤ η / 2 * b := by
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have h6 : √2 * (1 / (k : ℝ) + (η / 9 + (2 * θ p + 2 * √(2 * θ p)))) ≤ η / 2 := by
    calc _ ≤ √2 * (η / 3) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ ≤ 3 / 2 * (η / 3) := mul_le_mul_of_nonneg_right sqrt_two_le (by positivity)
      _ = _ := by ring
  have h7 := mul_le_mul_of_nonneg_right h6 hb0
  have h8 : √2 * b * (2 / 3 + 1 / k + (η / 9 + (2 * θ p + 2 * √(2 * θ p)))) + (k + 1) +
      1 / √(η / 9) ≤ (2 * √2 / 3 + η) * b := by
    have h9 : √2 * b * (2 / 3 + 1 / k + (η / 9 + (2 * θ p + 2 * √(2 * θ p)))) =
        2 * √2 / 3 * b + √2 * (1 / (k : ℝ) + (η / 9 + (2 * θ p + 2 * √(2 * θ p)))) * b := by ring
    rw [h9]
    linarith
  have h10 := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg p)
  calc _ ≤ u + √p * ((2 * √2 / 3 + η) * b) := by linarith
    _ = _ := by ring

/-- The upper bound for the whole region. -/
theorem region_upper (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ ν ∈ region 1 u, score p ν ≤ u + (2 * √2 / 3 + η) * gain p := by
  filter_upwards [outputs_upper hu hη, small_range] with p h hp ν hν
  have := hν.1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine score_near hp.1 hp.2.le hε h ?_
  refine lt_of_le_of_lt (distW2_le hν) ?_
  rw [W2_self]
  exact ENNReal.ofReal_pos.2 hε

/-- The displacement that marks groups attains the coefficient. -/
theorem outputs_lower (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∃ ν ∈ outputs 1 u, u + (2 * √2 / 3 - η) * gain p ≤ score p ν := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / η + 3)
  have hk3 : 0 < 3 / η := by positivity
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 0 < k := Nat.cast_pos.1 hk0
  have hkη : 1 / (k : ℝ) ≤ η / 3 := by
    rw [div_le_iff₀ hk0]
    have := (div_lt_iff₀ hη).1 (show 3 / η < k by linarith)
    linarith
  have hkt : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set κ := min (η / 3) 1 with hκ
  have κ0 : 0 < κ := lt_min (by positivity) zero_lt_one
  have κ1 : κ ≤ 1 := min_le_right _ _
  have κ2 : κ ≤ η / 3 := min_le_left _ _
  have t4 : Tendsto (fun p : ℝ => √(2 * Real.log (1 / p))) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_inv.const_mul_atTop zero_lt_two)
  filter_upwards [small_range, t4.eventually_ge_atTop (2 / κ)] with p hp h1
  set b := √(2 * Real.log (1 / p)) with hb
  have hL : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp.1).2 hp.2)
  have hb2 : b ^ 2 = 2 * Real.log (1 / p) := Real.sq_sqrt (by linarith)
  have h2 : 2 ≤ κ * b := by rw [div_le_iff₀ κ0] at h1; linarith
  have hb0 : 2 ≤ b := h2.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) κ1)
  have ha : 0 ≤ (1 - κ) * b := mul_nonneg (by linarith) (by linarith)
  have h3 : p ≤ gaussianPDFReal 0 1 ((1 - κ) * b + 1) := by
    have e1 : p = Real.exp (-(b ^ 2) / 2) := by
      rw [hb2, one_div, Real.log_inv, show -(2 * -Real.log p) / 2 = Real.log p by ring,
        Real.exp_log hp.1]
    have h4 : 2 + ((1 - κ) * b + 1) ^ 2 ≤ b ^ 2 := by
      have h5 : ((1 - κ) * b + 1) ^ 2 ≤ ((1 - κ / 2) * b) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h6 : ((1 - κ / 2) * b) ^ 2 ≤ (1 - κ / 2) * b ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
        nlinarith
      have h7 : 2 ≤ κ / 2 * b ^ 2 := by nlinarith
      linarith
    have h8 : Real.exp (-1) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_iff.2 ⟨(Real.exp_pos 1).le, ?_⟩)
      nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
    rw [e1, gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    calc Real.exp (-(b ^ 2) / 2) ≤
          Real.exp (-1) * Real.exp (-((1 - κ) * b + 1) ^ 2 / 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
  obtain ⟨z, hz, e⟩ := Peak.quantile ha hp.1 h3
  refine ⟨_, ⟨k, Floor.even k, Floor.shift k p z, Floor.even_schedule hk1,
    Floor.shift_delayed hk1 hp.1 hp.2.le e, rfl⟩, ?_⟩
  refine le_trans ?_ (Floor.shift_score hk1 hp.1 hp.2.le (ha.trans hz) e)
  rw [gain_split hp.1]
  set c := √(Real.log (1 / p)) with hc
  have hbc : b = √2 * c := Real.sqrt_mul zero_le_two _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have h5 : (2 * √2 / 3 - η) * c ≤ z * (2 / 3 - 1 / k) := by
    have h7 : (1 - κ) * b * (2 / 3 - 1 / k) ≤ z * (2 / 3 - 1 / k) :=
      mul_le_mul_of_nonneg_right hz (by linarith)
    refine le_trans ?_ h7
    have h8 : 2 / 3 - 5 * η / 9 ≤ (1 - κ) * (2 / 3 - 1 / (k : ℝ)) := by
      have h9 : 0 ≤ κ * (1 / (k : ℝ)) := by positivity
      nlinarith
    have h10 : 2 * √2 / 3 - η ≤ √2 * ((1 - κ) * (2 / 3 - 1 / (k : ℝ))) := by
      have h11 := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg 2)
      have h12 := mul_le_mul_of_nonneg_right sqrt_two_le hη.le
      nlinarith
    have h13 := mul_le_mul_of_nonneg_right h10 hc0
    rw [hbc]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg p)
  linarith

/-- **Theorem 3, restricted region.** The largest score is `u + (2√2/3 + o(1)) √(p log (1/p))`. -/
theorem restricted_score (hu : 0 < u) :
    Tendsto (fun p => (sSup (score p '' region 1 u) - u) / gain p) (𝓝[>] 0) (𝓝 (2 * √2 / 3)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hη : 0 < (2 * √2 / 3 - a) / 2 := by linarith
    filter_upwards [outputs_lower u hη, region_upper hu zero_lt_one, small_range] with p h1 h2 hp
    have hg : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
      (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
    obtain ⟨ν, hν, h3⟩ := h1
    have h4 : score p ν ≤ sSup (score p '' region 1 u) :=
      le_csSup ⟨_, by rintro _ ⟨ν, hν, rfl⟩; exact h2 ν hν⟩
        ⟨ν, subset_closureW2 outputs_prob hν, rfl⟩
    rw [lt_div_iff₀ hg]
    have h5 : a * gain p < (2 * √2 / 3 - (2 * √2 / 3 - a) / 2) * gain p :=
      mul_lt_mul_of_pos_right (by linarith) hg
    linarith
  · have hη : 0 < (a - 2 * √2 / 3) / 2 := by linarith
    filter_upwards [outputs_lower u zero_lt_one, region_upper hu hη, small_range] with p h1 h2 hp
    have hg : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
      (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
    obtain ⟨ν, hν, -⟩ := h1
    have h4 : sSup (score p '' region 1 u) ≤ u + (2 * √2 / 3 + (a - 2 * √2 / 3) / 2) * gain p :=
      csSup_le ⟨_, ν, subset_closureW2 outputs_prob hν, rfl⟩
        (by rintro _ ⟨ν, hν, rfl⟩; exact h2 ν hν)
    rw [div_lt_iff₀ hg]
    have h5 : (2 * √2 / 3 + (a - 2 * √2 / 3) / 2) * gain p < a * gain p :=
      mul_lt_mul_of_pos_right (by linarith) hg
    linarith

end limits

section samples
variable {u : ℝ} {n d : ℕ → ℕ}

lemma rowLaw_integrable {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin 1) ℝ) :
    Integrable (fun x : Fin 1 → ℝ => x 0) (rowLaw Y) := by
  have := unif_prob hn
  exact (integrable_map_measure (g := fun x : Fin 1 → ℝ => x 0)
    (measurable_pi_apply 0).aestronglyMeasurable
    (measurable_of_countable fun i => Y i).aemeasurable).2 Integrable.of_finite

/-- **Theorem 3, samples, upper bound.** For small fixed `p`, the fitted score of every sequence of
procedures that ask for `o(d)` columns in total is at most `u + (2√2/3 + η) √(p log (1/p))` with
probability tending to one. -/
theorem products_score_upper (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ {m w : ℕ → ℕ},
      Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0) →
      ∀ {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)] (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) 1),
      Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
        {x | u + (2 * √2 / 3 + η) * gain p < score p ((P k).fitted (m k) x)}) atTop (𝓝 0) := by
  filter_upwards [outputs_upper hu (half_pos hη), small_range] with p h hp n d hg m w hw Ω _ μ _ P
  have hγ : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  have h1 := products_confined hg hw μ P (ε := η / 2 * gain p) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => measure_mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra h2
  have : IsProbabilityMeasure ((P k).fitted (m k) x) := rowLaw_prob (hg.pos k) _
  have h3 := score_near hp.1 hp.2.le (by positivity) h (not_le.1 h2)
  linarith

/-- **Theorem 3, samples, lower bound.** For small fixed `p`, deterministic procedures with a
constant number of rounds and one column per request reach the score
`u + (2√2/3 - η) √(p log (1/p))` with probability tending to one. -/
theorem products_score_lower (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {n d : ℕ → ℕ}, Growing n d u → (∀ k, 1 ≤ d k) →
      ∃ (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) 1 1),
        Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
          {X | score p ((P k).fitted m ((), X)) < u + (2 * √2 / 3 - η) * gain p}) atTop (𝓝 0) := by
  filter_upwards [outputs_lower u (half_pos hη), small_range] with p h hp n d hg hd
  have hγ : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  obtain ⟨ν, hν, h1⟩ := h
  have := outputs_prob ν hν
  obtain ⟨m, P, h2⟩ := products_attained hg hd (subset_closureW2 outputs_prob hν)
    (ε := η / 2 * gain p) (by positivity)
  refine ⟨m, P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => zero_le) fun k => measure_mono fun X hX => ?_⟩
  simp only [Set.mem_ofPred_eq] at hX ⊢
  by_contra h3
  have : IsProbabilityMeasure ((P k).fitted m ((), X)) := rowLaw_prob (hg.pos k) _
  have i1 : Integrable (fun x : Fin 1 → ℝ => x 0) ((P k).fitted m ((), X)) :=
    rowLaw_integrable (hg.pos k) _
  have h4 := score_lipschitz (e := η / 2 * gain p) hp.1 hp.2.le i1 (by positivity)
    (((W2_symm _ _).le.trans (not_le.1 h3).le) : W2 ν ((P k).fitted m ((), X)) ≤ _)
  linarith

end samples

end Access

#print axioms Access.restricted_score
#print axioms Access.products_score_upper
#print axioms Access.products_score_lower
