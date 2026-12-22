import Slack

/-! Uniform estimates for couplings which are close except on a small set: small sets carry
little of a fixed second moment, and cross terms against a fixed law are negligible. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

/-- A fixed integrable function has little mass on small sets, uniformly over all couplings. -/
lemma small_mass {E : Type*} [MeasurableSpace E] {ρ : Measure E} [IsFiniteMeasure ρ] {F : E → ℝ}
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hF : Integrable F ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (γ : Measure Ω) [IsFiniteMeasure γ]
      (Y : Ω → E), Measurable Y → γ.map Y = ρ → ∀ B : Set Ω, MeasurableSet B →
        ∫ z in B, F (Y z) ∂γ ≤ K * γ.real B + δ := by
  have h1 : Tendsto (fun k : ℕ => ∫ x, max 0 (F x - k) ∂ρ) atTop (𝓝 (∫ _, (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence F (fun k => by fun_prop) hF
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (hF0 x) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · obtain ⟨k0, hk0⟩ := exists_nat_ge (F x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k0] with k hk
      have : (k0 : ℝ) ≤ k := by exact_mod_cast hk
      exact (max_eq_left (by linarith)).symm
  rw [integral_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hδ).exists
  refine ⟨k, Nat.cast_nonneg k, fun Ω _ γ _ Y hY hγ B hB => ?_⟩
  have hFY : Integrable (fun z => F (Y z)) γ := by
    rw [← hγ] at hF; exact hF.comp_measurable hY
  have hc : Integrable (fun _ : Ω => (k : ℝ)) γ := integrable_const _
  have hT : Integrable (fun z => max 0 (F (Y z) - k)) γ := by
    have hm : Measurable fun x : E => max 0 (F x - k) := by fun_prop
    refine hFY.mono' (hm.comp hY).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (hF0 _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : ∫ z in B, F (Y z) ∂γ ≤ ∫ z in B, ((k : ℝ) + max 0 (F (Y z) - k)) ∂γ :=
    integral_mono hFY.integrableOn (hc.add hT).integrableOn fun z => by
      simp only
      linarith [le_max_right 0 (F (Y z) - k)]
  have h3 : ∫ z in B, ((k : ℝ) + max 0 (F (Y z) - k)) ∂γ =
      k * γ.real B + ∫ z in B, max 0 (F (Y z) - k) ∂γ := by
    rw [integral_add hc.integrableOn hT.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
  have h4 : ∫ z in B, max 0 (F (Y z) - k) ∂γ ≤ ∫ z, max 0 (F (Y z) - k) ∂γ :=
    setIntegral_le_integral hT (Eventually.of_forall fun z => le_max_left _ _)
  have h5 : ∫ z, max 0 (F (Y z) - k) ∂γ = ∫ x, max 0 (F x - k) ∂ρ := by
    rw [← hγ, integral_map hY.aemeasurable (by fun_prop)]
  linarith

variable {r : ℕ}

lemma dot_sq_le (a x : Fin r → ℝ) : (a ⬝ᵥ x) ^ 2 ≤ (a ⬝ᵥ a) * (x ⬝ᵥ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x
  simpa [dotProduct, sq] using h

/-- Cross terms between a difference which is small off a small set and a fixed vector. -/
lemma cross {E : Type} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace (E × E)]
    {ρ : Measure E} [IsFiniteMeasure ρ] {f : E → Fin r → ℝ} (hfm : Measurable f)
    (hf : MemLp f 2 ρ) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ (γ : Measure (E × E)) [IsProbabilityMeasure γ],
      γ.map Prod.snd = ρ → γ {z | ε ≤ dist z.1 z.2} ≤ ENNReal.ofReal ε →
      ∀ Δ : E × E → Fin r → ℝ, MemLp Δ 2 γ →
        (∀ z, Δ z ⬝ᵥ Δ z ≤ C * dist z.1 z.2 ^ 2) → ∫ z, Δ z ⬝ᵥ Δ z ∂γ ≤ M →
        ∀ a : Fin r → ℝ, |∫ z, (a ⬝ᵥ Δ z) * (a ⬝ᵥ f z.2) ∂γ| ≤ δ * (a ⬝ᵥ a) := by
  set F := ∫ x, f x ⬝ᵥ f x ∂ρ with hF
  have hF0 : 0 ≤ F := integral_nonneg fun x => Exposure.dot_self_nonneg _
  set t := δ / (2 * (M + 1)) with ht
  set s := δ / (2 * (F + 1)) with hs
  have ht0 : 0 < t := by positivity
  have hs0 : 0 < s := by positivity
  obtain ⟨K, hK0, hK⟩ := small_mass (ρ := ρ) (F := fun x => f x ⬝ᵥ f x)
    (by unfold dotProduct; fun_prop) (fun x => Exposure.dot_self_nonneg _) (integrable_len hf)
    (δ := t * δ / 4) (by positivity)
  refine ⟨min 1 (min (t * δ / (4 * (K + 1))) (s * δ / (4 * (C + 1)))), by positivity,
    fun ε hε hε0 γ _ hγ hB Δ hΔ hΔC hΔM a => ?_⟩
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hε2 : ε ≤ t * δ / (4 * (K + 1)) :=
    hε0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ s * δ / (4 * (C + 1)) :=
    hε0.trans ((min_le_right _ _).trans (min_le_right _ _))
  set B := {z : E × E | ε ≤ dist z.1 z.2} with hBd
  have hBm : MeasurableSet B := (isClosed_le continuous_const continuous_dist).measurableSet
  have hsnd : MeasurePreserving Prod.snd γ ρ := ⟨measurable_snd, hγ⟩
  have hf' : MemLp (fun z : E × E => f z.2) 2 γ := hf.comp_measurePreserving hsnd
  have hB' : γ.real B ≤ ε := by
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal hε.le hB
  have i1 := integrable_len hΔ
  have i2 := integrable_len hf'
  have i3 : Integrable (B.indicator fun z : E × E => f z.2 ⬝ᵥ f z.2) γ := i2.indicator hBm
  have haa := Exposure.dot_self_nonneg a
  have hpt : ∀ z : E × E, |(a ⬝ᵥ Δ z) * (a ⬝ᵥ f z.2)| ≤ (a ⬝ᵥ a) / 2 *
      (t * (Δ z ⬝ᵥ Δ z) + t⁻¹ * B.indicator (fun z : E × E => f z.2 ⬝ᵥ f z.2) z +
        (s⁻¹ * (C * ε) + s * (f z.2 ⬝ᵥ f z.2))) := by
    intro z
    have h1 := dot_sq_le a (Δ z)
    have h2 := dot_sq_le a (f z.2)
    have h3 := Exposure.dot_self_nonneg (Δ z)
    have h4 := Exposure.dot_self_nonneg (f z.2)
    have young : ∀ v > 0, |(a ⬝ᵥ Δ z) * (a ⬝ᵥ f z.2)| ≤ (a ⬝ᵥ a) / 2 *
        (v * (Δ z ⬝ᵥ Δ z) + v⁻¹ * (f z.2 ⬝ᵥ f z.2)) := by
      intro v hv
      have h5 : 2 * |(a ⬝ᵥ Δ z) * (a ⬝ᵥ f z.2)| ≤ v * (a ⬝ᵥ Δ z) ^ 2 + v⁻¹ * (a ⬝ᵥ f z.2) ^ 2 := by
        have h6 := sq_nonneg (√v * |a ⬝ᵥ Δ z| - (√v)⁻¹ * |a ⬝ᵥ f z.2|)
        have h7 : √v ^ 2 = v := Real.sq_sqrt hv.le
        have h8 : √v * (√v)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hv).ne'
        have h9 : (√v * |a ⬝ᵥ Δ z| - (√v)⁻¹ * |a ⬝ᵥ f z.2|) ^ 2 =
            √v ^ 2 * |a ⬝ᵥ Δ z| ^ 2 + (√v ^ 2)⁻¹ * |a ⬝ᵥ f z.2| ^ 2 -
              2 * (√v * (√v)⁻¹) * (|a ⬝ᵥ Δ z| * |a ⬝ᵥ f z.2|) := by ring
        rw [h9, h7, h8, sq_abs, sq_abs, ← abs_mul] at h6
        linarith
      have h10 := mul_le_mul_of_nonneg_left h1 hv.le
      have h11 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hv).le
      nlinarith
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      refine (young t ht0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 ≤ s⁻¹ * (C * ε) + s * (f z.2 ⬝ᵥ f z.2) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hz]
      refine (young s⁻¹ (inv_pos.2 hs0)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [inv_inv]
      have hd : dist z.1 z.2 < ε := lt_of_not_ge hz
      have h5 : dist z.1 z.2 ^ 2 ≤ ε := by
        have := dist_nonneg (x := z.1) (y := z.2)
        nlinarith
      have h6 : Δ z ⬝ᵥ Δ z ≤ C * ε := (hΔC z).trans (mul_le_mul_of_nonneg_left h5 hC)
      have h7 := mul_le_mul_of_nonneg_left h6 (inv_pos.2 hs0).le
      have h8 : 0 ≤ t * (Δ z ⬝ᵥ Δ z) := by positivity
      linarith
  have i4 : Integrable (fun z : E × E => (a ⬝ᵥ a) / 2 *
      (t * (Δ z ⬝ᵥ Δ z) + t⁻¹ * B.indicator (fun z : E × E => f z.2 ⬝ᵥ f z.2) z +
        (s⁻¹ * (C * ε) + s * (f z.2 ⬝ᵥ f z.2)))) γ :=
    (((i1.const_mul t).add (i3.const_mul t⁻¹)).add
      ((integrable_const _).add (i2.const_mul s))).const_mul _
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) i4 (Eventually.of_forall hpt)).trans ?_)
  rw [integral_const_mul]
  have e1 : ∫ z : E × E, (t * (Δ z ⬝ᵥ Δ z) + t⁻¹ * B.indicator (fun z : E × E => f z.2 ⬝ᵥ f z.2) z +
        (s⁻¹ * (C * ε) + s * (f z.2 ⬝ᵥ f z.2))) ∂γ =
      t * ∫ z, Δ z ⬝ᵥ Δ z ∂γ + t⁻¹ * ∫ z in B, f z.2 ⬝ᵥ f z.2 ∂γ + (s⁻¹ * (C * ε) + s * F) := by
    have g1 := integral_add ((i1.const_mul t).add (i3.const_mul t⁻¹))
      ((integrable_const (μ := γ) (s⁻¹ * (C * ε))).add (i2.const_mul s))
    have g2 := integral_add (i1.const_mul t) (i3.const_mul t⁻¹)
    have g3 := integral_add (integrable_const (μ := γ) (s⁻¹ * (C * ε))) (i2.const_mul s)
    simp only [Pi.add_apply] at g1 g2 g3
    rw [g1, g2, g3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator hBm]
    congr 2
    · simp
    · rw [hF, ← hγ, integral_map measurable_snd.aemeasurable (by
        rw [hγ]; exact (integrable_len hf).aestronglyMeasurable)]
      exact integral_const_mul s _
  rw [e1]
  have e2 := hK (E × E) γ Prod.snd measurable_snd hγ B hBm
  have e3 : t * ∫ z, Δ z ⬝ᵥ Δ z ∂γ ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left hΔM ht0.le).trans ?_
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e4 : t⁻¹ * ∫ z in B, f z.2 ⬝ᵥ f z.2 ∂γ ≤ δ / 2 := by
    have h1 : K * γ.real B ≤ t * δ / 4 := by
      refine (mul_le_mul_of_nonneg_left (hB'.trans hε2) hK0).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < t * δ := by positivity
      nlinarith
    have h2 : ∫ z in B, f z.2 ⬝ᵥ f z.2 ∂γ ≤ t * (δ / 2) := by linarith
    calc _ ≤ t⁻¹ * (t * (δ / 2)) := mul_le_mul_of_nonneg_left h2 (inv_pos.2 ht0).le
      _ = δ / 2 := by field_simp
  have e5 : s⁻¹ * (C * ε) ≤ δ / 4 := by
    have h1 : C * ε ≤ s * (δ / 4) := by
      refine (mul_le_mul_of_nonneg_left hε3 hC).trans ?_
      rw [mul_div_assoc', ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < s * δ := by positivity
      nlinarith
    calc _ ≤ s⁻¹ * (s * (δ / 4)) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hs0).le
      _ = δ / 4 := by field_simp
  have e6 : s * F ≤ δ / 2 := by
    rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e7 : t * ∫ z, Δ z ⬝ᵥ Δ z ∂γ + t⁻¹ * ∫ z in B, f z.2 ⬝ᵥ f z.2 ∂γ +
      (s⁻¹ * (C * ε) + s * F) ≤ 2 * δ := by linarith
  calc _ ≤ (a ⬝ᵥ a) / 2 * (2 * δ) := mul_le_mul_of_nonneg_left e7 (by positivity)
    _ = δ * (a ⬝ᵥ a) := by ring

/-- Exchange two independent copies on a symmetric set. -/
lemma exchange {E : Type*} [MeasurableSpace E] (γ : Measure E) [IsProbabilityMeasure γ]
    {B : Set E} (hB : MeasurableSet B) [DecidablePred (· ∈ B)] :
    (γ.prod γ).map (fun z : E × E => if z.1 ∈ B ∨ z.2 ∈ B then z else z.swap) = γ.prod γ := by
  let C : Set (E × E) := {z | z.1 ∈ B ∨ z.2 ∈ B}
  have hC : MeasurableSet C := (measurable_fst hB).union (measurable_snd hB)
  have hm : Measurable fun z : E × E => if z.1 ∈ B ∨ z.2 ∈ B then z else z.swap :=
    Measurable.ite hC measurable_id measurable_swap
  have hsw : (γ.prod γ).map Prod.swap = γ.prod γ := Measure.prod_swap
  ext A hA
  rw [Measure.map_apply hm hA]
  have h1 : (fun z : E × E => if z.1 ∈ B ∨ z.2 ∈ B then z else z.swap) ⁻¹' A =
      (A ∩ C) ∪ (Prod.swap ⁻¹' (A \ C)) := by
    ext z
    have hs : z.swap ∈ C ↔ z ∈ C := by simp only [C, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]; tauto
    by_cases hz : z ∈ C
    · have hz' : z.1 ∈ B ∨ z.2 ∈ B := hz
      simp [hz, hs, hz']
    · have hz' : ¬ (z.1 ∈ B ∨ z.2 ∈ B) := hz
      simp [hz, hs, hz']
  have hd : Disjoint (A ∩ C) (Prod.swap ⁻¹' (A \ C)) := by
    rw [Set.disjoint_left]
    intro z hz hz2
    have hs : z.swap ∈ C ↔ z ∈ C := by simp only [C, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]; tauto
    exact hz2.2 (hs.2 hz.2)
  rw [h1, measure_union hd (measurable_swap (hA.diff hC)),
    ← Measure.map_apply measurable_swap (hA.diff hC), hsw, measure_inter_add_sdiff A hC]

end Access

#print axioms Access.cross
#print axioms Access.exchange
