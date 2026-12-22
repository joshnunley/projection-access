import Confine
import Mathlib.Probability.StrongLaw

/-! Averages of independent samples converge, and so does their empirical law in quadratic
Wasserstein distance. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Access

/-- Weak convergence with convergent second moments gives convergence in `W2`. -/
theorem W2_tendsto {r : ℕ} {α : Type*} {l : Filter α} [NeBot l]
    {μ : α → ProbabilityMeasure (Fin r → ℝ)}
    {ν : ProbabilityMeasure (Fin r → ℝ)} (h : Tendsto μ l (𝓝 ν))
    (hμ : ∀ k, Integrable (fun x => x ⬝ᵥ x) (μ k : Measure (Fin r → ℝ)))
    (hν : Integrable (fun x => x ⬝ᵥ x) (ν : Measure (Fin r → ℝ)))
    (h2 : Tendsto (fun k => ∫ x, x ⬝ᵥ x ∂(μ k : Measure (Fin r → ℝ))) l
      (𝓝 (∫ x, x ⬝ᵥ x ∂(ν : Measure (Fin r → ℝ))))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in l, W2 (μ k : Measure (Fin r → ℝ)) ν ≤ ENNReal.ofReal δ := by
  have hsq : Continuous fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
  set T := δ ^ 2 with hT
  have hT0 : 0 < T := by positivity
  let F : ℕ → (Fin r → ℝ) →ᵇ ℝ := fun R => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (x ⬝ᵥ x) R) (hsq.min continuous_const) R fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (dot_nonneg' x) (Nat.cast_nonneg R))]
      exact min_le_right _ _
  have hF : ∀ R x, F R x = min (x ⬝ᵥ x) (R : ℝ) := fun _ _ => rfl
  -- a level with small tail
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∫ x, (x ⬝ᵥ x - F R x) ∂(ν : Measure (Fin r → ℝ)) < T / 32 := by
    have h3 : Tendsto (fun R : ℕ => ∫ x, (x ⬝ᵥ x - F R x) ∂(ν : Measure (Fin r → ℝ))) atTop
        (𝓝 (∫ _, (0 : ℝ) ∂(ν : Measure (Fin r → ℝ)))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => x ⬝ᵥ x)
        (fun R => (hsq.sub (F R).continuous).aestronglyMeasurable) hν
        (fun R => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [hF, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        linarith [le_min (dot_nonneg' x) (Nat.cast_nonneg (α := ℝ) R)]
      · obtain ⟨R0, hR0⟩ := exists_nat_ge (x ⬝ᵥ x)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop R0] with R hR
        have : (R0 : ℝ) ≤ R := by exact_mod_cast hR
        rw [hF, min_eq_left (hR0.trans this), sub_self]
    rw [integral_zero] at h3
    exact (h3.eventually_lt_const (by positivity)).exists
  have htail : ∀ᶠ k in l, ∫ x, (x ⬝ᵥ x - F R x) ∂(μ k : Measure (Fin r → ℝ)) < T / 16 := by
    have h3 := h2.sub (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h (F R))
    have h4 : ∀ k, ∫ x, (x ⬝ᵥ x - F R x) ∂(μ k : Measure (Fin r → ℝ)) =
        ∫ x, x ⬝ᵥ x ∂(μ k : Measure (Fin r → ℝ)) - ∫ x, F R x ∂(μ k : Measure (Fin r → ℝ)) :=
      fun k => integral_sub (hμ k) ((F R).integrable _)
    rw [← integral_sub hν ((F R).integrable _)] at h3
    simp only [← h4] at h3
    exact h3.eventually_lt_const (hR.trans (by linarith))
  -- the size of a typical error
  obtain ⟨ε, hε, l1, l2, l3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ r * ε ≤ T / 4 ∧ 4 * R * ε ≤ T / 4 := by
    refine ⟨min 1 (min (T / (4 * (r + 1))) (T / (16 * (R + 1)))), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · calc (r : ℝ) * min 1 (min (T / (4 * (r + 1))) (T / (16 * (R + 1)))) ≤
            (r + 1) * (T / (4 * (r + 1))) := by
            gcongr
            · linarith
            · exact (min_le_right _ _).trans (min_le_left _ _)
        _ = T / 4 := by field_simp
    · calc 4 * (R : ℝ) * min 1 (min (T / (4 * (r + 1))) (T / (16 * (R + 1)))) ≤
            4 * (R + 1) * (T / (16 * (R + 1))) := by
            gcongr
            · linarith
            · exact (min_le_right _ _).trans (min_le_right _ _)
        _ = T / 4 := by field_simp; ring
  filter_upwards [weak_coupling h hε, htail] with k ⟨γ, g1, g2, g3⟩ hk
  have hγP : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have h5 : (μ k : Measure (Fin r → ℝ)) Set.univ = 1 := measure_univ
    rwa [← g1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  have p1 : MeasurePreserving Prod.fst γ (μ k : Measure (Fin r → ℝ)) := ⟨measurable_fst, g1⟩
  have p2 : MeasurePreserving Prod.snd γ (ν : Measure (Fin r → ℝ)) := ⟨measurable_snd, g2⟩
  set B := {p : (Fin r → ℝ) × (Fin r → ℝ) | ε ≤ dist p.1 p.2} with hB
  have hBm : MeasurableSet B := (isClosed_le continuous_const continuous_dist).measurableSet
  have hBr : γ.real B ≤ ε := by
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal hε.le g3
  let t : (Fin r → ℝ) → ℝ := fun x => x ⬝ᵥ x - F R x
  have ht0 : ∀ x, 0 ≤ t x := fun x => sub_nonneg.2 (min_le_left _ _)
  have ht1 : ∀ x, x ⬝ᵥ x ≤ R + t x := fun x => by
    have : F R x ≤ R := min_le_right _ _
    simp only [t]; linarith
  let bound : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p =>
    r * ε + B.indicator (fun _ => 4 * (R : ℝ)) p + (2 * t p.1 + 2 * t p.2)
  have hb : ∀ p, (p.1 - p.2) ⬝ᵥ (p.1 - p.2) ≤ bound p := by
    intro p
    have b1 := ht0 p.1
    have b2 := ht0 p.2
    by_cases hp : p ∈ B
    · have h6 : bound p = r * ε + 4 * R + (2 * t p.1 + 2 * t p.2) := by
        simp only [bound, Set.indicator_of_mem hp]
      have h7 : (p.1 - p.2) ⬝ᵥ (p.1 - p.2) ≤ 2 * (p.1 ⬝ᵥ p.1) + 2 * (p.2 ⬝ᵥ p.2) := by
        have h8 := dot_nonneg' (p.1 + p.2)
        simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h8 ⊢
        linarith
      have h9 : 0 ≤ (r : ℝ) * ε := by positivity
      rw [h6]
      linarith [ht1 p.1, ht1 p.2]
    · have h6 : bound p = r * ε + 0 + (2 * t p.1 + 2 * t p.2) := by
        simp only [bound, Set.indicator_of_notMem hp]
      have h7 : dist p.1 p.2 < ε := not_le.1 hp
      have h8 : (p.1 - p.2) ⬝ᵥ (p.1 - p.2) ≤ ∑ _i : Fin r, ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h9 : |(p.1 - p.2) i| < ε := by
          have := (dist_le_pi_dist p.1 p.2 i).trans_lt h7
          rwa [Real.dist_eq] at this
        have h10 := abs_nonneg ((p.1 - p.2) i)
        rw [← abs_mul_abs_self]
        nlinarith
      rw [h6]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
      linarith
  have tm : Continuous t := hsq.sub (F R).continuous
  have i1 : Integrable t (μ k : Measure (Fin r → ℝ)) := (hμ k).sub ((F R).integrable _)
  have i2 : Integrable t (ν : Measure (Fin r → ℝ)) := hν.sub ((F R).integrable _)
  have j1 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => 2 * t p.1) γ :=
    (p1.integrable_comp_of_integrable i1).const_mul 2
  have j2 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => 2 * t p.2) γ :=
    (p2.integrable_comp_of_integrable i2).const_mul 2
  have j3 : Integrable (B.indicator fun _ : (Fin r → ℝ) × (Fin r → ℝ) => 4 * (R : ℝ)) γ :=
    (integrable_const _).indicator hBm
  have j4 : Integrable (fun _ : (Fin r → ℝ) × (Fin r → ℝ) => (r : ℝ) * ε) γ := integrable_const _
  have jb : Integrable bound γ := (j4.add j3).add (j1.add j2)
  have e1 : ∫ p, t p.1 ∂γ = ∫ x, t x ∂(μ k : Measure (Fin r → ℝ)) := by
    rw [← g1, integral_map measurable_fst.aemeasurable tm.aestronglyMeasurable]
  have e2 : ∫ p, t p.2 ∂γ = ∫ x, t x ∂(ν : Measure (Fin r → ℝ)) := by
    rw [← g2, integral_map measurable_snd.aemeasurable tm.aestronglyMeasurable]
  have eb : ∫ p, bound p ∂γ = r * ε + 4 * R * γ.real B +
      (2 * ∫ x, t x ∂(μ k : Measure (Fin r → ℝ)) + 2 * ∫ x, t x ∂(ν : Measure (Fin r → ℝ))) := by
    have k1 := integral_add (j4.add j3) (j1.add j2)
    have k2 := integral_add j4 j3
    have k3 := integral_add j1 j2
    simp only [Pi.add_apply] at k1 k2 k3
    simp only [bound]
    rw [k1, k2, k3, integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), e1, e2,
      integral_indicator_const _ hBm]
    simp [mul_comm]
  refine W2_le γ g1 g2 hδ.le ?_
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hb p)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal jb
    (Eventually.of_forall fun p => (dot_nonneg' _).trans (hb p)), eb]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : 4 * (R : ℝ) * γ.real B ≤ 4 * R * ε := by gcongr
  change ∫ x, t x ∂(μ k : Measure (Fin r → ℝ)) < T / 16 at hk
  change ∫ x, t x ∂(ν : Measure (Fin r → ℝ)) < T / 32 at hR
  linarith

section samples
variable {E : Type*} [MeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ]

/-- Averages along an infinite sequence of samples converge. -/
lemma average_ae {f : E → ℝ} (hf : Measurable f) (hi : Integrable f ρ) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ρ),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)) atTop (𝓝 (∫ y, f y ∂ρ)) := by
  have hev : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ => ρ).map (fun x => x i) = ρ := fun i =>
    Measure.infinitePi_map_eval (fun _ : ℕ => ρ) i
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → E) => f (x i))
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => f) (fun _ => hf)
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => ρ)
    (fun (i : ℕ) (x : ℕ → E) => f (x i)) ?_ (fun i j hij => hind.indepFun hij) fun i => ?_
  · filter_upwards [h] with x hx
    have e : ∫ x : ℕ → E, f (x 0) ∂(Measure.infinitePi fun _ : ℕ => ρ) = ∫ y, f y ∂ρ := by
      conv_rhs => rw [← hev 0]
      rw [integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable]
    rw [e] at hx
    refine hx.congr fun n => ?_
    rw [Fin.sum_univ_eq_sum_range (fun i => f (x i)) n, div_eq_inv_mul]
  · have h1 : MeasurePreserving (fun x : ℕ → E => x 0) (Measure.infinitePi fun _ : ℕ => ρ) ρ :=
      ⟨measurable_pi_apply 0, hev 0⟩
    exact h1.integrable_comp_of_integrable hi
  · refine ⟨(hf.comp (measurable_pi_apply i)).aemeasurable,
      (hf.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have h2 : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ => ρ).map (fun x : ℕ → E => f (x i)) =
        ρ.map f := by
      intro i
      conv_rhs => rw [← hev i]
      rw [Measure.map_map hf (measurable_pi_apply i)]
      rfl
    rw [h2, h2]

/-- The first `n` samples of an infinite sequence. -/
lemma map_first (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun x (i : Fin n) => x i) =
      Measure.pi fun _ : Fin n => ρ := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → E) => x i) (Measure.infinitePi fun _ : ℕ => ρ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ x => x) (fun _ => measurable_id)
  have h := hind.precomp (g := fun i : Fin n => (i : ℕ)) Fin.val_injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext i
  exact Measure.infinitePi_map_eval (fun _ : ℕ => ρ) _

/-- An event that eventually fails along almost every infinite sequence has small probability
for finitely many samples. -/
lemma samples_prob {B : (n : ℕ) → Set (Fin n → E)} (hB : ∀ᶠ n in atTop, MeasurableSet (B n))
    (h : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ᶠ n : ℕ in atTop,
      (fun i : Fin n => x i) ∉ B n) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => ρ) (B n)) atTop (𝓝 0) := by
  have hm : ∀ n, Measurable fun (x : ℕ → E) (i : Fin n) => x i := fun n =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h1 : Tendsto (fun n => ∫⁻ x, (B n).indicator 1 (fun i : Fin n => x i)
      ∂(Measure.infinitePi fun _ : ℕ => ρ)) atTop
      (𝓝 (∫⁻ _, 0 ∂(Measure.infinitePi fun _ : ℕ => ρ))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (by simp) ?_
    · filter_upwards [hB] with n hn
      exact (measurable_one.indicator hn).comp (hm n)
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x =>
        Set.indicator_le_self' (fun _ _ => zero_le) _
    · filter_upwards [h] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      rw [Set.indicator_of_notMem hn]
  rw [lintegral_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hB] with n hn
  have h2 : ∫⁻ x, (B n).indicator (1 : (Fin n → E) → ℝ≥0∞) (fun i : Fin n => x i)
      ∂(Measure.infinitePi fun _ : ℕ => ρ) =
      ∫⁻ y, (B n).indicator 1 y ∂((Measure.infinitePi fun _ : ℕ => ρ).map
        fun x (i : Fin n) => x i) :=
    (lintegral_map (measurable_one.indicator hn) (hm n)).symm
  rw [h2, map_first, lintegral_indicator_one hn]

/-- Weak law for averages. -/
theorem average_prob {f : E → ℝ} (hf : Measurable f) (hi : Integrable f ρ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ρ)
      {x | δ ≤ |(n : ℝ)⁻¹ * ∑ i, f (x i) - ∫ y, f y ∂ρ|}) atTop (𝓝 0) := by
  refine samples_prob ρ (Eventually.of_forall fun n => ?_) ?_
  · exact measurableSet_le measurable_const (by fun_prop)
  · filter_upwards [average_ae ρ hf hi] with x hx
    filter_upwards [Metric.tendsto_nhds.1 hx δ hδ] with n hn
    rw [Real.dist_eq] at hn
    simpa using hn

/-- The empirical law of a square integrable statistic. -/
lemma empirical_ae {r : ℕ} {f : E → Fin r → ℝ} (hf : Measurable f) (h2 : MemLp f 2 ρ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ᶠ n : ℕ in atTop,
      W2 ((unif n).map fun i : Fin n => f (x i)) (ρ.map f) ≤ ENNReal.ofReal δ := by
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Fin r → ℝ)
  have hνP : IsProbabilityMeasure (ρ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  let ν : ProbabilityMeasure (Fin r → ℝ) := ⟨ρ.map f, hνP⟩
  have hsq : Continuous fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
  have hcos : ∀ θ (t : Fin r → ℝ), Continuous fun x : Fin r → ℝ => Real.cos (θ + x ⬝ᵥ t) := by
    intro θ t; unfold dotProduct; fun_prop
  have a1 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => ρ), ∀ t ∈ T, ∀ θ ∈ ({0, -(Real.pi / 2)} : Set ℝ),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.cos (θ + f (x i) ⬝ᵥ t)) atTop
        (𝓝 (∫ y, Real.cos (θ + f y ⬝ᵥ t) ∂ρ)) := by
    refine (ae_ball_iff hTc).2 fun t _ => (ae_ball_iff (Set.toFinite _).countable).2 fun θ _ => ?_
    have hm : Measurable fun y => Real.cos (θ + f y ⬝ᵥ t) := (hcos θ t).measurable.comp hf
    refine average_ae ρ hm ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_))
    simpa using Real.abs_cos_le_one _
  have a2 := average_ae ρ (hsq.measurable.comp hf) (integrable_len h2)
  filter_upwards [a1, a2] with x h1 h3
  -- laws of the first `n + 1` samples
  let μ : ℕ → ProbabilityMeasure (Fin r → ℝ) := fun n =>
    ⟨(unif (n + 1)).map fun i : Fin (n + 1) => f (x i), by
      have := unif_prob (Nat.succ_pos n)
      exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩
  have hint : ∀ (n : ℕ) {F : (Fin r → ℝ) → ℝ}, Measurable F →
      ∫ y, F y ∂(μ n : Measure (Fin r → ℝ)) = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), F (f (x i)) :=
    fun n F hF => integral_rows _ hF
  have hfin : ∀ (n : ℕ) {F : (Fin r → ℝ) → ℝ}, Measurable F →
      Integrable F (μ n : Measure (Fin r → ℝ)) := by
    intro n F hF
    have := unif_prob (Nat.succ_pos n)
    have h4 : Integrable (F ∘ fun i : Fin (n + 1) => f (x i)) (unif (n + 1)) := .of_finite
    exact (integrable_map_measure hF.aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).2 h4
  have hν2 : Integrable (fun y => y ⬝ᵥ y) (ν : Measure (Fin r → ℝ)) :=
    (integrable_map_measure hsq.aestronglyMeasurable hf.aemeasurable).2 (integrable_len h2)
  have hs : Tendsto (fun n => ∫ y, y ⬝ᵥ y ∂(μ n : Measure (Fin r → ℝ))) atTop
      (𝓝 (∫ y, y ⬝ᵥ y ∂(ν : Measure (Fin r → ℝ)))) := by
    have h5 : ∫ y, y ⬝ᵥ y ∂(ν : Measure (Fin r → ℝ)) = ∫ y, f y ⬝ᵥ f y ∂ρ :=
      integral_map hf.aemeasurable hsq.aestronglyMeasurable
    rw [h5]
    simp only [hint _ hsq.measurable]
    exact h3.comp (tendsto_add_atTop_nat 1)
  obtain ⟨R, hR⟩ := hs.bddAbove_range
  have hweak : Tendsto μ atTop (𝓝 ν) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
    have hle : ∀ y : Fin r → ℝ, ‖y‖ ^ 2 ≤ y ⬝ᵥ y := by
      intro y
      rw [← Real.sqrt_le_sqrt_iff (dot_nonneg' y), Real.sqrt_sq (norm_nonneg _)]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun l => y l * y l) (fun l _ => mul_self_nonneg _)
        (Finset.mem_univ l)
    obtain ⟨π, hπ⟩ := limit_exists g (κ := μ) (R := R) (fun n => hfin n (by fun_prop)) fun n =>
      (integral_mono (hfin n (by fun_prop)) (hfin n hsq.measurable) hle).trans (hR ⟨n, rfl⟩)
    have hπν : π = ν := by
      apply Subtype.ext
      have ip : IsFiniteMeasure (π : Measure (Fin r → ℝ)) := inferInstance
      have iv : IsFiniteMeasure (ν : Measure (Fin r → ℝ)) := inferInstance
      refine Exposure.ext_vec (μ := (π : Measure (Fin r → ℝ)))
        (ν := (ν : Measure (Fin r → ℝ))) fun t => ?_
      -- agreement on a dense set of frequencies
      have hd : ∀ θ ∈ ({0, -(Real.pi / 2)} : Set ℝ), ∀ t : Fin r → ℝ,
          ∫ y, Real.cos (θ + y ⬝ᵥ t) ∂(π : Measure (Fin r → ℝ)) =
            ∫ y, Real.cos (θ + y ⬝ᵥ t) ∂(ν : Measure (Fin r → ℝ)) := by
        intro θ hθ
        have hc : ∀ P : ProbabilityMeasure (Fin r → ℝ), Continuous fun t : Fin r → ℝ =>
            ∫ y, Real.cos (θ + y ⬝ᵥ t) ∂(P : Measure (Fin r → ℝ)) := by
          intro P
          refine continuous_of_dominated (bound := fun _ => 1)
            (fun t => (hcos θ t).aestronglyMeasurable)
            (fun t => Eventually.of_forall fun y => by simpa using Real.abs_cos_le_one _)
            (integrable_const _) (Eventually.of_forall fun y => ?_)
          unfold dotProduct; fun_prop
        refine fun t => congrFun ((hc π).ext_on hTd (hc ν) fun t ht => ?_) t
        let F : (Fin r → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
          (fun y => Real.cos (θ + y ⬝ᵥ t)) (hcos θ t) 1 fun y => by
            simpa using Real.abs_cos_le_one _
        have k1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hπ F
        have k2 : Tendsto (fun n => ∫ y, Real.cos (θ + y ⬝ᵥ t) ∂(μ n : Measure (Fin r → ℝ))) g
            (𝓝 (∫ y, Real.cos (θ + f y ⬝ᵥ t) ∂ρ)) := by
          simp only [hint _ (hcos θ t).measurable]
          exact ((h1 t ht θ hθ).comp (tendsto_add_atTop_nat 1)).mono_left hg
        have k3 : ∫ y, Real.cos (θ + y ⬝ᵥ t) ∂(ν : Measure (Fin r → ℝ)) =
            ∫ y, Real.cos (θ + f y ⬝ᵥ t) ∂ρ :=
          integral_map hf.aemeasurable (hcos θ t).aestronglyMeasurable
        rw [k3]
        exact tendsto_nhds_unique k1 k2
      have m : Measurable fun y : Fin r → ℝ => y ⬝ᵥ t := by unfold dotProduct; fun_prop
      change ∫ y, Complex.exp (((y ⬝ᵥ t : ℝ) : ℂ) * Complex.I) ∂(π : Measure (Fin r → ℝ)) =
        ∫ y, Complex.exp (((y ⬝ᵥ t : ℝ) : ℂ) * Complex.I) ∂(ν : Measure (Fin r → ℝ))
      rw [char_split m, char_split m, hd 0 (by simp) t, hd _ (by simp) t]
    rwa [← hπν]
  have h6 := W2_tendsto hweak (fun n => hfin n hsq.measurable) hν2 hs hδ
  obtain ⟨M, hM⟩ := eventually_atTop.1 h6
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact hM n' (by omega)

/-- Weak law for empirical laws in quadratic Wasserstein distance. -/
theorem empirical_prob {r : ℕ} {f : E → Fin r → ℝ} (hf : Measurable f) (h2 : MemLp f 2 ρ) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ρ)
      {x | ENNReal.ofReal δ ≤ W2 ((unif n).map fun i => f (x i)) (ρ.map f)}) atTop (𝓝 0) := by
  refine samples_prob ρ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := measurableSet_far hn {ρ.map f} (ENNReal.ofReal δ)
    have h3 : Measurable fun (x : Fin n → E) (i : Fin n) => f (x i) :=
      measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)
    have h4 := h3 h1
    simpa [distW2, rowLaw] using h4
  · filter_upwards [empirical_ae ρ hf h2 (half_pos hδ)] with x hx
    filter_upwards [hx] with n hn
    refine not_le.2 ?_
    exact hn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith))

end samples

end Access

#print axioms Access.empirical_prob
#print axioms Access.W2_tendsto
#print axioms Access.average_prob
