import Couple
import Escape
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Row laws whose increments pass every fixed trigonometric independence test, and whose second
moments satisfy the residual bounds, are eventually close to output laws of loose
displacements. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Access

variable {r J : ℕ}

/-- A linear combination of the increments before `j` and the marks up to `j`. -/
def probe (j : ℕ) (s t : Fin J → Fin r → ℝ) (x : Rows r J) : ℝ :=
  ∑ i, s i ⬝ᵥ cut j x.1 i + ∑ i, t i ⬝ᵥ cut (j + 1) x.2 i

lemma continuous_cut (j : ℕ) : Continuous (cut j : (Fin J → Fin r → ℝ) → Fin J → Fin r → ℝ) := by
  refine continuous_pi fun i => ?_
  by_cases h : i.1 < j
  · simpa [cut, h] using continuous_apply i
  · simpa [cut, h] using continuous_const

@[fun_prop] lemma continuous_probe (j : ℕ) (s t : Fin J → Fin r → ℝ) :
    Continuous (probe j s t : Rows r J → ℝ) := by
  have h1 : Continuous fun x : Rows r J => cut j x.1 := (continuous_cut j).comp continuous_fst
  have h2 : Continuous fun x : Rows r J => cut (j + 1) x.2 :=
    (continuous_cut (j + 1)).comp continuous_snd
  unfold probe dotProduct
  fun_prop

lemma linear_rows (M : (Fin J → Fin r → ℝ) →ₗ[ℝ] ℝ) (y : Fin J → Fin r → ℝ) :
    M y = ∑ i, (fun l => M (Pi.single i (Pi.single l 1))) ⬝ᵥ y i := by
  have h1 : y = ∑ i, ∑ l, y i l • (Pi.single i (Pi.single l 1) : Fin J → Fin r → ℝ) := by
    funext i l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  conv_lhs => rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Characteristic integrals from two families of cosines. -/
lemma char_split {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {f : Ω → ℝ}
    (hf : Measurable f) : ∫ x, Complex.exp ((f x : ℂ) * Complex.I) ∂ρ =
      ((∫ x, Real.cos (0 + f x) ∂ρ : ℝ) : ℂ) +
        ((∫ x, Real.cos (-(Real.pi / 2) + f x) ∂ρ : ℝ) : ℂ) * Complex.I := by
  have hb : ∀ θ : ℝ, Integrable (fun x => Real.cos (θ + f x)) ρ := fun θ =>
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one _)
  have h1 : ∀ x, Complex.exp ((f x : ℂ) * Complex.I) =
      ((Real.cos (0 + f x) : ℝ) : ℂ) + ((Real.cos (-(Real.pi / 2) + f x) : ℝ) : ℂ) * Complex.I := by
    intro x
    have h2 : Real.cos (-(Real.pi / 2) + f x) = Real.sin (f x) := by
      rw [neg_add_eq_sub, Real.cos_sub_pi_div_two]
    rw [h2, zero_add, Complex.exp_mul_I]
    push_cast
    rfl
  simp_rw [h1]
  rw [integral_add (hb 0).ofReal ((hb _).ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

/-- Independence of an increment from the past, from trigonometric tests. -/
lemma indep_of_tests {ρ : Measure (Rows r J)} [IsProbabilityMeasure ρ]
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (j : Fin J)
    (h : ∀ (s t : Fin J → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ), θ = 0 ∨ θ = -(Real.pi / 2) →
      ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂ρ =
        Real.exp (-(v ⬝ᵥ A *ᵥ v) / 2) * ∫ x, Real.cos (θ + probe j s t x) ∂ρ) :
    ρ.map (fun x => ((cut j x.1, cut (j + 1) x.2), x.1 j)) =
      (ρ.map fun x => (cut j x.1, cut (j + 1) x.2)).prod (gauss A) := by
  have hm : Measurable fun x : Rows r J => (cut j x.1, cut (j + 1) x.2) := by fun_prop
  have hp := Measure.isProbabilityMeasure_map (μ := ρ) hm.aemeasurable
  have hp2 := Measure.isProbabilityMeasure_map (μ := ρ)
    (f := fun x : Rows r J => ((cut j x.1, cut (j + 1) x.2), x.1 j)) (by fun_prop)
  apply Measure.ext_of_charFunDual
  ext L
  let s : Fin J → Fin r → ℝ := fun i l => L (((Pi.single i (Pi.single l 1), 0) : Rows r J), 0)
  let t : Fin J → Fin r → ℝ := fun i l => L (((0, Pi.single i (Pi.single l 1)) : Rows r J), 0)
  let v : Fin r → ℝ := fun l => L ((0 : Rows r J), Pi.single l 1)
  have hL : ∀ (y : Rows r J) (w : Fin r → ℝ),
      L (y, w) = (∑ i, s i ⬝ᵥ y.1 i + ∑ i, t i ⬝ᵥ y.2 i) + w ⬝ᵥ v := by
    intro y w
    have h1 : ((y, w) : Rows r J × (Fin r → ℝ)) =
        (((y.1, 0) : Rows r J), 0) + (((0, y.2) : Rows r J), 0) + ((0 : Rows r J), w) := by
      ext <;> simp
    have h2 := linear_rows (L.toLinearMap.comp ((LinearMap.inl ℝ (Rows r J) (Fin r → ℝ)).comp
      (LinearMap.inl ℝ (Fin J → Fin r → ℝ) (Fin J → Fin r → ℝ)))) y.1
    have h3 := linear_rows (L.toLinearMap.comp ((LinearMap.inl ℝ (Rows r J) (Fin r → ℝ)).comp
      (LinearMap.inr ℝ (Fin J → Fin r → ℝ) (Fin J → Fin r → ℝ)))) y.2
    have h4 := Exposure.dual_eq_dot (L.comp (ContinuousLinearMap.inr ℝ (Rows r J) (Fin r → ℝ))) w
    rw [h1, map_add, map_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h2 h3) h4
  rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  have e1 : ∀ x : Rows r J, L ((cut j x.1, cut (j + 1) x.2), x.1 j) =
      probe j s t x + x.1 j ⬝ᵥ v := fun x => hL _ _
  simp_rw [e1]
  have e2 : ∀ p : Rows r J × (Fin r → ℝ), Complex.exp ((L p : ℂ) * Complex.I) =
      Complex.exp (((∑ i, s i ⬝ᵥ p.1.1 i + ∑ i, t i ⬝ᵥ p.1.2 i : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((p.2 ⬝ᵥ v : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← hL p.1 p.2]
  simp_rw [e2]
  have hcont : Continuous fun y : Rows r J => Complex.exp
      (((∑ i, s i ⬝ᵥ y.1 i + ∑ i, t i ⬝ᵥ y.2 i : ℝ) : ℂ) * Complex.I) := by
    unfold dotProduct; fun_prop
  rw [integral_prod_mul (f := fun y : Rows r J => Complex.exp
      (((∑ i, s i ⬝ᵥ y.1 i + ∑ i, t i ⬝ᵥ y.2 i : ℝ) : ℂ) * Complex.I))
    (g := fun w : Fin r → ℝ => Complex.exp (((w ⬝ᵥ v : ℝ) : ℂ) * Complex.I)),
    char_gauss hA, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have e3 : ∀ x : Rows r J, (∑ i, s i ⬝ᵥ cut j x.1 i + ∑ i, t i ⬝ᵥ cut (j + 1) x.2 i) =
      probe j s t x := fun x => rfl
  simp_rw [e3]
  have m1 : Measurable (probe j s t : Rows r J → ℝ) := (continuous_probe _ _ _).measurable
  have m2 : Measurable fun x : Rows r J => probe j s t x + x.1 j ⬝ᵥ v := by
    unfold dotProduct; fun_prop
  rw [char_split m1, char_split m2, h s t v 0 (Or.inl rfl), h s t v _ (Or.inr rfl)]
  push_cast
  ring

/-- Second moments can only drop in a weak limit. -/
lemma weak_le {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {α : Type*} {l : Filter α} [NeBot l] {κ : α → ProbabilityMeasure E} {ρ : ProbabilityMeasure E}
    (h : Tendsto κ l (𝓝 ρ)) {F : E → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) {R : ℝ}
    (hi : ∀ k, Integrable F (κ k : Measure E)) (hR : ∀ᶠ k in l, ∫ x, F x ∂(κ k : Measure E) ≤ R) :
    Integrable F (ρ : Measure E) ∧ ∫ x, F x ∂(ρ : Measure E) ≤ R := by
  have hR0 : 0 ≤ R := by
    obtain ⟨k, hk⟩ := hR.exists
    exact (integral_nonneg hF0).trans hk
  have h1 : ∀ N : ℕ, ∫ x, min (F x) N ∂(ρ : Measure E) ≤ R := by
    intro N
    let f : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (F x) N)
      (hF.min continuous_const) N fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hF0 x) (Nat.cast_nonneg N))]
        exact min_le_right _ _
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f
    refine le_of_tendsto h2 (hR.mono fun k hk => (integral_mono (f.integrable _) (hi k)
      fun x => ?_).trans hk)
    exact min_le_left _ _
  have h3 : ∫⁻ x, ENNReal.ofReal (F x) ∂(ρ : Measure E) ≤ ENNReal.ofReal R := by
    have h4 : ∀ x, liminf (fun N : ℕ => ENNReal.ofReal (min (F x) N)) atTop =
        ENNReal.ofReal (F x) := by
      intro x
      refine Tendsto.liminf_eq ?_
      obtain ⟨N0, hN0⟩ := exists_nat_ge (F x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N0] with N hN
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      rw [min_eq_left (hN0.trans this)]
    simp_rw [← h4]
    refine (lintegral_liminf_le fun N => by fun_prop).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨N, hN⟩ := hb.exists
    refine hN.trans ?_
    have hb' : Integrable (fun x => min (F x) N) (ρ : Measure E) :=
      (integrable_const (N : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hF0 x) (Nat.cast_nonneg N))]
        exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hb'
      (Eventually.of_forall fun x => le_min (hF0 x) (Nat.cast_nonneg N))]
    exact ENNReal.ofReal_le_ofReal (h1 N)
  have hint : Integrable F (ρ : Measure E) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF0)]
    exact h3.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hF0)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hR0).1 h3

/-- Bounded second moments allow a limit along any ultrafilter. -/
lemma limit_exists {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {α : Type*} (l : Ultrafilter α)
    {κ : α → ProbabilityMeasure E} {R : ℝ} (hi : ∀ k, Integrable (fun x => ‖x‖ ^ 2) (κ k : Measure E))
    (hR : ∀ k, ∫ x, ‖x‖ ^ 2 ∂(κ k : Measure E) ≤ R) :
    ∃ ρ : ProbabilityMeasure E, Tendsto κ l (𝓝 ρ) := by
  have ht : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range κ} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    set b := √((|R| + 1) / ε.toReal) with hb
    have hb2 : b ^ 2 = (|R| + 1) / ε.toReal := Real.sq_sqrt (by positivity)
    have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
    refine ⟨Metric.closedBall 0 b, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := (κ k : Measure E))
      (Eventually.of_forall fun x : E => sq_nonneg ‖x‖) (hi k) (b ^ 2)
    have h2 : (κ k : Measure E).real {x : E | b ^ 2 ≤ ‖x‖ ^ 2} ≤ ε.toReal := by
      have h3 : b ^ 2 * (κ k : Measure E).real {x : E | b ^ 2 ≤ ‖x‖ ^ 2} ≤ |R| + 1 :=
        h1.trans ((hR k).trans (by linarith [le_abs_self R]))
      have h5 : (|R| + 1) = b ^ 2 * ε.toReal := by rw [hb2]; field_simp
      have h6 : 0 < b ^ 2 := by positivity
      rw [h5] at h3
      exact le_of_mul_le_mul_left h3 h6
    have h4 : (Metric.closedBall (0 : E) b)ᶜ ⊆ {x : E | b ^ 2 ≤ ‖x‖ ^ 2} := by
      intro x hx
      have h5 : b < ‖x‖ := by simpa using hx
      exact pow_le_pow_left₀ hb0.le h5.le 2
    refine (measure_mono h4).trans ?_
    rw [← ENNReal.ofReal_toReal hεt, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h2
  have hc := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨ρ, -, hρ⟩ := isCompact_iff_ultrafilter_le_nhds.1 hc (l.map κ) (by
    rw [le_principal_iff]
    exact mem_map.2 (Eventually.of_forall fun k => subset_closure ⟨k, rfl⟩))
  exact ⟨ρ, hρ⟩

/-- Row laws that pass all tests in the limit are close to output laws of loose displacements. -/
theorem limit_loose {m : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule (m + 1) S) {c e : ℝ}
    (u : ℝ) (hc0 : 0 ≤ c) (he : 0 < e) {α : Type*} (l : Ultrafilter α)
    (κ : α → Measure (Rows r (m + 1))) [∀ k, IsProbabilityMeasure (κ k)] {M : ℝ}
    (hκ2 : ∀ k, MemLp (fun x => x) 2 (κ k)) (hM : ∀ k, ∫ x, ‖x‖ ^ 2 ∂(κ k) ≤ M)
    (htest : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ),
      θ = 0 ∨ θ = -(Real.pi / 2) →
      Tendsto (fun k => ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂(κ k) -
        Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2) *
          ∫ x, Real.cos (θ + probe j s t x) ∂(κ k)) l (𝓝 0))
    (hZ : ∀ ε > 0, ∀ᶠ k in l, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂(κ k) ≤ (1 + ε) * (a ⬝ᵥ a))
    (hD : ∀ᶠ k in l, ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ disp x) ^ 2 ∂(κ k) ≤
      a ⬝ᵥ (1 - c • S 1) *ᵥ a + e / 2 * (a ⬝ᵥ a))
    (hres : ∀ i < m, ∀ᶠ k in l, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂(κ k) ≤
        a ⬝ᵥ (1 - S (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in l, ∃ D, Loose m S c e D ∧
      W2 ((κ k).map (out u)) (outputLaw (m + 1) S u D) ≤ ENNReal.ofReal δ := by
  let κ' : α → ProbabilityMeasure (Rows r (m + 1)) := fun k => ⟨κ k, inferInstance⟩
  have hi : ∀ k, Integrable (fun x : Rows r (m + 1) => ‖x‖ ^ 2) (κ' k : Measure _) := fun k =>
    (hκ2 k).integrable_norm_pow two_ne_zero
  obtain ⟨ρ, hρ⟩ := limit_exists l hi hM
  have hρ2 : MemLp (fun x => x) 2 (ρ : Measure (Rows r (m + 1))) := by
    have h := (weak_le hρ (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => sq_nonneg _) hi
      (Eventually.of_forall hM)).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hcos : ∀ {f : Rows r (m + 1) → ℝ}, Continuous f →
      Tendsto (fun k => ∫ x, Real.cos (f x) ∂(κ k)) l (𝓝 (∫ x, Real.cos (f x) ∂(ρ : Measure _))) := by
    intro f hf
    let F : Rows r (m + 1) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => Real.cos (f x)) (Real.continuous_cos.comp hf) 1 fun x => by
        simpa using Real.abs_cos_le_one _
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F
  have hind : ∀ j : Fin (m + 1), (ρ : Measure (Rows r (m + 1))).map
      (fun x => ((cut j x.1, cut (j + 1) x.2), x.1 j)) =
      ((ρ : Measure (Rows r (m + 1))).map fun x => (cut j x.1, cut (j + 1) x.2)).prod
        (gauss (S (j + 1) - S j)) := by
    intro j
    refine indep_of_tests (hS.mono j j.2) j fun s t v θ hθ => ?_
    have h1 : Continuous fun x : Rows r (m + 1) => θ + (probe j s t x + x.1 j ⬝ᵥ v) := by
      unfold dotProduct; fun_prop
    have h2 : Continuous fun x : Rows r (m + 1) => θ + probe j s t x := by fun_prop
    have h3 := (hcos h1).sub ((hcos h2).const_mul
      (Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)))
    exact sub_eq_zero.1 (tendsto_nhds_unique h3 (htest j s t v θ hθ))
  have hres' : ∀ i < m, ∀ a : Fin r → ℝ,
      ∫ x : Rows r (m + 1), (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2
        ∂(ρ : Measure (Rows r (m + 1))) ≤ a ⬝ᵥ (1 - S (i + 1)) *ᵥ a + e * (a ⬝ᵥ a) := by
    intro i hi' a
    have hc : Continuous fun x : Rows r (m + 1) =>
        ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0 := by
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    have hc2 : Continuous fun x : Rows r (m + 1) =>
        (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 := by
      unfold dotProduct; fun_prop
    refine (weak_le hρ hc2 (fun x => sq_nonneg _) (fun k => ?_) ((hres i hi').mono
      fun k hk => hk a)).2
    have h1 : MemLp (fun x : Rows r (m + 1) =>
        ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) 2 (κ k) := by
      refine memLp_finsetSum _ fun j _ => ?_
      split_ifs
      · exact memLp_mark (hκ2 k) j
      · exact MemLp.zero
    have h2 : MemLp (fun x : Rows r (m + 1) =>
        a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) 2 (κ k) := by
      unfold dotProduct
      exact memLp_finsetSum _ fun i _ => ((memLp_pi_iff.1 h1) i).const_mul (a i)
    exact h2.integrable_sq
  obtain ⟨ε, hε, hesc⟩ := escape hS u hc0 he hρ2 hind hres' hδ
  filter_upwards [weak_coupling hρ hε, hZ ε hε, hD] with k ⟨γ, g1, g2, g3⟩ h1 h2
  exact hesc (κ k) (hκ2 k) h1 h2 γ g1 g2 g3

end Access

#print axioms Access.limit_loose
