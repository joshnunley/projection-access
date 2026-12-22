import Tail

/-! A lower bound for the probability that the squared length of a Gaussian vector lies in a
window above its mean, with the sharp exponential rate up to the width of the window. -/

open MeasureTheory ProbabilityTheory Matrix Real

namespace Access.Exposure

/-- The exponential moment that controls one side of the window. -/
lemma side_moment {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (d : ℕ) :
    exp (-((s - 1) / (2 * s * m) * (s * m * d))) *
      ∫ z, exp (((m - 1) / (2 * m) + (s - 1) / (2 * s * m)) * (z ⬝ᵥ z)) ∂(gv (Fin d)) =
      √m ^ d * exp (-(d * rate s)) := by
  have h1 : (m - 1) / (2 * m) + (s - 1) / (2 * s * m) < 1 / 2 := by
    have h2 : (m - 1) / (2 * m) + (s - 1) / (2 * s * m) = 1 / 2 - 1 / (2 * s * m) := by
      field_simp; ring
    rw [h2]
    have : 0 < 1 / (2 * s * m) := by positivity
    linarith
  rw [integral_exp_dot h1, Fintype.card_fin, ← chernoff_value hs]
  have h2 : 1 / (1 - 2 * ((m - 1) / (2 * m) + (s - 1) / (2 * s * m))) =
      m * (1 / (1 - 2 * ((s - 1) / (2 * s)))) := by
    have h3 : 1 - 2 * ((m - 1) / (2 * m) + (s - 1) / (2 * s * m)) = 1 / (s * m) := by
      field_simp; ring
    have h4 : 1 - 2 * ((s - 1) / (2 * s)) = 1 / s := by field_simp; ring
    rw [h3, h4]; field_simp
  rw [h2, Real.sqrt_mul hm.le, mul_pow]
  have h3 : -((s - 1) / (2 * s * m) * (s * m * d)) = -((s - 1) / (2 * s)) * (s * d) := by
    field_simp
  rw [h3]; ring

/-- The window bound with both error terms. -/
lemma window_raw {m τ : ℝ} (hm : 1 ≤ m) (h0 : 0 < τ) (h1 : τ < 1) (d : ℕ) :
    √m ^ d * (1 - exp (-(d * rate (1 + τ))) - exp (-(d * rate (1 - τ)))) ≤
      exp ((m - 1) / (2 * m) * ((1 + τ) * m * d)) * (gv (Fin d)).real
        {z | (1 - τ) * m * d ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ (1 + τ) * m * d} := by
  have hm0 : 0 < m := by linarith
  set t := (m - 1) / (2 * m) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  set A : Set (Fin d → ℝ) := {z | (1 - τ) * m * d ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ (1 + τ) * m * d} with hA
  have mA : MeasurableSet A := by
    have h2 : Measurable fun z : Fin d → ℝ => z ⬝ᵥ z := by unfold dotProduct; fun_prop
    exact (measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const)
  have half : ∀ s : ℝ, 0 < s → t + (s - 1) / (2 * s * m) < 1 / 2 := fun s hs => by
    have h2 : t + (s - 1) / (2 * s * m) = 1 / 2 - 1 / (2 * s * m) := by
      rw [ht]; field_simp; ring
    rw [h2]
    have : 0 < 1 / (2 * s * m) := by positivity
    linarith
  have ht2 : t < 1 / 2 := by
    have h2 := half 1 zero_lt_one
    simpa using h2
  let F : ℝ → (Fin d → ℝ) → ℝ := fun s z => exp (-((s - 1) / (2 * s * m) * (s * m * d))) *
    exp ((t + (s - 1) / (2 * s * m)) * (z ⬝ᵥ z))
  have iF : ∀ s : ℝ, 0 < s → Integrable (F s) (gv (Fin d)) := fun s hs =>
    (integrable_exp_dot (half s hs)).const_mul _
  have eF : ∀ s : ℝ, 0 < s → ∫ z, F s z ∂(gv (Fin d)) = √m ^ d * exp (-(d * rate s)) :=
    fun s hs => by
      simp only [F]
      rw [integral_const_mul]
      exact side_moment hm0 hs d
  have pF : ∀ s z, 0 ≤ F s z := fun s z => by positivity
  have h2 : ∫ z, exp (t * (z ⬝ᵥ z)) ∂(gv (Fin d)) ≤ ∫ z,
      (A.indicator (fun _ => exp (t * ((1 + τ) * m * d))) z + F (1 + τ) z) + F (1 - τ) z
        ∂(gv (Fin d)) := by
    refine integral_mono (integrable_exp_dot ht2) ((((integrable_const _).indicator mA).add
      (iF _ (by linarith))).add (iF _ (by linarith))) fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      have h3 : exp (t * (z ⬝ᵥ z)) ≤ exp (t * ((1 + τ) * m * d)) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left hz.2 t0)
      linarith [pF (1 + τ) z, pF (1 - τ) z]
    · rw [Set.indicator_of_notMem hz, zero_add]
      have h3 : ∀ s, 0 < s → 0 ≤ (s - 1) * (z ⬝ᵥ z - s * m * d) →
          exp (t * (z ⬝ᵥ z)) ≤ F s z := fun s hs h4 => by
        simp only [F]
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        have h5 : 0 ≤ (s - 1) * (z ⬝ᵥ z - s * m * d) / (2 * s * m) := by positivity
        have h6 : (s - 1) * (z ⬝ᵥ z - s * m * d) / (2 * s * m) =
            -((s - 1) / (2 * s * m) * (s * m * d)) + (s - 1) / (2 * s * m) * (z ⬝ᵥ z) := by ring
        linarith
      rcases lt_or_ge ((1 + τ) * m * d) (z ⬝ᵥ z) with h4 | h4
      · have := h3 (1 + τ) (by linarith) (mul_nonneg (by linarith) (by linarith))
        linarith [pF (1 - τ) z]
      · have h5 : z ⬝ᵥ z < (1 - τ) * m * d := by
          by_contra h6
          exact hz ⟨not_lt.1 h6, h4⟩
        have := h3 (1 - τ) (by linarith) (mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith))
        linarith [pF (1 + τ) z]
  have j1 : Integrable (fun z => A.indicator (fun _ => exp (t * ((1 + τ) * m * d))) z)
    (gv (Fin d)) := (integrable_const _).indicator mA
  have j2 : Integrable (fun z => F (1 + τ) z) (gv (Fin d)) := iF _ (by linarith)
  have j3 : Integrable (fun z => F (1 - τ) z) (gv (Fin d)) := iF _ (by linarith)
  have j4 : Integrable (fun z => A.indicator (fun _ => exp (t * ((1 + τ) * m * d))) z +
    F (1 + τ) z) (gv (Fin d)) := j1.add j2
  rw [integral_exp_dot ht2, Fintype.card_fin, integral_add j4 j3, integral_add j1 j2,
    eF _ (by linarith), eF _ (by linarith), integral_indicator mA, setIntegral_const,
    smul_eq_mul] at h2
  have h3 : 1 / (1 - 2 * t) = m := by rw [ht]; field_simp; ring
  rw [h3] at h2
  linarith

/-- The probability of the window decays at the rate of its lower end, up to its width. -/
theorem window {m τ : ℝ} (hm : 1 ≤ m) (h0 : 0 < τ) (h1 : τ < 1) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 1 / 2 * exp (-(d * (((m - 1) * (1 + τ) - log m) / 2))) ≤
      (gv (Fin d)).real {z | (1 - τ) * m * d ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ (1 + τ) * m * d} := by
  have r1 : 0 < rate (1 + τ) := rate_pos (by linarith) (by linarith)
  have r2 : 0 < rate (1 - τ) := rate_pos (by linarith) (by linarith)
  have small : ∀ r : ℝ, 0 < r → ∀ᶠ d : ℕ in Filter.atTop, exp (-(d * r)) ≤ 1 / 4 := fun r hr => by
    have h2 : Filter.Tendsto (fun d : ℕ => -((d : ℝ) * r)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
    exact (tendsto_exp_atBot.comp h2).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 ((small _ r1).and (small _ r2))
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨h2, h3⟩ := hD d hd
  have hm0 : 0 < m := by linarith
  have h4 := window_raw hm h0 h1 d
  have h5 : √m ^ d * (1 / 2) ≤
      √m ^ d * (1 - exp (-(d * rate (1 + τ))) - exp (-(d * rate (1 - τ)))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 := h5.trans h4
  have h7 : √m ^ d = exp (d * (log m / 2)) := by
    rw [mul_comm, exp_mul, rpow_natCast, ← log_sqrt hm0.le, exp_log (sqrt_pos.2 hm0)]
  rw [h7] at h6
  have h8 : exp (-(d * (((m - 1) * (1 + τ) - log m) / 2))) =
      exp (d * (log m / 2)) * (exp ((m - 1) / (2 * m) * ((1 + τ) * m * d)))⁻¹ := by
    rw [← exp_neg, ← exp_add]
    congr 1
    field_simp
    ring
  rw [h8]
  set E := exp ((m - 1) / (2 * m) * ((1 + τ) * m * d)) with hE
  have hE0 : 0 < E := exp_pos _
  calc _ = E⁻¹ * (exp (d * (log m / 2)) * (1 / 2)) := by ring
    _ ≤ E⁻¹ * (E * _) := mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hE0.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hE0.ne', one_mul]

end Access.Exposure

#print axioms Access.Exposure.window
