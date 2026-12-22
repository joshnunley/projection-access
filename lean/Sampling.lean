import Loss
import Seedwise
import Scalar

/-! Theorem 3 of the paper for samples, upper bounds for noise-stable procedures and for adaptive
scalar linear measurements. They follow from the two confinement parts of Theorem 1 in the same way
as `products_score_upper` follows from the one for matrix products. -/

open MeasureTheory ProbabilityTheory Matrix Filter Real
open scoped ENNReal Topology

namespace Access

open Access.Exposure Access.Grove

variable {u : ℝ}

/-- **Theorem 3, samples, upper bound for noise-stable procedures.** For small fixed `p`, the fitted
score of every noise-stable procedure is at most `u + (2√2/3 + η) √(p log (1/p))` with probability
tending to one. -/
theorem stable_score_upper (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {n d : ℕ → ℕ}, Growing n d u →
      ∀ {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)]
        (Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin 1) ℝ),
      (∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) →
      (∀ k ω X, (Q k ω X)ᵀ * Q k ω X = 1) →
      Tendsto (fun ρ => limsup (fun k => ∫⁻ ω, defect (Q k ω) ρ ∂μ k) atTop) (𝓝[<] 1) (𝓝 0) →
      Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
        {x | u + (2 * √2 / 3 + η) * gain p < score p (rowLaw (x.2 * Q k x.1 x.2))}) atTop
          (𝓝 0) := by
  filter_upwards [outputs_upper hu (half_pos hη), small_range] with p h hp n d hg Ω _ μ _ Q meas
    orth stable
  have hγ : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  have h1 := stable_confined hu hg μ Q meas orth stable (ε := η / 2 * gain p) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => measure_mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra h2
  have : IsProbabilityMeasure (rowLaw (x.2 * Q k x.1 x.2)) := rowLaw_prob (hg.pos k) _
  have h3 := score_near hp.1 hp.2.le (by positivity) h (not_le.1 h2)
  linarith

/-- **Theorem 3, samples, upper bound for scalar measurements.** For small fixed `p`, the fitted
score of every sequence of procedures that use `o(nd)` adaptive scalar linear measurements is at
most `u + (2√2/3 + η) √(p log (1/p))` with probability tending to one. -/
theorem scalar_score_upper (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ {k : ℕ → ℕ},
      Tendsto (fun j => (k j : ℝ) / (n j * d j)) atTop (𝓝 0) →
      ∀ {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
        [∀ j, IsProbabilityMeasure (μ j)] (S : ∀ j, Multi.Survey (Ω j) (n j) (d j) 1),
      Tendsto (fun j => ((μ j).prod (gmat (Fin (n j)) (Fin (d j))))
        {x | u + (2 * √2 / 3 + η) * gain p <
          score p (rowLaw (x.2 * (S j).output (k j) x.1 x.2))}) atTop (𝓝 0) := by
  filter_upwards [outputs_upper hu (half_pos hη), small_range] with p h hp n d hg k hk Ω _ μ _ S
  have hγ : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  have h1 := scalar_confined hu hg hk μ S (ε := η / 2 * gain p) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun j => measure_mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra h2
  have : IsProbabilityMeasure (rowLaw (x.2 * (S j).output (k j) x.1 x.2)) := rowLaw_prob (hg.pos j) _
  have h3 := score_near hp.1 hp.2.le (by positivity) h (not_le.1 h2)
  linarith

/-- **Theorem 3, samples, lower bound for scalar measurements.** For small fixed `p`,
deterministic procedures which use `o(nd)` scalar linear measurements reach the score
`u + (2√2/3 - η) √(p log (1/p))` with probability tending to one. -/
theorem scalar_score_lower (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {n d : ℕ → ℕ}, Growing n d u → (∀ j, 1 ≤ d j) →
      ∃ (k : ℕ → ℕ) (S : ∀ j, Multi.Survey Unit (n j) (d j) 1),
        Tendsto (fun j => (k j : ℝ) / (n j * d j)) atTop (𝓝 0) ∧
        Tendsto (fun j => gmat (Fin (n j)) (Fin (d j))
          {X | score p (rowLaw (X * (S j).output (k j) () X)) <
            u + (2 * √2 / 3 - η) * gain p}) atTop (𝓝 0) := by
  filter_upwards [products_score_lower u hη] with p h n d hg hd
  obtain ⟨m, P, h1⟩ := h hg hd
  choose S hS using fun j => Multi.survey_exists (P j) m
  refine ⟨fun j => m * (n j * 1 + d j * 1), S, questions_small hg m 1, h1.congr fun j => ?_⟩
  congr 1
  ext X
  simp only [Set.mem_ofPred_eq, Procedure.fitted, hS j]

end Access

#print axioms Access.stable_score_upper
#print axioms Access.scalar_score_upper
#print axioms Access.scalar_score_lower
