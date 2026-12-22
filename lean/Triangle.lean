import Region
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The triangle inequality for quadratic Wasserstein distance. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

variable {ι : Type*} [Fintype ι]

/-- Euclidean length as an extended number. -/
noncomputable def elen (x : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal √(x ⬝ᵥ x)

lemma dot_nonneg' (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma elen_sq (x : ι → ℝ) : elen x ^ (2 : ℝ) = ENNReal.ofReal (x ⬝ᵥ x) := by
  rw [elen, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
  congr 1
  rw [Real.rpow_two, Real.sq_sqrt (dot_nonneg' x)]

lemma elen_add_le (x y : ι → ℝ) : elen (x + y) ≤ elen x + elen y := by
  have h : ∀ z : ι → ℝ, √(z ⬝ᵥ z) = ‖WithLp.toLp 2 z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  rw [elen, elen, elen, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h, h, h, WithLp.toLp_add]
  exact norm_add_le _ _

@[fun_prop] lemma measurable_elen : Measurable (elen : (ι → ℝ) → ℝ≥0∞) := by
  unfold elen dotProduct; fun_prop

/-- Root mean square distance under a coupling. -/
noncomputable def cost (γ : Measure ((ι → ℝ) × (ι → ℝ))) : ℝ≥0∞ :=
  (∫⁻ p, elen (p.1 - p.2) ^ (2 : ℝ) ∂γ) ^ (1 / 2 : ℝ)

lemma W2_le_cost {μ ν : Measure (ι → ℝ)} (γ : Measure ((ι → ℝ) × (ι → ℝ)))
    (h1 : γ.map Prod.fst = μ) (h2 : γ.map Prod.snd = ν) : W2 μ ν ≤ cost γ := by
  rw [W2, cost]
  simp_rw [elen_sq]
  exact ENNReal.rpow_le_rpow (iInf₂_le γ (show _ ∧ _ from ⟨h1, h2⟩)) (by norm_num)

lemma exists_cost {μ ν : Measure (ι → ℝ)} {a : ℝ≥0∞} (h : W2 μ ν < a) :
    ∃ γ : Measure ((ι → ℝ) × (ι → ℝ)), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ cost γ < a := by
  rw [W2] at h
  have h1 := ENNReal.rpow_lt_rpow h (z := 2) (by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, ⟨h2, h3⟩, h4⟩ := h1
  refine ⟨γ, h2, h3, ?_⟩
  rw [cost]
  simp_rw [elen_sq]
  have h5 := ENNReal.rpow_lt_rpow h4 (z := 1 / 2) (by norm_num)
  rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h5

/-- Two couplings with a common middle law can be glued. -/
lemma glue_cost {μ ν ρ : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    {γ1 γ2 : Measure ((ι → ℝ) × (ι → ℝ))} (h1 : γ1.map Prod.fst = μ) (h2 : γ1.map Prod.snd = ν)
    (h3 : γ2.map Prod.fst = ν) (h4 : γ2.map Prod.snd = ρ) : W2 μ ρ ≤ cost γ1 + cost γ2 := by
  have hp : ∀ γ : Measure ((ι → ℝ) × (ι → ℝ)), γ.map Prod.fst = ν → IsProbabilityMeasure γ := by
    intro γ h
    refine ⟨?_⟩
    have h5 := measure_univ (μ := ν)
    rwa [← h, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  let γ1' := γ1.map Prod.swap
  have h1' : γ1'.map Prod.fst = ν := by
    rw [Measure.map_map measurable_fst measurable_swap, ← h2]; rfl
  have i1 := hp γ1' h1'
  have i2 := hp γ2 h3
  let k1 := γ1'.condKernel
  let k2 := γ2.condKernel
  have d1 : ν ⊗ₘ k1 = γ1' := by
    rw [← h1']; exact γ1'.disintegrate γ1'.condKernel
  have d2 : ν ⊗ₘ k2 = γ2 := by
    rw [← h3]; exact γ2.disintegrate γ2.condKernel
  let Γ := ν ⊗ₘ (k1 ×ₖ k2)
  have g1 : Γ.map (fun p => (p.1, p.2.1)) = γ1' := by
    rw [← d1]
    ext A hA
    rw [Measure.map_apply (by fun_prop) hA, Measure.compProd_apply hA,
      Measure.compProd_apply ((by fun_prop : Measurable fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) =>
        (p.1, p.2.1)) hA)]
    refine lintegral_congr fun b => ?_
    have h5 : Prod.mk b ⁻¹' ((fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.1, p.2.1)) ⁻¹' A) =
        (Prod.mk b ⁻¹' A) ×ˢ Set.univ := by ext; simp
    rw [h5, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  have g2 : Γ.map (fun p => (p.1, p.2.2)) = γ2 := by
    rw [← d2]
    ext A hA
    rw [Measure.map_apply (by fun_prop) hA, Measure.compProd_apply hA,
      Measure.compProd_apply ((by fun_prop : Measurable fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) =>
        (p.1, p.2.2)) hA)]
    refine lintegral_congr fun b => ?_
    have h5 : Prod.mk b ⁻¹' ((fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => (p.1, p.2.2)) ⁻¹' A) =
        Set.univ ×ˢ (Prod.mk b ⁻¹' A) := by ext; simp
    rw [h5, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
  have m1 : (Γ.map Prod.snd).map Prod.fst = μ := by
    have h5 := congrArg (Measure.map Prod.snd) g1
    rw [Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map measurable_snd measurable_swap] at h5
    rw [Measure.map_map measurable_fst measurable_snd, ← h1]
    exact h5
  have m2 : (Γ.map Prod.snd).map Prod.snd = ρ := by
    have h5 := congrArg (Measure.map Prod.snd) g2
    rw [Measure.map_map measurable_snd (by fun_prop)] at h5
    rw [Measure.map_map measurable_snd measurable_snd, ← h4]
    exact h5
  refine (W2_le_cost _ m1 m2).trans ?_
  have c0 : cost (Γ.map Prod.snd) = (∫⁻ p, elen (p.2.1 - p.2.2) ^ (2 : ℝ) ∂Γ) ^ (1 / 2 : ℝ) := by
    rw [cost, lintegral_map (by fun_prop) measurable_snd]
  have c1 : cost γ1 = (∫⁻ p, elen (p.2.1 - p.1) ^ (2 : ℝ) ∂Γ) ^ (1 / 2 : ℝ) := by
    have h5 : γ1 = γ1'.map Prod.swap := by
      rw [Measure.map_map measurable_swap measurable_swap]; simp
    rw [cost, h5, ← g1, Measure.map_map measurable_swap (by fun_prop),
      lintegral_map (by fun_prop) (by fun_prop)]
    rfl
  have c2 : cost γ2 = (∫⁻ p, elen (p.1 - p.2.2) ^ (2 : ℝ) ∂Γ) ^ (1 / 2 : ℝ) := by
    rw [cost, ← g2, lintegral_map (by fun_prop) (by fun_prop)]
  rw [c0, c1, c2]
  refine le_trans ?_ (ENNReal.lintegral_Lp_add_le (p := 2)
    (f := fun p : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) => elen (p.2.1 - p.1))
    (g := fun p => elen (p.1 - p.2.2)) (by fun_prop) (by fun_prop) (by norm_num))
  refine ENNReal.rpow_le_rpow (lintegral_mono fun p => ENNReal.rpow_le_rpow ?_ (by norm_num))
    (by norm_num)
  have h5 : p.2.1 - p.2.2 = (p.2.1 - p.1) + (p.1 - p.2.2) := by abel
  rw [h5]
  exact elen_add_le _ _

/-- The triangle inequality. -/
theorem W2_triangle (μ ν ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ν] :
    W2 μ ρ ≤ W2 μ ν + W2 ν ρ := by
  rcases eq_or_ne (W2 μ ν + W2 ν ρ) ⊤ with h | h
  · rw [h]; exact le_top
  rw [ENNReal.add_ne_top] at h
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ≥0∞) < (ε / 2 : NNReal) := by exact_mod_cast half_pos hε
  obtain ⟨γ1, h1, h2, h3⟩ := exists_cost (ENNReal.lt_add_right h.1 hε'.ne')
  obtain ⟨γ2, h4, h5, h6⟩ := exists_cost (ENNReal.lt_add_right h.2 hε'.ne')
  refine (glue_cost h1 h2 h4 h5).trans ((add_le_add h3.le h6.le).trans (le_of_eq ?_))
  have h7 : (ε : ℝ≥0∞) = (ε / 2 : NNReal) + (ε / 2 : NNReal) := by
    rw [← ENNReal.coe_add, add_halves]
  rw [h7]; ring

/-- Distance to a set changes by at most the distance between the laws. -/
lemma distW2_triangle (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (L : Set (Measure (ι → ℝ))) : distW2 μ L ≤ W2 μ ν + distW2 ν L := by
  simp only [distW2]
  rw [ENNReal.add_iInf]
  refine le_iInf fun ρ => ?_
  by_cases hρ : ρ ∈ L
  · simp only [hρ, iInf_pos]
    exact (iInf₂_le ρ hρ).trans (W2_triangle μ ν ρ)
  · simp [hρ]

/-- The closure has the same distance function. -/
lemma distW2_closure (μ : Measure (ι → ℝ)) (L : Set (Measure (ι → ℝ)))
    (hL : ∀ ν ∈ L, IsProbabilityMeasure ν) : distW2 μ (closureW2 L) = distW2 μ L := by
  refine le_antisymm (biInf_mono (subset_closureW2 hL)) (le_iInf₂ fun ν hν => ?_)
  have := hν.1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ν', h1, h2⟩ := hν.2 ε (by exact_mod_cast hε)
  exact (iInf₂_le ν' h1).trans ((W2_triangle μ ν ν').trans (add_le_add le_rfl h2.le))

end Access

#print axioms Access.W2_triangle
#print axioms Access.distW2_closure
