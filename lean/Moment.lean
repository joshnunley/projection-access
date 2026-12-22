import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The second moment bound for a finite family of events. -/

open MeasureTheory

namespace Access

/-- If the events are nearly independent on average, some event occurs. -/
theorem second_moment {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset I) (A : I → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∑ i ∈ s, P.real (A i)) ^ 2 ≤
      P.real (⋃ i ∈ s, A i) * ∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j) := by
  set U := ⋃ i ∈ s, A i with hU
  have mU : MeasurableSet U := Finset.measurableSet_biUnion s hA
  let c : Ω → ℝ := fun x => ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) x
  have ii : ∀ B : Set Ω, MeasurableSet B → Integrable (B.indicator fun _ => (1 : ℝ)) P :=
    fun B hB => (integrable_const 1).indicator hB
  have e1 : ∫ x, c x ∂P = ∑ i ∈ s, P.real (A i) := by
    rw [integral_finsetSum _ fun i hi => ii _ (hA i hi)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_indicator (hA i hi), setIntegral_const, smul_eq_mul, mul_one]
  have e2 : ∀ x, c x ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    simp only [c]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : x ∈ A i <;> by_cases h2 : x ∈ A j <;> simp [h1, h2]
  have i2 : Integrable (fun x => c x ^ 2) P := by
    simp_rw [e2]
    exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      ii _ ((hA i hi).inter (hA j hj))
  have e3 : ∫ x, c x ^ 2 ∂P = ∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j) := by
    simp_rw [e2]
    rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      ii _ ((hA i hi).inter (hA j hj))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j hj => ii _ ((hA i hi).inter (hA j hj))]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_indicator ((hA i hi).inter (hA j hj)), setIntegral_const, smul_eq_mul, mul_one]
  have i1 : Integrable c P := integrable_finsetSum _ fun i hi => ii _ (hA i hi)
  have e4 : ∀ x, c x = c x * U.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, mul_zero]
      refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h1 => h ?_) _
      exact Set.mem_biUnion hi h1
  rw [← e1, ← e3]
  -- the quadratic `∫ (t c - 1_U)²` is nonnegative
  have e5 : ∀ t : ℝ, 0 ≤ t ^ 2 * ∫ x, c x ^ 2 ∂P - 2 * t * ∫ x, c x ∂P + P.real U := by
    intro t
    have h1 : 0 ≤ ∫ x, (t * c x - U.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂P :=
      integral_nonneg fun x => sq_nonneg _
    have h2 : ∀ x, (t * c x - U.indicator (fun _ => (1 : ℝ)) x) ^ 2 =
        (t ^ 2 * c x ^ 2 - 2 * t * c x) + U.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      have h3 : U.indicator (fun _ => (1 : ℝ)) x ^ 2 = U.indicator (fun _ => (1 : ℝ)) x := by
        by_cases h : x ∈ U <;> simp [h]
      have h4 := e4 x
      linear_combination h3 + 2 * t * h4
    simp_rw [h2] at h1
    have j2 : Integrable (fun x => t ^ 2 * c x ^ 2) P := i2.const_mul _
    have j1 : Integrable (fun x => 2 * t * c x) P := i1.const_mul _
    have j3 : Integrable (fun x => t ^ 2 * c x ^ 2 - 2 * t * c x) P := j2.sub j1
    rw [integral_add j3 (ii U mU), integral_sub j2 j1, integral_const_mul, integral_const_mul,
      integral_indicator mU, setIntegral_const, smul_eq_mul, mul_one] at h1
    exact h1
  have h0 : 0 ≤ ∫ x, c x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have h6 := discrim_le_zero (a := ∫ x, c x ^ 2 ∂P) (b := -(2 * ∫ x, c x ∂P)) (c := P.real U)
    fun t => by have := e5 t; nlinarith
  rw [discrim] at h6
  nlinarith

end Access

#print axioms Access.second_moment
