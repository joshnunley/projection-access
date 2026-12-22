import Prepend
import Score

/-! Partial sums of the increments: the sum before a step is Gaussian with the variance of the
schedule, and the remainder is independent of the information before that step. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

variable {r J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}

/-- The sum of the increments selected by `s`. -/
noncomputable def partialSum (s : Fin J → Prop) [DecidablePred s] (x : Input r J) : Fin r → ℝ :=
  ∑ i, if s i then x.2 i else 0

lemma measurable_partialSum (s : Fin J → Prop) [DecidablePred s] :
    Measurable (partialSum s : Input r J → Fin r → ℝ) := by
  unfold partialSum
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · fun_prop
  · exact measurable_const

lemma partialSum_law (hS : Schedule J S) (s : Fin J → Prop) [DecidablePred s] :
    (inputs J S).map (partialSum s) = gauss (∑ i : Fin J, if s i then S (i + 1) - S i else 0) := by
  let f : (i : Fin J) → (Fin r → ℝ) → Fin r → ℝ := fun i y => if s i then y else 0
  have hf : ∀ i, Measurable (f i) := fun i => by
    unfold f; split_ifs
    · exact measurable_id
    · exact measurable_const
  have h1 : ∀ i : Fin J, (gauss (S (i + 1) - S i)).map (f i) =
      gauss (if s i then S (i + 1) - S i else 0) := fun i => by
    unfold f; split_ifs
    · exact Measure.map_id
    · rw [gauss_null]; simp
  have h2 : (partialSum s : Input r J → Fin r → ℝ) =
      (fun g : Fin J → Fin r → ℝ => ∑ j, g j) ∘ (fun g i => f i (g i)) ∘ Prod.snd := rfl
  have h3 : Measurable fun (g : Fin J → Fin r → ℝ) i => f i (g i) :=
    measurable_pi_iff.2 fun i => (hf i).comp (measurable_pi_apply i)
  rw [h2, ← Measure.map_map (by fun_prop) (h3.comp measurable_snd),
    ← Measure.map_map h3 measurable_snd, inputs, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.pi_map_pi fun i => (hf i).aemeasurable]
  simp_rw [h1]
  refine gauss_sum fun i => ?_
  split_ifs
  · exact hS.mono i i.2
  · exact PosSemidef.zero

lemma sum_first (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) :
    ∑ i : Fin J, (if i.1 < j then S (i + 1) - S i else 0) = S j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then S (i + 1) - S i else 0),
    ← Finset.sum_filter]
  have h : (Finset.range J).filter (fun i => i < j) = Finset.range j := by
    ext i; simp; omega
  rw [h, Finset.sum_range_sub, hS.zero, sub_zero]

lemma sum_last (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) :
    ∑ i : Fin J, (if ¬i.1 < j then S (i + 1) - S i else 0) = 1 - S j := by
  rw [← hS.sum, ← sum_first hS hj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 < j <;> simp [h]

/-- The sum of the first `j` increments and that of the others. -/
noncomputable abbrev past (j : ℕ) : Input r J → Fin r → ℝ := partialSum fun i => i.1 < j
noncomputable abbrev rest (j : ℕ) : Input r J → Fin r → ℝ := partialSum fun i => ¬i.1 < j

lemma past_add_rest (j : ℕ) (x : Input r J) : past j x + rest j x = ∑ i, x.2 i := by
  rw [past, rest, partialSum, partialSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 < j <;> simp [h]

lemma past_law (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) :
    (inputs J S).map (past j) = gauss (S j) := by rw [partialSum_law hS, sum_first hS hj]

lemma rest_law (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) :
    (inputs J S).map (rest j) = gauss (1 - S j) := by rw [partialSum_law hS, sum_last hS hj]

/-- The later increments are independent of the information before step `j`. -/
lemma indep_later (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) :
    IndepFun (fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i))
      (fun p : Input r J => fun i : {i : Fin J // ¬i.1 < j} => p.2 i) (inputs J S) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun i : Fin J => gauss (S (i + 1) - S i)) (fun i => i.1 < j)
  have h2 := (MeasurePreserving.id (volume : Measure unitInterval)).prod h1
  have h3 := (measurePreserving_prodAssoc (volume : Measure unitInterval)
    (Measure.pi fun i : {i : Fin J // i.1 < j} => gauss (S (i.1 + 1) - S i.1))
    (Measure.pi fun i : {i : Fin J // ¬i.1 < j} => gauss (S (i.1 + 1) - S i.1))).symm
  have h4 := h3.comp h2
  have m1 : Measurable fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) := by
    fun_prop
  have m2 : Measurable fun p : Input r J => fun i : {i : Fin J // ¬i.1 < j} => p.2 i := by
    fun_prop
  have h5 : (inputs J S).map (fun p : Input r J =>
      ((p.1, fun i : {i : Fin J // i.1 < j} => p.2 i), fun i : {i : Fin J // ¬i.1 < j} => p.2 i)) =
      ((volume : Measure unitInterval).prod
        (Measure.pi fun i : {i : Fin J // i.1 < j} => gauss (S (i.1 + 1) - S i.1))).prod
        (Measure.pi fun i : {i : Fin J // ¬i.1 < j} => gauss (S (i.1 + 1) - S i.1)) := h4.map_eq
  rw [indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable, h5]
  congr 1
  · have h6 := congrArg (Measure.map Prod.fst) h5
    rw [Measure.map_map measurable_fst (m1.prodMk m2), Measure.map_fst_prod, measure_univ,
      one_smul] at h6
    exact h6.symm
  · have h6 := congrArg (Measure.map Prod.snd) h5
    rw [Measure.map_map measurable_snd (m1.prodMk m2), Measure.map_snd_prod, measure_univ,
      one_smul] at h6
    exact h6.symm

lemma measurable_past (j : ℕ) : Measurable[before r J j] (past j : Input r J → Fin r → ℝ) := by
  have h : (past j : Input r J → Fin r → ℝ) =
      (fun q : unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ) => ∑ i, q.2 i) ∘
        fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) := by
    funext x
    simp only [past, partialSum, Function.comp]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  rw [h]
  exact (by fun_prop : Measurable fun q : unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ) =>
    ∑ i, q.2 i).comp (comap_measurable _)

/-- On an event known before step `j`, means of functions of the remaining sum factorize. -/
lemma rest_factor (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) {f : (Fin r → ℝ) → ℝ}
    (hf : Measurable f) {T : Set (Input r J)} (hT : MeasurableSet[before r J j] T) :
    ∫ x in T, f (rest j x) ∂(inputs J S) =
      (inputs J S).real T * ∫ y, f y ∂(gauss (1 - S j)) := by
  obtain ⟨B, hB, rfl⟩ := hT
  set F := fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) with hF
  set G := fun p : Input r J => fun i : {i : Fin J // ¬i.1 < j} => p.2 i with hG
  have mF : Measurable F := by fun_prop
  have mG : Measurable G := by fun_prop
  have h1 := indep_later S j (J := J)
  have m1 : Measurable (B.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hB
  have m2 : Measurable fun y : {i : Fin J // ¬i.1 < j} → Fin r → ℝ => f (∑ i, y i) :=
    hf.comp (by fun_prop)
  have h3 := (h1.comp m1 m2).integral_fun_mul_eq_mul_integral (m1.comp mF).aestronglyMeasurable
    (m2.comp mG).aestronglyMeasurable
  have e : ∀ x : Input r J, rest j x = ∑ i, G x i := by
    intro x
    simp only [rest, partialSum, hG]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  have h4 : ∫ x, f (rest j x) ∂(inputs J S) = ∫ y, f y ∂(gauss (1 - S j)) := by
    rw [← rest_law hS hj, integral_map (measurable_partialSum _).aemeasurable
      hf.aestronglyMeasurable]
  rw [← h4, ← integral_indicator (mF hB)]
  have h5 : ∫ x, (B.indicator (fun _ => (1 : ℝ)) ∘ F) x ∂(inputs J S) =
      (inputs J S).real (F ⁻¹' B) := by
    have : (B.indicator fun _ => (1 : ℝ)) ∘ F = (F ⁻¹' B).indicator fun _ => (1 : ℝ) := rfl
    rw [this, integral_indicator (mF hB), setIntegral_const, smul_eq_mul, mul_one]
  rw [h5] at h3
  simp_rw [e]
  refine Eq.trans ?_ h3
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (F ⁻¹' B).indicator (fun x => f (∑ i, G x i)) x =
    B.indicator (fun _ => (1 : ℝ)) (F x) * f (∑ i, G x i)
  by_cases h : F x ∈ B
  · rw [Set.indicator_of_mem h, one_mul, Set.indicator_of_mem (show x ∈ F ⁻¹' B from h)]
  · rw [Set.indicator_of_notMem h, zero_mul, Set.indicator_of_notMem (show x ∉ F ⁻¹' B from h)]

lemma rest_sq (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) (a : Fin r → ℝ) {T : Set (Input r J)}
    (hT : MeasurableSet[before r J j] T) :
    ∫ x in T, (a ⬝ᵥ rest j x) ^ 2 ∂(inputs J S) =
      (inputs J S).real T * (a ⬝ᵥ (1 - S j) *ᵥ a) := by
  rw [← gauss_sq (hS.le_one hj)]
  exact rest_factor hS hj (f := fun y => (a ⬝ᵥ y) ^ 2) (by unfold dotProduct; fun_prop) hT

end Access

#print axioms Access.rest_sq
#print axioms Access.past_law
