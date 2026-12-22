import Marks
import Normal

/-! Small additive errors in the residual bounds can be removed. The schedule is shrunk and the
missing covariance is added to the last increment, before which the displacement is known. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval ENNReal

namespace Access

variable {r : ℕ}

/-- A displacement known before the last increment, whose bounds hold up to `e`. -/
structure Loose (m : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (c e : ℝ)
    (D : Input r (m + 1) → Fin r → ℝ) : Prop where
  meas : Measurable[before r (m + 1) m] D
  sq : MemLp D 2 (inputs (m + 1) S)
  total : ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ D p) ^ 2 ∂(inputs (m + 1) S) ≤
    a ⬝ᵥ (1 - c • S 1) *ᵥ a + e * (a ⬝ᵥ a)
  delay : ∀ j < m, ∃ G : Input r (m + 1) → Fin r → ℝ, Measurable[before r (m + 1) j] G ∧
    MemLp G 2 (inputs (m + 1) S) ∧ ∀ a : Fin r → ℝ,
      ∫ p, (a ⬝ᵥ (D p - G p)) ^ 2 ∂(inputs (m + 1) S) ≤
        a ⬝ᵥ (1 - S (j + 1)) *ᵥ a + e * (a ⬝ᵥ a)

/-- A function of the information before step `j` depends only on that information. -/
lemma eq_of_before {J j : ℕ} {G : Input r J → Fin r → ℝ} (hG : Measurable[before r J j] G)
    {p q : Input r J} (h1 : p.1 = q.1) (h2 : ∀ i : Fin J, i.1 < j → p.2 i = q.2 i) :
    G p = G q := by
  obtain ⟨B, -, hB⟩ := hG (measurableSet_singleton (G p))
  have h3 : p ∈ G ⁻¹' {G p} := rfl
  rw [← hB] at h3
  have h4 : q ∈ G ⁻¹' {G p} := by
    rw [← hB]
    have e : ((q.1, fun i : {i : Fin J // i.1 < j} => q.2 i) :
        unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ)) =
        (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) := by
      rw [h1]; congr 1; funext i; exact (h2 i i.2).symm
    change ((q.1, fun i : {i : Fin J // i.1 < j} => q.2 i) :
        unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ)) ∈ B
    rw [e]; exact h3
  exact h4.symm

/-- Rescaling increments does not change the information. -/
lemma measurable_scale {J j : ℕ} (s : ℝ) :
    @Measurable _ _ (before r J j) (before r J j)
      (fun p : Input r J => ((p.1, s • p.2) : Input r J)) := by
  refine measurable_iff_comap_le.2 ?_
  unfold before
  rw [MeasurableSpace.comap_comp]
  have h : ((fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i)) ∘
      fun p : Input r J => ((p.1, s • p.2) : Input r J)) =
      (fun q : unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ) => (q.1, s • q.2)) ∘
        fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) := rfl
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))

/-- The shrunk schedule. -/
noncomputable def shrink (m : ℕ) (η : ℝ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) :
    Matrix (Fin r) (Fin r) ℝ := if j ≤ m then (1 - η) • S j else 1

lemma shrink_step {m : ℕ} {η : ℝ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hS : Schedule (m + 1) S) (j : Fin (m + 1)) :
    shrink m η S (j + 1) - shrink m η S j = (1 - η) • (S (j + 1) - S j) +
      (if j.1 = m then η else 0) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hj := j.2
  by_cases h : j.1 = m
  · have h1 : ¬ (j.1 + 1 ≤ m) := by omega
    have h2 : j.1 ≤ m := by omega
    simp only [shrink, if_neg h1, if_pos h2, if_pos h]
    have h3 : S (j.1 + 1) = 1 := by rw [h]; exact hS.one
    rw [h3]; module
  · have h1 : j.1 + 1 ≤ m := by omega
    have h2 : j.1 ≤ m := by omega
    simp only [shrink, if_pos h1, if_pos h2, if_neg h]
    module

lemma shrink_schedule {m : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule (m + 1) S) :
    Schedule (m + 1) (shrink m η S) where
  zero := by simp [shrink, hS.zero]
  one := by simp [shrink]
  mono := fun j hj => by
    have h := shrink_step (η := η) hS ⟨j, hj⟩
    simp only at h
    rw [h]
    refine ((hS.mono j hj).smul (by linarith)).add (PosSemidef.one.smul ?_)
    split_ifs
    · exact h0
    · exact le_rfl

/-- Old increments and white noise give the new increments. -/
noncomputable def blend (r m : ℕ) (η : ℝ)
    (q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ)) : Input r (m + 1) :=
  (q.1.1, fun j => √(1 - η) • q.1.2 j + (if j.1 = m then √η else 0) • q.2 j)

lemma measurable_blend (r m : ℕ) (η : ℝ) : Measurable (blend r m η) := by
  unfold blend; fun_prop

/-- White noise attached to every step. -/
noncomputable def white (r J : ℕ) : Measure (Fin J → Fin r → ℝ) :=
  Measure.pi fun _ => gauss 1

instance (r J : ℕ) : IsProbabilityMeasure (white r J) := by unfold white; infer_instance

lemma blend_law {m : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hS : Schedule (m + 1) S) :
    ((inputs (m + 1) S).prod (white r (m + 1))).map (blend r m η) =
      inputs (m + 1) (shrink m η S) := by
  let γ : Fin (m + 1) → Measure (Fin r → ℝ) := fun j => gauss (S (j + 1) - S j)
  let f : Fin (m + 1) → (Fin r → ℝ) × (Fin r → ℝ) → Fin r → ℝ := fun j p =>
    √(1 - η) • p.1 + (if j.1 = m then √η else 0) • p.2
  have hf : ∀ j, Measurable (f j) := fun j => by unfold f; fun_prop
  have hstep : ∀ j, ((γ j).prod (gauss 1)).map (f j) =
      gauss (shrink m η S (j + 1) - shrink m η S j) := by
    intro j
    rw [gauss_noise (hS.mono j j.2), shrink_step hS, Real.sq_sqrt (by linarith)]
    congr 3
    split_ifs
    · rw [Real.sq_sqrt h0]
    · simp
  have h2 : ((Measure.pi γ).prod (white r (m + 1))).map
      (fun p => fun j => f j (p.1 j, p.2 j)) =
      Measure.pi fun j : Fin (m + 1) => gauss (shrink m η S (j + 1) - shrink m η S j) := by
    have h3 := (measurePreserving_arrowProdEquivProdArrow (Fin r → ℝ) (Fin r → ℝ) (Fin (m + 1))
      γ (fun _ => gauss 1)).symm.map_eq
    have h4 := Measure.pi_map_pi (μ := fun j => (γ j).prod (gauss (1 : Matrix (Fin r) (Fin r) ℝ)))
      (f := f) (hμ := fun j => by
        have := Measure.isProbabilityMeasure_map (μ := (γ j).prod (gauss 1)) (hf j).aemeasurable
        infer_instance) fun j => (hf j).aemeasurable
    simp_rw [hstep] at h4
    have hF : Measurable fun (x : Fin (m + 1) → (Fin r → ℝ) × (Fin r → ℝ)) j => f j (x j) :=
      measurable_pi_iff.2 fun j => (hf j).comp (measurable_pi_apply j)
    rw [← h4, ← h3, Measure.map_map hF (MeasurableEquiv.measurable _)]
    rfl
  have h5 : (inputs (m + 1) S).prod (white r (m + 1)) =
      ((volume : Measure unitInterval).prod ((Measure.pi γ).prod (white r (m + 1)))).map
        MeasurableEquiv.prodAssoc.symm :=
    (measurePreserving_prodAssoc _ _ _).symm.map_eq.symm
  have h6 : inputs (m + 1) (shrink m η S) =
      ((volume : Measure unitInterval).prod ((Measure.pi γ).prod (white r (m + 1)))).map
        (Prod.map id fun p => fun j => f j (p.1 j, p.2 j)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by unfold f; fun_prop), Measure.map_id, h2]
    rfl
  rw [h5, h6, Measure.map_map (measurable_blend r m η) (MeasurableEquiv.measurable _)]
  rfl

/-- Mean square length from the coordinate directions. -/
lemma integral_len {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Fin r → ℝ}
    (hD : MemLp D 2 P) :
    ∫ x, D x ⬝ᵥ D x ∂P = ∑ i, ∫ x, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ D x) ^ 2 ∂P := by
  simp_rw [single_one_dotProduct]
  rw [← integral_finsetSum _ fun i _ => ((memLp_pi_iff.1 hD) i).integrable_sq]
  simp [dotProduct, sq]

lemma integrable_len {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Fin r → ℝ}
    (hD : MemLp D 2 P) : Integrable (fun x => D x ⬝ᵥ D x) P := by
  have h : (fun x => D x ⬝ᵥ D x) = fun x => ∑ i, D x i ^ 2 := by
    funext x; simp [dotProduct, sq]
  rw [h]
  exact integrable_finsetSum _ fun i _ => ((memLp_pi_iff.1 hD) i).integrable_sq

/-- A bound in every direction, up to `e`, by a matrix below the identity. -/
lemma integral_len_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Fin r → ℝ}
    (hD : MemLp D 2 P) {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef) {e : ℝ}
    (h : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ D x) ^ 2 ∂P ≤ a ⬝ᵥ (1 - B) *ᵥ a + e * (a ⬝ᵥ a)) :
    ∫ x, D x ⬝ᵥ D x ∂P ≤ r * (1 + e) := by
  rw [integral_len hD]
  have h1 : ∀ i ∈ Finset.univ, ∫ x, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ D x) ^ 2 ∂P ≤ 1 + e := by
    intro i _
    refine (h _).trans ?_
    have h2 : 0 ≤ B i i := hB.diag_nonneg
    simp
    linarith
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp; ring

lemma dot_add_le (x y : Fin r → ℝ) :
    (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  have h := Exposure.dot_self_nonneg (x - y)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h ⊢
  linarith

/-- Loose bounds can be made exact at a small cost in distance. -/
theorem tighten {m : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule (m + 1) S) {c e η u : ℝ}
    (hc0 : 0 ≤ c) (hmc : m = 0 → c = 0) (h0 : 0 < η) (h1 : η < 1) (he0 : 0 ≤ e) (he : e ≤ η)
    {D : Input r (m + 1) → Fin r → ℝ} (hD : Loose m S c e D) :
    ∃ S' D', Schedule (m + 1) S' ∧ Delayed (m + 1) S' (1 - c • S' 1) D' ∧
      W2 (outputLaw (m + 1) S u D) (outputLaw (m + 1) S' u D') ≤
        ENNReal.ofReal √(η * (r * (6 + 8 * u ^ 2))) := by
  have hprob : IsProbabilityMeasure (white r (m + 1)) := inferInstance
  have hsf : SFinite (white r (m + 1)) := inferInstance
  set s := √(1 - η) with hs
  have hs2 : s ^ 2 = 1 - η := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : s ≤ 1 := by nlinarith
  have hsη : 1 - s ≤ η := by nlinarith
  set S' := shrink m η S with hS'
  have hSs : Schedule (m + 1) S' := shrink_schedule h0.le h1.le hS
  let lift : (Input r (m + 1) → Fin r → ℝ) → Input r (m + 1) → Fin r → ℝ :=
    fun G p => s • G (p.1, s⁻¹ • p.2)
  let P := (inputs (m + 1) S).prod (white r (m + 1))
  have hlaw : P.map (blend r m η) = inputs (m + 1) S' := blend_law h0.le h1.le hS
  have hbm := measurable_blend r m η
  have hle := fun j => before_le r (m + 1) j
  -- a lifted function of the information before the last step
  have hlift : ∀ G, Measurable[before r (m + 1) m] G → ∀ q, lift G (blend r m η q) = s • G q.1 := by
    intro G hG q
    simp only [lift]
    congr 1
    refine eq_of_before hG rfl fun i hi => ?_
    have h2 : i.1 ≠ m := by omega
    simp only [blend, Pi.smul_apply, if_neg h2, zero_smul, add_zero]
    rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hlm : ∀ j G, Measurable[before r (m + 1) j] G → Measurable[before r (m + 1) j] (lift G) := by
    intro j G hG
    have h2 : @Measurable _ _ (before r (m + 1) j) _
      (fun p : Input r (m + 1) => G (p.1, s⁻¹ • p.2)) := hG.comp (measurable_scale s⁻¹)
    exact h2.const_smul s
  have hmono : ∀ j ≤ m, ∀ G : Input r (m + 1) → Fin r → ℝ, Measurable[before r (m + 1) j] G →
      Measurable[before r (m + 1) m] G := by
    intro j hj G hG
    refine hG.mono ?_ le_rfl
    unfold before
    have h2 : (fun p : Input r (m + 1) => (p.1, fun i : {i : Fin (m + 1) // i.1 < j} => p.2 i)) =
        (fun q : unitInterval × ({i : Fin (m + 1) // i.1 < m} → Fin r → ℝ) =>
          (q.1, fun i : {i : Fin (m + 1) // i.1 < j} => q.2 ⟨i.1, i.2.trans_le hj⟩)) ∘
        fun p => (p.1, fun i : {i : Fin (m + 1) // i.1 < m} => p.2 i) := rfl
    rw [h2, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  have hfst : MeasurePreserving Prod.fst P (inputs (m + 1) S) := measurePreserving_fst
  have hsq : ∀ G, Measurable[before r (m + 1) m] G → MemLp G 2 (inputs (m + 1) S) →
      MemLp (lift G) 2 (inputs (m + 1) S') := by
    intro G hG hG2
    rw [← hlaw, memLp_map_measure_iff ((hlm m G hG).mono (hle m) le_rfl).aestronglyMeasurable
      hbm.aemeasurable]
    have h2 : lift G ∘ blend r m η = fun q => s • G q.1 := funext fun q => hlift G hG q
    rw [h2]
    exact (hG2.comp_measurePreserving hfst).const_smul s
  have hint : ∀ G, Measurable[before r (m + 1) m] G → ∀ a : Fin r → ℝ,
      ∫ p, (a ⬝ᵥ lift G p) ^ 2 ∂(inputs (m + 1) S') =
        (1 - η) * ∫ p, (a ⬝ᵥ G p) ^ 2 ∂(inputs (m + 1) S) := by
    intro G hG a
    have hGm : Measurable G := hG.mono (hle m) le_rfl
    have hLm : Measurable (lift G) := (hlm m G hG).mono (hle m) le_rfl
    rw [← hlaw, integral_map hbm.aemeasurable (Measurable.aestronglyMeasurable (by
      unfold dotProduct; fun_prop))]
    simp_rw [hlift G hG, dotProduct_smul, smul_eq_mul, mul_pow, hs2]
    rw [integral_const_mul]
    congr 1
    simpa using integral_fun_fst (μ := inputs (m + 1) S) (ν := white r (m + 1))
      (f := fun p => (a ⬝ᵥ G p) ^ 2)
  refine ⟨S', lift D, hSs, ⟨(hlm m D hD.meas).mono (hle m) le_rfl, hsq D hD.meas hD.sq, ?_, ?_⟩, ?_⟩
  · intro a
    rw [hint D hD.meas a]
    have h2 := hD.total a
    have h3 : S' 1 = if 1 ≤ m then (1 - η) • S 1 else 1 := rfl
    have h4 := Exposure.dot_self_nonneg a
    have h5 : a ⬝ᵥ (1 - c • S' 1) *ᵥ a = a ⬝ᵥ a - c * ((1 - η) * (a ⬝ᵥ S 1 *ᵥ a)) := by
      by_cases hm : 1 ≤ m
      · rw [h3, if_pos hm]
        simp [sub_mulVec, smul_mulVec, dotProduct_sub]
      · have : c = 0 := hmc (by omega)
        simp [this]
    rw [h5]
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h2
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - η)
    refine h6.trans ?_
    have h7 : (1 - η) * e ≤ η := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h7 h4]
  · intro j hj a
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · obtain ⟨G, hG, hG2, hGb⟩ := hD.delay j hj'
      have hGm := hmono j hj'.le G hG
      refine delay_of_predictor (hle j) (hsq D hD.meas hD.sq) (hsq G hGm hG2)
        (hlm j G hG).stronglyMeasurable a ?_
      have h2 := hint (fun p => D p - G p) (hD.meas.sub hGm) a
      have h3 : ∀ p, lift (fun p => D p - G p) p = lift D p - lift G p := fun p => by
        simp only [lift, smul_sub]
      simp_rw [h3] at h2
      rw [h2]
      have h4 := Exposure.dot_self_nonneg a
      have h5 : S' (j + 1) = (1 - η) • S (j + 1) := by
        rw [hS']; exact if_pos (by omega)
      have h6 := mul_le_mul_of_nonneg_left (hGb a) (by linarith : (0 : ℝ) ≤ 1 - η)
      refine h6.trans ?_
      rw [h5]
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h7 : (1 - η) * e ≤ η := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h7 h4]
    · refine delay_of_predictor (hle j) (hsq D hD.meas hD.sq) (hsq D hD.meas hD.sq)
        (hlm j D hD.meas).stronglyMeasurable a ?_
      have h5 : S' (j + 1) = 1 := by rw [hS']; exact if_neg (by omega)
      simp [h5]
  · have hDm : Measurable D := hD.meas.mono (hle m) le_rfl
    have hLm : Measurable (lift D) := (hlm m D hD.meas).mono (hle m) le_rfl
    have o1 : outputLaw (m + 1) S u D = P.map fun q => ∑ j, q.1.2 j + u • D q.1 := by
      have h2 : (fun q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ) =>
          ∑ j, q.1.2 j + u • D q.1) = (fun p => ∑ j, p.2 j + u • D p) ∘ Prod.fst := rfl
      rw [h2, ← Measure.map_map (by fun_prop) measurable_fst, hfst.map_eq, outputLaw]
    have o2 : outputLaw (m + 1) S' u (lift D) = P.map fun q =>
        ∑ j, (blend r m η q).2 j + u • lift D (blend r m η q) := by
      rw [outputLaw, ← hlaw, Measure.map_map (by fun_prop) hbm]; rfl
    rw [o1, o2]
    refine W2_map_le (by fun_prop) (by fun_prop) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity)]
    let T : Input r (m + 1) → Fin r → ℝ := fun p => ∑ j, p.2 j
    let last : Fin (m + 1) := Fin.last m
    have hdiff : ∀ q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ),
        (∑ j, q.1.2 j + u • D q.1) - (∑ j, (blend r m η q).2 j + u • lift D (blend r m η q)) =
          (1 - s) • (T q.1 + u • D q.1) + (-√η) • q.2 last := by
      intro q
      rw [hlift D hD.meas]
      have h2 : ∑ j, (blend r m η q).2 j = s • T q.1 + √η • q.2 last := by
        simp only [blend, Finset.sum_add_distrib, T, Finset.smul_sum]
        congr 1
        rw [Finset.sum_eq_single last]
        · simp [last]
        · intro b _ hb
          have : b.1 ≠ m := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      rw [h2]; module
    have hbound : ∀ q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ),
        ((1 - s) • (T q.1 + u • D q.1) + (-√η) • q.2 last) ⬝ᵥ
          ((1 - s) • (T q.1 + u • D q.1) + (-√η) • q.2 last) ≤
        4 * η * (T q.1 ⬝ᵥ T q.1) + 4 * η * u ^ 2 * (D q.1 ⬝ᵥ D q.1) +
          2 * η * (q.2 last ⬝ᵥ q.2 last) := by
      intro q
      refine (dot_add_le _ _).trans ?_
      have h2 := dot_add_le (T q.1) (u • D q.1)
      have h3 := Exposure.dot_self_nonneg (T q.1)
      have h4 := Exposure.dot_self_nonneg (D q.1)
      have h6 : (1 - s) ^ 2 ≤ η := by nlinarith
      have h7 : √η * √η = η := Real.mul_self_sqrt h0.le
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2 ⊢
      have h8 : 0 ≤ 2 * (T q.1 ⬝ᵥ T q.1) + 2 * (u * (u * (D q.1 ⬝ᵥ D q.1))) := by
        have : 0 ≤ u * u * (D q.1 ⬝ᵥ D q.1) := mul_nonneg (mul_self_nonneg u) h4
        linarith
      have h9 := (mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - s))).trans
        (mul_le_mul_of_nonneg_right h6 h8)
      have h10 : -√η * (-√η * (q.2 last ⬝ᵥ q.2 last)) = η * (q.2 last ⬝ᵥ q.2 last) := by
        rw [← mul_assoc, neg_mul_neg, h7]
      rw [h10]
      nlinarith [h9]
    have hTm : Measurable T := by unfold T; fun_prop
    have hT : MemLp T 2 (inputs (m + 1) S) := by
      have h2 := gauss_memLp (1 : Matrix (Fin r) (Fin r) ℝ)
      rw [← sum_inputs hS, memLp_map_measure_iff (by fun_prop) hTm.aemeasurable] at h2
      exact h2
    have hTi : ∫ p, T p ⬝ᵥ T p ∂(inputs (m + 1) S) = r := by
      have h2 := gauss_len (PosSemidef.one (n := Fin r) (R := ℝ))
      rw [← sum_inputs hS, integral_map hTm.aemeasurable (Continuous.aestronglyMeasurable (by
        unfold dotProduct; fun_prop))] at h2
      rw [h2]; simp
    have hDi : ∫ p, D p ⬝ᵥ D p ∂(inputs (m + 1) S) ≤ r * (1 + e) := by
      have hS1 : (S 1).PosSemidef := by
        have := hS.mono 0 (Nat.succ_pos m)
        simpa [hS.zero] using this
      exact integral_len_le hD.sq (hS1.smul hc0) hD.total
    have hw : MeasurePreserving (fun g : Fin (m + 1) → Fin r → ℝ => g last)
        (white r (m + 1)) (gauss 1) := measurePreserving_eval _ last
    have hWi : ∫ g, g last ⬝ᵥ g last ∂(white r (m + 1)) = r := by
      have h2 := gauss_len (PosSemidef.one (n := Fin r) (R := ℝ))
      rw [← hw.map_eq, integral_map hw.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by unfold dotProduct; fun_prop))] at h2
      rw [h2]; simp
    have hW : MemLp (fun g : Fin (m + 1) → Fin r → ℝ => g last) 2 (white r (m + 1)) :=
      (gauss_memLp 1).comp_measurePreserving hw
    have i1 : Integrable (fun q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ) =>
        4 * η * (T q.1 ⬝ᵥ T q.1)) P := ((integrable_len hT).comp_fst _).const_mul _
    have i2 : Integrable (fun q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ) =>
        4 * η * u ^ 2 * (D q.1 ⬝ᵥ D q.1)) P := ((integrable_len hD.sq).comp_fst _).const_mul _
    have i3 : Integrable (fun q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ) =>
        2 * η * (q.2 last ⬝ᵥ q.2 last)) P := ((integrable_len hW).comp_snd _).const_mul _
    simp_rw [hdiff]
    refine (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hbound q)).trans ?_
    have i4 : Integrable (fun q : Input r (m + 1) × (Fin (m + 1) → Fin r → ℝ) =>
        4 * η * (T q.1 ⬝ᵥ T q.1) + 4 * η * u ^ 2 * (D q.1 ⬝ᵥ D q.1) +
          2 * η * (q.2 last ⬝ᵥ q.2 last)) P := (i1.add i2).add i3
    rw [← ofReal_integral_eq_lintegral_ofReal i4 (Filter.Eventually.of_forall fun q => ?_)]
    · refine ENNReal.ofReal_le_ofReal ?_
      have e1 := integral_add (i1.add i2) i3
      have e2 := integral_add i1 i2
      simp only [Pi.add_apply] at e1 e2
      rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
      have f1 := integral_fun_fst (μ := inputs (m + 1) S) (ν := white r (m + 1))
        (f := fun p => T p ⬝ᵥ T p)
      have f2 := integral_fun_fst (μ := inputs (m + 1) S) (ν := white r (m + 1))
        (f := fun p => D p ⬝ᵥ D p)
      have f3 := integral_fun_snd (μ := inputs (m + 1) S) (ν := white r (m + 1))
        (f := fun g => g last ⬝ᵥ g last)
      simp only [probReal_univ, one_smul] at f1 f2 f3
      rw [f1, f2, f3, hTi, hWi]
      have h2 : ∫ p, D p ⬝ᵥ D p ∂(inputs (m + 1) S) ≤ r * 2 :=
        hDi.trans (by gcongr; linarith)
      have h3 : 0 ≤ 4 * η * u ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    · have h3 := Exposure.dot_self_nonneg (T q.1)
      have h4 := Exposure.dot_self_nonneg (D q.1)
      have h5 := Exposure.dot_self_nonneg (q.2 last)
      simp only [Pi.zero_apply]
      positivity

end Access

#print axioms Access.tighten
