import Decompose

/-! From a delayed displacement to a frame: the decomposition step of the attainability
argument. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

namespace Access

open Exposure

lemma sum_dite_range {r w : ℕ} (h : r ≤ w) (φ : Fin r → ℝ) :
    ∑ k ∈ Finset.range w, (if h : k < r then φ ⟨k, h⟩ else 0) = ∑ e, φ e := by
  rw [← Finset.sum_subset (Finset.range_mono h) fun k _ hk =>
    dif_neg fun h' => hk (Finset.mem_range.2 h'), Finset.sum_range]
  exact Finset.sum_congr rfl fun e _ => dif_pos e.2

lemma zero_outer {r : ℕ} : vecMulVec (0 : Fin r → ℝ) (0 : Fin r → ℝ) = 0 := by
  ext; simp [vecMulVec_apply]

/-- A linear form given by a row. -/
noncomputable def form {r : ℕ} (b : Fin r → ℝ) : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ where
  toFun x := x.ofLp ⬝ᵥ b
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

/-- Rows in consecutive blocks of a common width. -/
lemma block_rows {r m w W : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule (m + 1) S)
    (hW : W ≤ w) (hw : 0 < w) {R : ℕ → ℕ → Fin r → ℝ} (h0 : ∀ j i, W ≤ i → R j i = 0)
    (hR : ∀ j ≤ m, ∑ i ∈ Finset.range W, vecMulVec (R j i) (R j i) = S (j + 1) - S j) :
    (∀ j ≤ m, ∑ i ∈ Finset.Ico (j * w) ((j + 1) * w),
      vecMulVec (R (i / w) (i % w)) (R (i / w) (i % w)) = S (j + 1) - S j) ∧
    ∀ j ≤ m + 1, ∑ i ∈ Finset.range (j * w),
      vecMulVec (R (i / w) (i % w)) (R (i / w) (i % w)) = S j := by
  have h1 : ∀ j ≤ m, ∑ i ∈ Finset.Ico (j * w) ((j + 1) * w),
      vecMulVec (R (i / w) (i % w)) (R (i / w) (i % w)) = S (j + 1) - S j := by
    intro j hj
    rw [Finset.sum_Ico_eq_sum_range, Nat.succ_mul, Nat.add_sub_cancel_left, ← hR j hj]
    have h2 : ∀ a ∈ Finset.range w, vecMulVec (R ((j * w + a) / w) ((j * w + a) % w))
        (R ((j * w + a) / w) ((j * w + a) % w)) = vecMulVec (R j a) (R j a) := by
      intro a ha
      have ha' := Finset.mem_range.1 ha
      rw [mul_comm j w, Nat.mul_add_div hw, Nat.div_eq_of_lt ha', add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ha']
    rw [Finset.sum_congr rfl h2]
    refine (Finset.sum_subset (Finset.range_mono hW) fun i _ hi => ?_).symm
    rw [h0 j i (not_lt.1 fun h => hi (Finset.mem_range.2 h)), zero_outer]
  refine ⟨h1, fun j => ?_⟩
  induction j with
  | zero => intro _; simp [hS.zero]
  | succ j ih =>
    intro hj
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right w (Nat.le_succ j)),
      ih (by omega), h1 j (by omega)]
    abel

/-- Partial sums of squared rows are quadratic forms of the schedule. -/
lemma form_sq {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} {L : ℕ → Fin r → ℝ}
    (hL : ∀ j ≤ m + 1, ∑ i ∈ Finset.range (j * w), vecMulVec (L i) (L i) = S j) :
    ∀ j ≤ m, ∀ x : EuclideanSpace ℝ (Fin r),
      ∑ k ∈ Finset.range (j * w), (form (L (w + k)) x) ^ 2 =
        x.ofLp ⬝ᵥ (S (j + 1) - S 1) *ᵥ x.ofLp := by
  have hl : ∀ t (x : EuclideanSpace ℝ (Fin r)), ∑ k ∈ Finset.range t, (form (L (w + k)) x) ^ 2 =
      x.ofLp ⬝ᵥ (∑ i ∈ Finset.Ico w (w + t), vecMulVec (L i) (L i)) *ᵥ x.ofLp := by
    intro t x
    rw [quad_gram, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rfl
  intro j hj x
  have h1 := hL 1 (by omega)
  rw [one_mul] at h1
  rw [hl, Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _), h1,
    show w + j * w = (j + 1) * w by ring, hL (j + 1) (by omega)]

/-- The unpredictable part of a displacement is at most the part of the rows still to come. -/
lemma delay_rows {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {D : Input r (m + 1) → Fin r → ℝ} (hS : Schedule (m + 1) S)
    (hD : Delayed (m + 1) S (1 - S 1) D) {L : ℕ → Fin r → ℝ}
    (hL : ∀ j ≤ m + 1, ∑ i ∈ Finset.range (j * w), vecMulVec (L i) (L i) = S j) {i j : ℕ}
    (hj2 : j ≤ m) (hj3 : i + 1 ≤ j * w) (x : EuclideanSpace ℝ (Fin r)) :
    ∫ p, (x.ofLp ⬝ᵥ (D p - ((inputs (m + 1) S)[D | before r (m + 1) j]) p)) ^ 2
      ∂(inputs (m + 1) S) ≤ (∑ k ∈ Finset.range (m * w), (form (L (w + k)) x) ^ 2) -
        ∑ k ∈ Finset.range (i + 1), (form (L (w + k)) x) ^ 2 := by
  have h3 : ∑ k ∈ Finset.range (i + 1), (form (L (w + k)) x) ^ 2 ≤
      x.ofLp ⬝ᵥ (S (j + 1) - S 1) *ᵥ x.ofLp := by
    rw [← form_sq hL j hj2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj3)
      fun _ _ _ => sq_nonneg _
  refine (hD.delay j (Nat.lt_succ_of_le hj2) x.ofLp).trans ?_
  rw [form_sq hL m le_rfl, hS.one]
  simp only [sub_mulVec, dotProduct_sub] at h3 ⊢
  linarith

/-- The conditional expectation controls the distance to the available functions. -/
lemma residual_le {r : ℕ} {Ω : Type*} {m0 m1 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P)
    [(lpMeas ℝ ℝ m0 2 P).HasOrthogonalProjection] (x : EuclideanSpace ℝ (Fin r)) :
    ‖lift hD x - (lpMeas ℝ ℝ m0 2 P).starProjection (lift hD x)‖ ^ 2 ≤
      ∫ p, (x.ofLp ⬝ᵥ (D p - (P[D | m0]) p)) ^ 2 ∂P := by
  have hG : MemLp (fun p => x.ofLp ⬝ᵥ (P[D | m0]) p) 2 P :=
    memLp_dotProduct (hD.condExp (by norm_num)) x.ofLp
  have hGm : StronglyMeasurable[m0] fun p => x.ofLp ⬝ᵥ (P[D | m0]) p := by
    have hc : Continuous fun y : Fin r → ℝ => x.ofLp ⬝ᵥ y := by fun_prop
    exact hc.comp_stronglyMeasurable stronglyMeasurable_condExp
  have hgA : hG.toLp _ ∈ lpMeas ℝ ℝ m0 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.2 ⟨_, hGm, hG.coeFn_toLp⟩
  have h1 : ‖lift hD x - (lpMeas ℝ ℝ m0 2 P).starProjection (lift hD x)‖ ≤
      ‖lift hD x - hG.toLp _‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
      (⟨_, hgA⟩ : lpMeas ℝ ℝ m0 2 P)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  have hx : MemLp (fun p => x.ofLp ⬝ᵥ D p) 2 P := memLp_dotProduct hD x.ofLp
  have e : lift hD x - hG.toLp _ = (hx.sub hG).toLp _ := (MemLp.toLp_sub hx hG).symm
  rw [e, norm_toLp_sq]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply, dotProduct_sub]

/-- The delayed representation of a displacement for any growing information. -/
theorem represent_rows {r : ℕ} {Ω : Type} [m0 : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω} (hle : ∀ i, F i ≤ m0) (hmono : Monotone F)
    (space : ¬FiniteDimensional ℝ (lpMeas ℝ ℝ (F 0) 2 P)) {D : Ω → Fin r → ℝ}
    (hD : MemLp D 2 P) {b : ℕ → Fin r → ℝ} {n : ℕ}
    (total : ∀ x : EuclideanSpace ℝ (Fin r), ∫ p, (x.ofLp ⬝ᵥ D p) ^ 2 ∂P ≤
      ∑ k ∈ Finset.range n, (form (b k) x) ^ 2)
    (delay : ∀ i < n, ∀ x : EuclideanSpace ℝ (Fin r),
      ∫ p, (x.ofLp ⬝ᵥ (D p - (P[D | F i]) p)) ^ 2 ∂P ≤
        (∑ k ∈ Finset.range n, (form (b k) x) ^ 2) -
          ∑ k ∈ Finset.range (i + 1), (form (b k) x) ^ 2) :
    ∃ (a : ℕ → Lp ℝ 2 P) (f : ℕ → Design.Extra r),
      (∀ i < n, a i ∈ lpMeas ℝ ℝ (F i) 2 P) ∧
      (∀ i < n, ∀ j < n, ⟪a i, a j⟫_ℝ + ⟪f i, f j⟫_ℝ = if i = j then 1 else 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin r), lift hD x = ∑ i ∈ Finset.range n, (form (b i) x) • a i := by
  have hproj : ∀ i, (lpMeas ℝ ℝ (F i) 2 P).HasOrthogonalProjection := fun i => by
    have : Fact (F i ≤ m0) := ⟨hle i⟩
    infer_instance
  have mon : Monotone fun i => lpMeas ℝ ℝ (F i) 2 P := by
    intro i j h x hx
    exact mem_lpMeas_iff_aestronglyMeasurable.2
      (AEStronglyMeasurable.mono (hmono h) (mem_lpMeas_iff_aestronglyMeasurable.1 hx))
  exact Design.realize_le (D := lift hD) (l := fun k => form (b k)) finrank_euclideanSpace_fin mon
    space (fun x => (norm_toLp_sq (memLp_dotProduct hD x.ofLp)).trans_le (total x))
    fun i hi x => (residual_le hD x).trans (delay i hi x)

/-- The delayed representation of a displacement in terms of the rows of a schedule. -/
theorem delayed_rows {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {D : Input r (m + 1) → Fin r → ℝ} (hS : Schedule (m + 1) S)
    (hD : Delayed (m + 1) S (1 - S 1) D) (hw : 0 < w) {L : ℕ → Fin r → ℝ}
    (hL : ∀ j ≤ m + 1, ∑ i ∈ Finset.range (j * w), vecMulVec (L i) (L i) = S j) :
    ∃ (a : ℕ → Lp ℝ 2 (inputs (m + 1) S)) (f : ℕ → Design.Extra r),
      (∀ i < m * w, a i ∈ lpMeas ℝ ℝ (before r (m + 1) ((w + i) / w)) 2 (inputs (m + 1) S)) ∧
      (∀ i < m * w, ∀ j < m * w, ⟪a i, a j⟫_ℝ + ⟪f i, f j⟫_ℝ = if i = j then 1 else 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin r),
        lift hD.sq x = ∑ i ∈ Finset.range (m * w), (form (L (w + i)) x) • a i := by
  have hle : ∀ i, before r (m + 1) ((w + i) / w) ≤
      (inferInstance : MeasurableSpace (Input r (m + 1))) := fun i => before_le _ _ _
  have hmono : Monotone fun i => before r (m + 1) ((w + i) / w) := fun i j h =>
    before_mono r (m + 1) (Nat.div_le_div_right (Nat.add_le_add_left h w))
  obtain ⟨s, hs1, hs2, hs3⟩ := seed_events r (m + 1) S
  have space := Design.seed (μ := inputs (m + 1) S)
    (F := fun i => before r (m + 1) ((w + i) / w)) (hle 0) (s := s)
    (fun j => before_mono r (m + 1) (Nat.zero_le _) _ (hs1 j)) hs2 hs3
  refine represent_rows (F := fun i => before r (m + 1) ((w + i) / w)) hle hmono space hD.sq
    (b := fun k => L (w + k)) (fun x => ?_) fun i hi x => ?_
  · rw [form_sq hL m le_rfl, hS.one]
    exact hD.total _
  · obtain ⟨j, hj⟩ : ∃ j, j = (w + i) / w := ⟨_, rfl⟩
    have hj2 : j ≤ m := by
      rw [hj]
      refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw).2 ?_)
      rw [Nat.succ_mul]; omega
    have hj3 : i + 1 ≤ j * w := by
      have h1 := Nat.lt_div_mul_add (a := w + i) hw
      rw [← hj] at h1
      omega
    rw [← hj]
    exact delay_rows hS hD hL hj2 hj3 x

end Access

#print axioms Access.delayed_rows
