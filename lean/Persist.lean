import Good

/-! What an adaptive transcript has revealed stays fixed: later known parts of the matrix, and
the completed matrix, agree with an earlier known part on everything requested before. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A matrix agreeing with a state on its known left and right directions. -/
def Fits (s : State ι κ) (M : Matrix ι κ ℝ) : Prop :=
  M * s.2.1 = s.2.2 * s.2.1 ∧ s.1 * M = s.1 * s.2.2

lemma Fits.right {s : State ι κ} {M : Matrix ι κ ℝ} (h : Fits s M) {v : κ → ℝ}
    (hv : s.2.1 *ᵥ v = v) : M *ᵥ v = s.2.2 *ᵥ v := by
  rw [← hv, mulVec_mulVec, mulVec_mulVec, h.1]

lemma Fits.left {s : State ι κ} (hs : Valid s) {M : Matrix ι κ ℝ} (h : Fits s M) {b : ι → ℝ}
    (hb : s.1 *ᵥ b = b) : Mᵀ *ᵥ b = s.2.2ᵀ *ᵥ b := by
  have h1 := congrArg transpose h.2
  rw [transpose_mul, transpose_mul, hs.symA] at h1
  rw [← hb, mulVec_mulVec, mulVec_mulVec, h1]

section path
variable (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ))

lemma gram_mulVec {κ : Type*} [Fintype κ] {v : ℕ → κ → ℝ} (h : Frame0 v) {l k : ℕ} (hl : l < k) :
    (∑ i ∈ Finset.range k, vecMulVec (v i) (v i)) *ᵥ v l = v l := by
  rw [sum_mulVec, Finset.sum_eq_single l]
  · rw [vecMulVec_mulVec, op_smul_eq_smul, (h.unit l).smul_self]
  · intro i _ hi
    rw [vecMulVec_mulVec, h.orth l i hi]; simp
  · exact fun h1 => absurd (Finset.mem_range.2 hl) h1

lemma C_rgt {l k : ℕ} (hl : l < k) : (sim q ξ k).2.1 *ᵥ rgt q ξ l = rgt q ξ l := by
  rw [sim_C]; exact gram_mulVec (frame_rgt q ξ) hl

lemma A_lft {l k : ℕ} (hl : l < k) : (sim q ξ k).1 *ᵥ lft q ξ l = lft q ξ l := by
  rw [sim_A]; exact gram_mulVec (frame_lft q ξ) hl

lemma C_mul {l k : ℕ} (h : l ≤ k) :
    (sim q ξ k).2.1 * (sim q ξ l).2.1 = (sim q ξ l).2.1 := by
  rw [sim_C q ξ l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_vecMulVec, C_rgt q ξ ((Finset.mem_range.1 hi).trans_le h)]

lemma A_mul {l k : ℕ} (h : l ≤ k) : (sim q ξ k).1 * (sim q ξ l).1 = (sim q ξ l).1 := by
  rw [sim_A q ξ l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_vecMulVec, A_lft q ξ ((Finset.mem_range.1 hi).trans_le h)]

lemma A_mul' {l k : ℕ} (h : l ≤ k) : (sim q ξ l).1 * (sim q ξ k).1 = (sim q ξ l).1 := by
  have h1 := congrArg transpose (A_mul q ξ h)
  rwa [transpose_mul, (valid_sim q ξ l).symA, (valid_sim q ξ k).symA] at h1

lemma K_rgt {l k : ℕ} (hl : l < k) :
    (sim q ξ k).2.2 *ᵥ rgt q ξ l = (rgt q ξ l ⬝ᵥ rgt q ξ l) • img q ξ l := by
  rw [sim_K, sum_mulVec, Finset.sum_eq_single l]
  · rw [vecMulVec_mulVec, op_smul_eq_smul]
  · intro i _ hi
    rw [vecMulVec_mulVec, rgt_orthogonal q ξ hi]; simp
  · exact fun h1 => absurd (Finset.mem_range.2 hl) h1

/-- Images found later are orthogonal to the left directions known before. -/
lemma lft_img {l k : ℕ} (h : l ≤ k) : lft q ξ l ⬝ᵥ img q ξ k = (rgt q ξ k ⬝ᵥ rgt q ξ k) *
    (len q ξ k * (lft q ξ l ⬝ᵥ lft q ξ k)) := by
  rw [img_eq, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_sum,
    Finset.sum_eq_single l]
  · rw [dotProduct_smul]
    simp only [smul_eq_mul]
    rcases lft_unit q ξ l with h1 | h1
    · simp [h1]
    · rw [h1]; ring
  · intro i _ hi
    rw [dotProduct_smul, lft_orthogonal q ξ hi.symm, smul_zero]
  · exact fun h1 => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) h1

lemma A_img {l k : ℕ} (h : l ≤ k) : (sim q ξ l).1 *ᵥ img q ξ k = 0 := by
  rw [sim_A, sum_mulVec]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 : i < k := (Finset.mem_range.1 hi).trans_le h
  rw [vecMulVec_mulVec, lft_img q ξ h1.le, lft_orthogonal q ξ h1.ne]
  simp

/-- Later known parts agree with an earlier state. -/
lemma fits_sim {l k : ℕ} (h : l ≤ k) : Fits (sim q ξ l) (sim q ξ k).2.2 := by
  constructor
  · rw [sim_C q ξ l, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [mul_vecMulVec, mul_vecMulVec, K_rgt q ξ hi', K_rgt q ξ (hi'.trans_le h)]
  · rw [sim_K q ξ k, sim_K q ξ l, ← Finset.sum_range_add_sum_Ico _ h, Matrix.mul_add]
    conv_rhs => rw [← add_zero ((sim q ξ l).1 * _)]
    congr 1
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_vecMulVec, A_img q ξ (Finset.mem_Ico.1 hi).1, zero_vecMulVec]

/-- The completed matrix agrees with every state. -/
lemma fits_fill {l k : ℕ} (h : l ≤ k) (X : Matrix ι κ ℝ) :
    Fits (sim q ξ l) (fill (sim q ξ k) X) := by
  obtain ⟨h1, h2⟩ := fits_sim q ξ h
  constructor
  · have h3 : (1 - (sim q ξ k).2.1) * (sim q ξ l).2.1 = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, C_mul q ξ h, sub_self]
    rw [fill, Matrix.add_mul, h1, Matrix.mul_assoc _ _ (sim q ξ l).2.1, h3, Matrix.mul_zero,
      add_zero]
  · have h3 : (sim q ξ l).1 * (1 - (sim q ξ k).1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, A_mul' q ξ h, sub_self]
    rw [fill, Matrix.mul_add, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]

/-- A forward request lies in the known right span afterwards. -/
lemma asked_right {l k : ℕ} (hl : l < k) (hb : (q l).back = false) :
    (sim q ξ k).2.1 *ᵥ (q l).x (sim q ξ l) = (q l).x (sim q ξ l) := by
  set x := (q l).x (sim q ξ l) with hx
  have h1 : rgt q ξ l = nrm ((1 - (sim q ξ l).2.1) *ᵥ x) := by
    simp [rgt, Query.dir, Query.right, hb, hx]
  set z := (1 - (sim q ξ l).2.1) *ᵥ x with hz
  have h2 : x = (sim q ξ l).2.1 *ᵥ x + √(z ⬝ᵥ z) • rgt q ξ l := by
    rw [h1, nrm_scale, hz, sub_mulVec, one_mulVec, add_sub_cancel]
  conv_lhs => rw [h2]
  rw [mulVec_add, mulVec_smul, C_rgt q ξ hl, mulVec_mulVec, C_mul q ξ hl.le, ← h2]

/-- A backward request lies in the known left span afterwards. -/
lemma asked_left {l k : ℕ} (hl : l < k) (hb : (q l).back = true) :
    (sim q ξ k).1 *ᵥ (q l).y (sim q ξ l) = (q l).y (sim q ξ l) := by
  set y := (q l).y (sim q ξ l) with hy
  have h1 : lft q ξ l = nrm ((1 - (sim q ξ l).1) *ᵥ y) := by
    simp [lft, Query.left, hb, hy]
  set z := (1 - (sim q ξ l).1) *ᵥ y with hz
  have h2 : y = (sim q ξ l).1 *ᵥ y + √(z ⬝ᵥ z) • lft q ξ l := by
    rw [h1, nrm_scale, hz, sub_mulVec, one_mulVec, add_sub_cancel]
  conv_lhs => rw [h2]
  rw [mulVec_add, mulVec_smul, A_lft q ξ hl, mulVec_mulVec, A_mul q ξ hl.le, ← h2]

end path

end Access.Exposure

#print axioms Access.Exposure.fits_fill
