import Cells
import Trials

/-! The rows of the output of a good transcript, cut into consecutive blocks of requests,
satisfy all finite conditions on row laws. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

/-- The uniform law on `n` rows. -/
noncomputable def unif (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

lemma unif_prob {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (unif n) := by
  refine ⟨?_⟩
  rw [unif, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

lemma integral_unif {n : ℕ} (F : Fin n → ℝ) :
    ∫ i, F i ∂(unif n) = (n : ℝ)⁻¹ * ∑ i, F i := by
  rw [unif, integral_smul_measure, integral_count]
  simp

/-- The law of a uniformly chosen row. -/
noncomputable def rowLaw {n r : ℕ} (Y : Matrix (Fin n) (Fin r) ℝ) : Measure (Fin r → ℝ) :=
  (unif n).map fun i => Y i

lemma rowLaw_prob {n r : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin r) ℝ) :
    IsProbabilityMeasure (rowLaw Y) := by
  have := unif_prob hn
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

section blocks
variable {E : Type*} [AddCommMonoid E] {J : ℕ} {p : ℕ → ℕ}

/-- Consecutive blocks before `j` make up an initial segment. -/
lemma blocks_lt (hm : Monotone p) (h0 : p 0 = 0) (F : ℕ → E) {j : ℕ} (hj : j ≤ J) :
    ∑ i : Fin J, (if i.1 < j then ∑ k ∈ Finset.Ico (p i) (p (i + 1)), F k else 0) =
      ∑ k ∈ Finset.range (p j), F k := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if i < j then ∑ k ∈ Finset.Ico (p i) (p (i + 1)), F k else 0) J,
    ← Finset.sum_filter]
  have h1 : (Finset.range J).filter (· < j) = Finset.range j := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h1]
  clear h1 hj
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hm (Nat.le_succ j))]

lemma blocks_all (hm : Monotone p) (h0 : p 0 = 0) (F : ℕ → E) :
    ∑ i : Fin J, ∑ k ∈ Finset.Ico (p i) (p (i + 1)), F k = ∑ k ∈ Finset.range (p J), F k := by
  rw [← blocks_lt hm h0 F le_rfl]
  exact Finset.sum_congr rfl fun i _ => by rw [if_pos i.2]

/-- Consecutive blocks after `i` make up a final segment. -/
lemma blocks_gt (hm : Monotone p) (F : ℕ → E) {i : ℕ} (hi : i < J) :
    ∑ j : Fin J, (if i < j.1 then ∑ k ∈ Finset.Ico (p j) (p (j + 1)), F k else 0) =
      ∑ k ∈ Finset.Ico (p (i + 1)) (p J), F k := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if i < j then ∑ k ∈ Finset.Ico (p j) (p (j + 1)), F k else 0) J,
    ← Finset.sum_filter]
  have h1 : (Finset.range J).filter (i < ·) = Finset.Ico (i + 1) J := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1]
  clear h1
  induction J, hi using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [Finset.sum_Ico_succ_top hJ, ih, Finset.sum_Ico_consecutive _ (hm hJ) (hm (Nat.le_succ J))]

variable {r : ℕ}

/-- The coefficient of a request when each block has its own test vector. -/
def coef (p : ℕ → ℕ) (s : Fin J → Fin r → ℝ) (b : ℕ → Fin r → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin J, if p i ≤ k ∧ k < p (i + 1) then s i ⬝ᵥ b k else 0

lemma coef_eq (hm : Monotone p) (s : Fin J → Fin r → ℝ) (b : ℕ → Fin r → ℝ) {k : ℕ} {i : Fin J}
    (hk : k ∈ Finset.Ico (p i) (p (i + 1))) : coef p s b k = s i ⬝ᵥ b k := by
  rw [Finset.mem_Ico] at hk
  rw [coef, Finset.sum_eq_single i, if_pos hk]
  · intro j _ hj
    refine if_neg fun h => ?_
    rcases lt_or_gt_of_ne (fun h : j.1 = i.1 => hj (Fin.ext h)) with h1 | h1
    · have := hm (Nat.succ_le_of_lt h1)
      simp only [Nat.succ_eq_add_one] at this
      omega
    · have := hm (Nat.succ_le_of_lt h1)
      simp only [Nat.succ_eq_add_one] at this
      omega
  · simp

/-- A test of the blocks before `j` is a linear statistic of the requests in them. -/
lemma dot_blocks (hm : Monotone p) (h0 : p 0 = 0) (s : Fin J → Fin r → ℝ) (b : ℕ → Fin r → ℝ)
    (f : ℕ → ℝ) {j : ℕ} (hj : j ≤ J) :
    ∑ i, s i ⬝ᵥ cut j (fun i : Fin J => ∑ k ∈ Finset.Ico (p i) (p (i + 1)), f k • b k) i =
      ∑ k ∈ Finset.range (p j), coef p s b k * f k := by
  rw [← blocks_lt hm h0 _ hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1 < j
  · simp only [cut, hi, if_true]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [coef_eq hm s b hk, dotProduct_smul, smul_eq_mul, mul_comm]
  · simp [cut, hi]

variable {N : ℕ} {b : ℕ → Fin r → ℝ}

/-- Quadratic form of a partial Gram matrix. -/
lemma quad_gram (K : Finset ℕ) (b : ℕ → Fin r → ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ (∑ k ∈ K, vecMulVec (b k) (b k)) *ᵥ a = ∑ k ∈ K, (a ⬝ᵥ b k) ^ 2 := by
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm (b k) a, sq]

lemma gram_full (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (a : Fin r → ℝ) :
    ∑ k ∈ Finset.range N, (a ⬝ᵥ b k) ^ 2 = a ⬝ᵥ a := by
  rw [← quad_gram, hb, one_mulVec]

lemma gram_entry (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (l : Fin r) :
    ∑ k ∈ Finset.range N, b k l ^ 2 = 1 := by
  have h := gram_full hb (Pi.single l 1)
  simpa using h

/-- The coefficients of a test have total square at most that of the test vectors. -/
lemma coef_sq (hm : Monotone p) (h0 : p 0 = 0) (hJ : p J = N)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (s : Fin J → Fin r → ℝ) :
    ∑ k ∈ Finset.range N, coef p s b k ^ 2 ≤ ∑ i, s i ⬝ᵥ s i := by
  rw [← hJ, ← blocks_all hm h0]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← gram_full hb (s i)]
  calc ∑ k ∈ Finset.Ico (p i) (p (i + 1)), coef p s b k ^ 2 =
        ∑ k ∈ Finset.Ico (p i) (p (i + 1)), (s i ⬝ᵥ b k) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [coef_eq hm s b hk]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
        rw [Finset.mem_Ico] at hk
        have := hm (Nat.succ_le_of_lt i.2)
        simp only [Nat.succ_eq_add_one] at this
        exact Finset.mem_range.2 (by omega)

/-- Partial Gram matrices along increasing cuts form a schedule. -/
lemma gram_schedule (hm : Monotone p) (h0 : p 0 = 0) (hJ : p J = N)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) :
    Schedule J fun j => ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k) := by
  refine ⟨by simp [h0], by simp only [hJ, hb], fun j _ => ?_⟩
  have h1 : ∑ k ∈ Finset.range (p (j + 1)), vecMulVec (b k) (b k) -
      ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k) =
      ∑ k ∈ Finset.Ico (p j) (p (j + 1)), vecMulVec (b k) (b k) := by
    rw [Finset.sum_Ico_eq_sub _ (hm (Nat.le_succ j))]
  rw [h1]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_vecMulVec]
  · have h2 := quad_gram (Finset.Ico (p j) (p (j + 1))) b a
    simp only [star_trivial]
    rw [h2]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end blocks

end Access

#print axioms Access.gram_schedule
