import Shade

/-! Pointwise comparison of the first coordinates of a matrix at two nodes. -/

open Matrix

namespace Access.Grove

variable {d r : ℕ}

/-- Keep the first `L` coordinates. -/
def keep (L : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun i => if i.1 < L then x i else 0

lemma keep_dot (L : ℕ) (x y : Fin d → ℝ) : keep L x ⬝ᵥ keep L y = keep L x ⬝ᵥ y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold keep; split_ifs <;> simp

lemma keep_symm (L : ℕ) (x y : Fin d → ℝ) : keep L x ⬝ᵥ y = x ⬝ᵥ keep L y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold keep; split_ifs <;> simp

lemma keep_add_cut (L : ℕ) (x : Fin d → ℝ) : keep L x + cut L x = x := by
  funext i; simp only [Pi.add_apply, keep, cut]; split_ifs <;> simp

lemma cut_dot (L : ℕ) (x y : Fin d → ℝ) : cut L x ⬝ᵥ cut L y = cut L x ⬝ᵥ y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut; split_ifs <;> simp

lemma cut_symm (L : ℕ) (x y : Fin d → ℝ) : cut L x ⬝ᵥ y = x ⬝ᵥ cut L y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut; split_ifs <;> simp

lemma len_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma keep_sum (L : ℕ) (x : Fin d → ℝ) : keep L x ⬝ᵥ keep L x = ∑ i with i.1 < L, x i ^ 2 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold keep; split_ifs <;> simp [sq]

lemma keep_mono {L M : ℕ} (h : L ≤ M) (x : Fin d → ℝ) :
    keep L x ⬝ᵥ keep L x ≤ keep M x ⬝ᵥ keep M x := by
  rw [keep_sum, keep_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    fun i _ _ => sq_nonneg _

lemma keep_le (L : ℕ) (x : Fin d → ℝ) : keep L x ⬝ᵥ keep L x ≤ x ⬝ᵥ x := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold keep; split_ifs
  · exact le_rfl
  · simpa using mul_self_nonneg (x i)

/-- Coordinates in the middle change an overlap by at most their energy. -/
lemma keep_diff {L M : ℕ} (h : L ≤ M) (x y : Fin d → ℝ) :
    |keep M x ⬝ᵥ keep M y - keep L x ⬝ᵥ keep L y| ≤
      ((keep M x ⬝ᵥ keep M x - keep L x ⬝ᵥ keep L x) +
        (keep M y ⬝ᵥ keep M y - keep L y ⬝ᵥ keep L y)) / 2 := by
  unfold dotProduct
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold keep
  split_ifs with h1 h2 h2
  · simp
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x i - y i), sq_nonneg (x i + y i)]
  · omega
  · simp

lemma dot_mulVec_turned {O : Fin d → Fin d → ℝ} (h : Matrix.of O * (Matrix.of O)ᵀ = 1)
    (v : Fin d → ℝ) : Matrix.of O *ᵥ turned O v = v := by
  rw [turned, mulVec_mulVec, h, one_mulVec]

lemma turned_mulVec {O : Fin d → Fin d → ℝ} (h : (Matrix.of O)ᵀ * Matrix.of O = 1)
    (x : Fin d → ℝ) : turned O (Matrix.of O *ᵥ x) = x := by
  rw [turned, mulVec_mulVec, h, one_mulVec]

lemma mulVec_len {O : Fin d → Fin d → ℝ} (h : (Matrix.of O)ᵀ * Matrix.of O = 1)
    (x : Fin d → ℝ) : (Matrix.of O *ᵥ x) ⬝ᵥ (Matrix.of O *ᵥ x) = x ⬝ᵥ x := by
  rw [dot_turned, turned_mulVec h]

lemma axis_dot (O : Fin d → Fin d → ℝ) (i : Fin d) (v : Fin d → ℝ) :
    axis O i ⬝ᵥ v = turned O v i := rfl

/-- The part of a vector in the first `M` directions. -/
def within (O : Fin d → Fin d → ℝ) (M : ℕ) (v : Fin d → ℝ) : Fin d → ℝ :=
  Matrix.of O *ᵥ keep M (turned O v)

lemma within_add_outer {O : Fin d → Fin d → ℝ} (h : Matrix.of O * (Matrix.of O)ᵀ = 1) (M : ℕ)
    (v : Fin d → ℝ) : within O M v + outer O M v = v := by
  rw [within, outer, ← mulVec_add, keep_add_cut, dot_mulVec_turned h]

lemma within_symm (O : Fin d → Fin d → ℝ) (M : ℕ) (u v : Fin d → ℝ) :
    within O M u ⬝ᵥ v = u ⬝ᵥ within O M v := by
  rw [within, dot_turned, keep_symm, dotProduct_comm, ← dot_turned, dotProduct_comm]
  rfl

lemma outer_symm (O : Fin d → Fin d → ℝ) (M : ℕ) (u v : Fin d → ℝ) :
    outer O M u ⬝ᵥ v = u ⬝ᵥ outer O M v := by
  rw [outer, dot_turned, cut_symm, dotProduct_comm, ← dot_turned, dotProduct_comm]
  rfl

lemma outer_dot (O : Fin d → Fin d → ℝ) (M : ℕ) (u v : Fin d → ℝ) :
    outer O M u ⬝ᵥ v = cut M (turned O u) ⬝ᵥ cut M (turned O v) := by
  rw [outer, dot_turned, cut_dot]

lemma add_sq_le {e : ℝ} (he : 0 < e) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + e) * a ^ 2 + (1 + 1 / e) * b ^ 2 := by
  have h1 : 0 ≤ e * (a - b / e) ^ 2 := by positivity
  have h2 : e * (a - b / e) ^ 2 = e * a ^ 2 - 2 * a * b + 1 / e * b ^ 2 := by
    field_simp
    ring
  nlinarith

/-- The first coordinates at one node are controlled by those at another and by the leak. -/
lemma keep_compare {O O' : Fin d → Fin d → ℝ} (h1 : (Matrix.of O)ᵀ * Matrix.of O = 1)
    (h2 : Matrix.of O * (Matrix.of O)ᵀ = 1) (h3 : Matrix.of O' * (Matrix.of O')ᵀ = 1)
    {e : ℝ} (he : 0 < e) (L M : ℕ) (u : Fin d → ℝ) :
    keep L (turned O' u) ⬝ᵥ keep L (turned O' u) ≤
      (1 + e) * (keep M (turned O u) ⬝ᵥ keep M (turned O u)) +
        (1 + 1 / e) * ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ u) ^ 2 := by
  rw [keep_sum]
  have h4 : ∀ x, turned O' u x = axis O' x ⬝ᵥ within O M u + outer O M (axis O' x) ⬝ᵥ u :=
    fun x => by rw [← within_symm, ← add_dotProduct, within_add_outer h2, axis_dot]
  have h5 : ∑ x with x.1 < L, (axis O' x ⬝ᵥ within O M u) ^ 2 ≤
      keep M (turned O u) ⬝ᵥ keep M (turned O u) := by
    have h6 : within O M u ⬝ᵥ within O M u = keep M (turned O u) ⬝ᵥ keep M (turned O u) :=
      mulVec_len h1 _
    rw [← h6, ← turned_len h3, dotProduct]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun x _ _ => sq_nonneg _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => by rw [axis_dot, sq]
  calc _ ≤ ∑ x with x.1 < L, ((1 + e) * (axis O' x ⬝ᵥ within O M u) ^ 2 +
        (1 + 1 / e) * (outer O M (axis O' x) ⬝ᵥ u) ^ 2) :=
        Finset.sum_le_sum fun x _ => by rw [h4]; exact add_sq_le he _ _
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 1 + e)
        linarith

lemma outer_sum {O O' : Fin d → Fin d → ℝ} (h1 : (Matrix.of O)ᵀ * Matrix.of O = 1)
    (h2 : Matrix.of O * (Matrix.of O)ᵀ = 1) (h3 : Matrix.of O' * (Matrix.of O')ᵀ = 1)
    (L M : ℕ) (z : Fin d → ℝ) :
    ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ z) ^ 2 ≤ z ⬝ᵥ z := by
  have h4 : outer O M z ⬝ᵥ outer O M z ≤ z ⬝ᵥ z := by
    rw [outer, mulVec_len h1]
    exact (cut_len M _).trans (turned_len h2 z).le
  refine le_trans ?_ h4
  rw [← turned_len h3, dotProduct]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun x _ _ => sq_nonneg _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun x _ => by rw [outer_symm, axis_dot, sq]

/-- Overlaps of the first `L` coordinates of the columns. -/
def sketch (O : Fin d → Fin d → ℝ) (L : ℕ) (q : Fin d → Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun k l => keep L (turned O (col q k)) ⬝ᵥ keep L (turned O (col q l))

lemma turned_sum (O : Fin d → Fin d → ℝ) (q : Fin d → Fin r → ℝ) (v : Fin r → ℝ) :
    turned O (∑ k, v k • col q k) = ∑ k, v k • turned O (col q k) := by
  simp only [turned, mulVec_sum, mulVec_smul]

lemma keep_comb (L : ℕ) (f : Fin r → Fin d → ℝ) (v : Fin r → ℝ) :
    keep L (∑ k, v k • f k) = ∑ k, v k • keep L (f k) := by
  funext i
  simp only [keep, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma sketch_form (O : Fin d → Fin d → ℝ) (L : ℕ) (q : Fin d → Fin r → ℝ) (v : Fin r → ℝ) :
    v ⬝ᵥ sketch O L q *ᵥ v = keep L (turned O (∑ k, v k • col q k)) ⬝ᵥ
      keep L (turned O (∑ k, v k • col q k)) := by
  rw [turned_sum, keep_comb, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_dotProduct, dotProduct_sum, mulVec, dotProduct, smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

lemma sketch_symm (O : Fin d → Fin d → ℝ) (L : ℕ) (q : Fin d → Fin r → ℝ) (k l : Fin r) :
    sketch O L q k l = sketch O L q l k := by
  simp only [sketch, Matrix.of_apply]
  exact dotProduct_comm _ _

lemma sketch_nonneg (O : Fin d → Fin d → ℝ) (L : ℕ) (q : Fin d → Fin r → ℝ) (v : Fin r → ℝ) :
    0 ≤ v ⬝ᵥ sketch O L q *ᵥ v := by rw [sketch_form]; exact len_nonneg _

/-- The sketch at one node is below the sketch at another, up to the leak. -/
lemma sketch_mono {O O' : Fin d → Fin d → ℝ} (h1 : (Matrix.of O)ᵀ * Matrix.of O = 1)
    (h2 : Matrix.of O * (Matrix.of O)ᵀ = 1) (h3 : Matrix.of O' * (Matrix.of O')ᵀ = 1)
    {q : Fin d → Fin r → ℝ} (hq : ∀ k l, col q k ⬝ᵥ col q l = if k = l then 1 else 0)
    {e : ℝ} (he : 0 < e) (L M : ℕ)
    (hl : ∑ x with x.1 < L, ∑ k, (outer O M (axis O' x) ⬝ᵥ col q k) ^ 2 ≤ e ^ 2) (v : Fin r → ℝ) :
    v ⬝ᵥ sketch O' L q *ᵥ v ≤ v ⬝ᵥ sketch O M q *ᵥ v + (2 * e + e ^ 2) * (v ⬝ᵥ v) := by
  set u := ∑ k, v k • col q k with hu
  have h4 : u ⬝ᵥ u = v ⬝ᵥ v := by
    rw [hu, sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
    congr 1
    simp [dotProduct_smul, hq]
  have h5 : ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ u) ^ 2 ≤ e ^ 2 * (v ⬝ᵥ v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (len_nonneg v))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have h6 : outer O M (axis O' x) ⬝ᵥ u = ∑ k, v k * (outer O M (axis O' x) ⬝ᵥ col q k) := by
      rw [hu, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]
    rw [h6]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => sq _
  have h6 := keep_compare h1 h2 h3 he L M u
  rw [← sketch_form, ← sketch_form] at h6
  have h7 : v ⬝ᵥ sketch O M q *ᵥ v ≤ v ⬝ᵥ v := by
    rw [sketch_form, ← hu, ← h4, ← turned_len h2 u]
    exact keep_le M _
  have h8 : (1 + 1 / e) * ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ u) ^ 2 ≤
      (e ^ 2 + e) * (v ⬝ᵥ v) := by
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h7 he.le]

lemma sketch_trace (O : Fin d → Fin d → ℝ) (L : ℕ) (q : Fin d → Fin r → ℝ) :
    (sketch O L q).trace =
      ∑ k, keep L (turned O (col q k)) ⬝ᵥ keep L (turned O (col q k)) := rfl

lemma sketch_trace_le {O : Fin d → Fin d → ℝ} (h2 : Matrix.of O * (Matrix.of O)ᵀ = 1)
    {q : Fin d → Fin r → ℝ} (hq : ∀ k, col q k ⬝ᵥ col q k ≤ 1) (L : ℕ) :
    (sketch O L q).trace ≤ r := by
  rw [sketch_trace]
  refine (Finset.sum_le_sum fun k _ => (keep_le L _).trans ((turned_len h2 _).le.trans (hq k))).trans
    ?_
  simp

/-- The trace of the sketch grows little when the matrix is close to one with a small leak. -/
lemma sketch_step {O O' : Fin d → Fin d → ℝ} (h1 : (Matrix.of O)ᵀ * Matrix.of O = 1)
    (h2 : Matrix.of O * (Matrix.of O)ᵀ = 1) (h3 : Matrix.of O' * (Matrix.of O')ᵀ = 1)
    {q a : Fin d → Fin r → ℝ} (hq : ∀ k, col q k ⬝ᵥ col q k ≤ 1)
    {e : ℝ} (he : 0 < e) (L M : ℕ)
    (hl : ∑ x with x.1 < L, ∑ k, (outer O M (axis O' x) ⬝ᵥ col a k) ^ 2 ≤ e ^ 2)
    (ha : ∑ k, (col q k - col a k) ⬝ᵥ (col q k - col a k) ≤ 4 * e ^ 2) :
    (sketch O' L q).trace ≤ (sketch O M q).trace + ((r + 10) * e + 10 * e ^ 2) := by
  have h4 : ∀ k, ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ col q k) ^ 2 ≤
      2 * ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ col a k) ^ 2 +
        2 * ((col q k - col a k) ⬝ᵥ (col q k - col a k)) := fun k => by
    have h5 := outer_sum h1 h2 h3 L M (col q k - col a k)
    rw [Finset.mul_sum]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) _)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [dotProduct_sub]
    nlinarith [sq_nonneg (2 * (outer O M (axis O' x) ⬝ᵥ col a k) - outer O M (axis O' x) ⬝ᵥ col q k)]
  have h5 : ∑ k, ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ col q k) ^ 2 ≤ 10 * e ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => h4 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    linarith
  have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    keep_compare h1 h2 h3 he L M (col q k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← sketch_trace,
    ← sketch_trace] at h6
  have h7 := sketch_trace_le h2 hq M
  have h8 : (1 + 1 / e) * ∑ k, ∑ x with x.1 < L, (outer O M (axis O' x) ⬝ᵥ col q k) ^ 2 ≤
      10 * e ^ 2 + 10 * e := by
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h7 he.le]

/-- An overlap in terms of the first coordinates. -/
lemma overlap_split {O : Fin d → Fin d → ℝ} (h2 : Matrix.of O * (Matrix.of O)ᵀ = 1) (M : ℕ)
    (u v : Fin d → ℝ) :
    u ⬝ᵥ v = keep M (turned O u) ⬝ᵥ keep M (turned O v) + outer O M u ⬝ᵥ v := by
  have h1 : u ⬝ᵥ v = within O M u ⬝ᵥ v + outer O M u ⬝ᵥ v := by
    rw [← add_dotProduct, within_add_outer h2]
  rw [h1, within, dot_turned, keep_dot]

end Access.Grove

#print axioms Access.Grove.sketch_mono
#print axioms Access.Grove.sketch_step
