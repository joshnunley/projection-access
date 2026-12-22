import Canopy
import Fields
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Chebyshev

/-! Three tools for turning observed data on a tree into data for the common rotation lemma:
frames with nearly the right Gram matrix are replaced by frames with exactly that Gram matrix in a
larger space; a tall matrix is changed so that its readings along the paths are the observed ones;
and the operator norm of a Gaussian matrix is small with high probability. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Lift

open Access.Hull Access.Grove Access.Exposure Access.Canopy

/-! ### Frames with a prescribed Gram matrix -/

section gram
variable {d s t : Type} [Fintype d] [Fintype s] [Fintype t]

lemma sqn_trace (A : Matrix d s ℝ) : sqn A = trace (Aᵀ * A) := by
  rw [sqn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply, sq]

/-- A positive semidefinite matrix is a Gram matrix. -/
lemma psd_factor {N : Matrix s s ℝ} (hN : N.PosSemidef) : ∃ B : Matrix s s ℝ, Bᵀ * B = N := by
  classical
  open scoped MatrixOrder ComplexOrder in
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hN)
  exact ⟨X, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using hX.symm⟩

lemma quad_gram (Q : Matrix d s ℝ) (x : s → ℝ) :
    x ⬝ᵥ (Qᵀ * Q) *ᵥ x = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Qᵀ, vecMul_transpose]

/-- Frames whose Gram matrix is close to `K` can be changed, in a space with `s` more dimensions,
into frames whose Gram matrix is exactly `K`, at a small cost. -/
lemma gram_repair [DecidableEq s] {K : Matrix s s ℝ} (hK : K.PosSemidef) (Q : Matrix d s ℝ)
    {lam : ℝ} (hl : 0 < lam)
    (h : ∀ x : s → ℝ, |x ⬝ᵥ (Qᵀ * Q) *ᵥ x - x ⬝ᵥ K *ᵥ x| ≤ lam * (x ⬝ᵥ x)) :
    ∃ A B : Matrix s s ℝ, (fromRows (Q * A) B)ᵀ * fromRows (Q * A) B = K ∧
      sqn (Q * A - Q) ≤ lam * Fintype.card s ∧ sqn B ≤ 2 * lam * Fintype.card s := by
  set P : Matrix s s ℝ := (hK.isHermitian.eigenvectorUnitary : Matrix s s ℝ) with hP
  set ev : s → ℝ := hK.isHermitian.eigenvalues with hev
  have ev0 : ∀ i, 0 ≤ ev i := fun i => hK.eigenvalues_nonneg i
  have PtP : Pᵀ * P = 1 := by
    have := Unitary.coe_star_mul_self hK.isHermitian.eigenvectorUnitary
    simpa [hP, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have PPt : P * Pᵀ = 1 := mul_eq_one_comm.1 PtP
  have diag : Pᵀ * K * P = diagonal ev := by
    have := hK.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [hP, hev, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have normP : ∀ w : s → ℝ, (P *ᵥ w) ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ w := fun w => by
    rw [← quad_gram, PtP, one_mulVec]
  have formP : ∀ w : s → ℝ, (P *ᵥ w) ⬝ᵥ K *ᵥ (P *ᵥ w) = ∑ i, ev i * w i ^ 2 := by
    intro w
    have e : (P *ᵥ w) ⬝ᵥ K *ᵥ (P *ᵥ w) = w ⬝ᵥ (Pᵀ * K * P) *ᵥ w := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w Pᵀ,
        vecMul_transpose]
    rw [e, diag, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  set a : s → ℝ := fun i => √(ev i / (ev i + lam)) with ha
  have den : ∀ i, 0 < ev i + lam := fun i => by linarith [ev0 i]
  have a2 : ∀ i, a i ^ 2 = ev i / (ev i + lam) := fun i =>
    Real.sq_sqrt (div_nonneg (ev0 i) (den i).le)
  set A : Matrix s s ℝ := P * diagonal a * Pᵀ with hA
  have Ax : ∀ x, A *ᵥ x = P *ᵥ (fun i => a i * (Pᵀ *ᵥ x) i) := by
    intro x
    rw [hA, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg _ (funext fun i => mulVec_diagonal _ _ _)
  set M : Matrix s s ℝ := Qᵀ * Q with hM
  set N : Matrix s s ℝ := K - Aᵀ * M * A with hN
  have Msym : Mᵀ = M := by rw [hM, transpose_mul, transpose_transpose]
  have Ksym : Kᵀ = K := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have quadA : ∀ x, x ⬝ᵥ (Aᵀ * M * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ M *ᵥ (A *ᵥ x) := by
    intro x
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ,
      vecMul_transpose]
  have psd : N.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · change Nᴴ = N
      have sym : ∀ X : Matrix s s ℝ, (Xᵀ * M * X)ᵀ = Xᵀ * M * X := fun X => by
        rw [transpose_mul, transpose_mul, transpose_transpose, Msym, Matrix.mul_assoc]
        try simp only [hM, Matrix.mul_assoc]
      rw [conjTranspose_eq_transpose_of_trivial, hN, transpose_sub, Ksym, sym]
    rw [star_trivial, hN, sub_mulVec, dotProduct_sub, sub_nonneg, quadA]
    set y := Pᵀ *ᵥ x with hy
    have xy : P *ᵥ y = x := by rw [hy, mulVec_mulVec, PPt, one_mulVec]
    have h1 := (abs_le.1 (h (A *ᵥ x))).2
    have e1 : (A *ᵥ x) ⬝ᵥ K *ᵥ (A *ᵥ x) + lam * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) = x ⬝ᵥ K *ᵥ x := by
      conv_rhs => rw [← xy, formP]
      rw [Ax, ← hy, formP, normP, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 : a i ^ 2 * (ev i + lam) = ev i := by
        rw [a2, div_mul_cancel₀ _ (den i).ne']
      linear_combination (y i ^ 2) * e2
    linarith
  obtain ⟨B, hB⟩ := psd_factor psd
  have gramQA : (Q * A)ᵀ * (Q * A) = Aᵀ * M * A := by
    rw [hM, transpose_mul]
    simp only [Matrix.mul_assoc]
  have AP : A * P = P * diagonal a := by rw [hA, Matrix.mul_assoc, PtP, Matrix.mul_one]
  have col : ∀ j, (P *ᵥ Pi.single j 1) ⬝ᵥ K *ᵥ (P *ᵥ Pi.single j 1) = ev j := by
    intro j
    rw [formP, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · exact fun h => absurd (Finset.mem_univ _) h
  have unit : ∀ j : s, (Pi.single j 1 : s → ℝ) ⬝ᵥ Pi.single j 1 = 1 := fun j => by simp
  have close : ∀ j, |(P *ᵥ Pi.single j 1) ⬝ᵥ M *ᵥ (P *ᵥ Pi.single j 1) - ev j| ≤ lam := by
    intro j
    have h1 := h (P *ᵥ Pi.single j 1)
    rwa [col, normP, unit, mul_one] at h1
  have diagForm : ∀ (Z : Matrix s s ℝ) (j : s), (Pᵀ * Z * P) j j =
      (P *ᵥ Pi.single j 1) ⬝ᵥ Z *ᵥ (P *ᵥ Pi.single j 1) := by
    intro Z j
    have e : (P *ᵥ Pi.single j 1) ⬝ᵥ Z *ᵥ (P *ᵥ Pi.single j 1) =
        Pi.single j 1 ⬝ᵥ (Pᵀ * Z * P) *ᵥ Pi.single j 1 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec (Pi.single j 1) Pᵀ, vecMul_transpose]
    rw [e, single_one_dotProduct, mulVec_single_one, Matrix.col_apply]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [transpose_fromRows, fromCols_mul_fromRows, gramQA, hB, hN]
    abel
  · have rot : sqn (Q * A - Q) = sqn ((Q * A - Q) * P) := by
      rw [sqn_trace, sqn_trace, transpose_mul]
      have e : Pᵀ * (Q * A - Q)ᵀ * ((Q * A - Q) * P) =
          Pᵀ * ((Q * A - Q)ᵀ * (Q * A - Q) * P) := by simp only [Matrix.mul_assoc]
      rw [e, trace_mul_comm Pᵀ, Matrix.mul_assoc, PPt, Matrix.mul_one]
    have e : (Q * A - Q) * P = Q * P * diagonal (fun j => a j - 1) := by
      have e2 : diagonal (fun j => a j - 1) = diagonal a - 1 := by
        rw [← diagonal_one, diagonal_sub]
      rw [Matrix.sub_mul, Matrix.mul_assoc Q A, AP, e2, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [rot, e, sqn_cols]
    have bnd : ∀ j, (fun i => (Q * P * diagonal fun j => a j - 1) i j) ⬝ᵥ
        (fun i => (Q * P * diagonal fun j => a j - 1) i j) ≤ lam := by
      intro j
      have c : (fun i => (Q * P * diagonal fun j => a j - 1) i j) =
          (a j - 1) • (Q *ᵥ (P *ᵥ Pi.single j 1)) := by
        funext i
        rw [mul_diagonal, mulVec_mulVec, mulVec_single_one, Pi.smul_apply, smul_eq_mul,
          Matrix.col_apply, mul_comm]
      rw [c, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← quad_gram, ← hM]
      have h1 := (abs_le.1 (close j)).2
      have h2 : (a j - 1) ^ 2 * (ev j + lam) ≤ lam := by
        set p := √(ev j) with hp
        set q := √(ev j + lam) with hq
        have pp : p ^ 2 = ev j := Real.sq_sqrt (ev0 j)
        have qq : q ^ 2 = ev j + lam := Real.sq_sqrt (den j).le
        have q0 : 0 < q := Real.sqrt_pos.2 (den j)
        have pq : p ≤ q := Real.sqrt_le_sqrt (by linarith)
        have aq : a j * q = p := by
          rw [ha]
          simp only
          rw [Real.sqrt_div (ev0 j), ← hp, ← hq, div_mul_cancel₀ _ q0.ne']
        have e3 : (a j - 1) ^ 2 * (ev j + lam) = (p - q) ^ 2 := by
          rw [← qq, ← aq]; ring
        have p0 : 0 ≤ p := Real.sqrt_nonneg _
        rw [e3]
        nlinarith
      calc (a j - 1) * ((a j - 1) * ((P *ᵥ Pi.single j 1) ⬝ᵥ M *ᵥ (P *ᵥ Pi.single j 1)))
          = (a j - 1) ^ 2 * ((P *ᵥ Pi.single j 1) ⬝ᵥ M *ᵥ (P *ᵥ Pi.single j 1)) := by ring
        _ ≤ (a j - 1) ^ 2 * (ev j + lam) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ ≤ lam := h2
    refine (Finset.sum_le_sum fun j _ => bnd j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · have rot : trace N = trace (Pᵀ * N * P) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, PPt, Matrix.one_mul]
    rw [sqn_trace, hB, rot, trace]
    have bnd : ∀ j, (Pᵀ * N * P) j j ≤ 2 * lam := by
      intro j
      rw [diagForm, hN, sub_mulVec, dotProduct_sub, col, quadA]
      have APj : A *ᵥ (P *ᵥ Pi.single j 1) = a j • (P *ᵥ Pi.single j 1) := by
        rw [mulVec_mulVec, AP, ← mulVec_mulVec, ← mulVec_smul]
        refine congrArg _ (funext fun i => ?_)
        rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = j
        · rw [hi]
        · simp [hi]
      rw [APj, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, a2]
      have h1 := (abs_le.1 (close j)).1
      have h2 : ev j / (ev j + lam) * (ev j - lam) ≤
          ev j / (ev j + lam) * ((P *ᵥ Pi.single j 1) ⬝ᵥ M *ᵥ (P *ᵥ Pi.single j 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (ev0 j) (den j).le)
      have h3 : ev j - ev j / (ev j + lam) * (ev j - lam) ≤ 2 * lam := by
        have e4 : ev j - ev j / (ev j + lam) * (ev j - lam) =
            2 * lam * (ev j / (ev j + lam)) := by
          have := (den j).ne'
          field_simp
          ring
        rw [e4]
        exact mul_le_of_le_one_right (by positivity)
          ((div_le_one (den j)).2 (by linarith))
      linarith
    refine (Finset.sum_le_sum fun j _ => bnd j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end gram

/-! ### Readings along the paths -/

section read
variable {m b r n : ℕ}

/-- The tall matrix which puts each reading back along its path. -/
noncomputable def back (Y : Leaf m b → Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ :=
  Matrix.of fun p q => if ∃ t, p.1 = site q.1 t then (√(m : ℝ))⁻¹ * Y q.1 p.2 q.2 else 0

lemma lift_add (α : Leaf m b) (Y Z : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    lift α (Y + Z) = lift α Y + lift α Z := by
  ext i k
  simp only [lift, of_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

lemma lift_sub (α : Leaf m b) (Y Z : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    lift α (Y - Z) = lift α Y - lift α Z := by
  ext i k
  simp only [lift, of_apply, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma inv_sqrt_sq (m : ℕ) : (√(m : ℝ))⁻¹ ^ 2 = (m : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

lemma lift_back (hm : 0 < m) (Y : Leaf m b → Matrix (Fin n) (Fin r) ℝ) (α : Leaf m b) :
    lift α (back Y) = Y α := by
  ext i k
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e : ∀ t : Fin m, back Y (site α t, i) (α, k) = (√(m : ℝ))⁻¹ * Y α i k := fun t =>
    if_pos ⟨t, rfl⟩
  change (√(m : ℝ))⁻¹ * ∑ t : Fin m, back Y (site α t, i) (α, k) = _
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (√(m : ℝ))⁻¹ * (√(m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by rw [← sq, inv_sqrt_sq]
  calc (√(m : ℝ))⁻¹ * (m * ((√(m : ℝ))⁻¹ * Y α i k))
      = (√(m : ℝ))⁻¹ * (√(m : ℝ))⁻¹ * m * Y α i k := by ring
    _ = Y α i k := by rw [h, inv_mul_cancel₀ hm', one_mul]

/-- Summing over all sites a quantity supported on a path. -/
lemma sum_path (α : Leaf m b) (f : Site m b → ℝ) :
    (∑ s : Site m b, if ∃ t, s = site α t then f s else 0) = ∑ t, f (site α t) := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun s : Site m b => ∃ t, s = site α t) =
      Finset.univ.image (site α) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, eq_comm]
  rw [e, Finset.sum_image]
  intro t _ t' _ h
  exact congrArg Prod.fst h

/-- A sum over all sites and rows, split by leaf and column. -/
lemma sqn_split (Z : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    sqn Z = ∑ α : Leaf m b, ∑ i : Fin n, ∑ k : Fin r, ∑ s : Site m b, Z (s, i) (α, k) ^ 2 := by
  unfold sqn
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e : ∀ i : Fin n, ∑ s : Site m b, ∑ c : Leaf m b × Fin r, Z (s, i) c ^ 2 =
      ∑ α : Leaf m b, ∑ k : Fin r, ∑ s : Site m b, Z (s, i) (α, k) ^ 2 := by
    intro i
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [e]
  rw [Finset.sum_comm]

lemma sqn_back (hm : 0 < m) (Y : Leaf m b → Matrix (Fin n) (Fin r) ℝ) :
    sqn (back Y) = ∑ α, sqn (Y α) := by
  rw [sqn_split]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold sqn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e : ∀ s : Site m b, back Y (s, i) (α, k) ^ 2 =
      if ∃ t, s = site α t then (m : ℝ)⁻¹ * Y α i k ^ 2 else 0 := by
    intro s
    change (if ∃ t, s = site α t then (√(m : ℝ))⁻¹ * Y α i k else 0) ^ 2 = _
    split_ifs
    · rw [mul_pow, inv_sqrt_sq]
    · exact zero_pow two_ne_zero
  simp only [e]
  rw [sum_path α fun _ => (m : ℝ)⁻¹ * Y α i k ^ 2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hm', one_mul]

/-- Reading along the paths does not increase the total square. -/
lemma sqn_lift_le (hm : 0 < m) (Z : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    ∑ α, sqn (lift α Z) ≤ sqn Z := by
  rw [sqn_split]
  refine Finset.sum_le_sum fun α _ => ?_
  unfold sqn
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun t => Z (site α t, i) (α, k))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ∑ t : Fin m, Z (site α t, i) (α, k) ^ 2 ≤ ∑ s : Site m b, Z (s, i) (α, k) ^ 2 := by
    rw [← sum_path α fun s => Z (s, i) (α, k) ^ 2]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  change ((√(m : ℝ))⁻¹ * ∑ t : Fin m, Z (site α t, i) (α, k)) ^ 2 ≤ _
  rw [mul_pow, inv_sqrt_sq]
  refine le_trans ?_ h2
  rw [inv_mul_le_iff₀ hm']
  exact h1

/-- A tall matrix whose readings are those of `W`, no further from `Z` than `W` is. -/
lemma relift (hm : 0 < m) (Z W : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    ∃ Y, (∀ α : Leaf m b, lift α Y = lift α W) ∧ sqn (Z - Y) ≤ sqn (Z - W) := by
  refine ⟨Z + back (fun α => lift α W - lift α Z), fun α => ?_, ?_⟩
  · rw [lift_add, lift_back hm]
    abel
  · have e : Z - (Z + back (fun α => lift α W - lift α Z)) =
        -back (fun α => lift α W - lift α Z) := by abel
    rw [e, Access.Hull.sqn_neg, sqn_back hm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_)) (sqn_lift_le hm (Z - W))
    rw [lift_sub, ← Access.Hull.sqn_neg, neg_sub]

end read

/-! ### The operator norm -/

section norm
variable {m d t : Type} [Fintype m] [Fintype d] [Fintype t]

/-- The operator norm of a matrix between Euclidean spaces. -/
noncomputable def opn [DecidableEq d] (X : Matrix m d ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (toEuclideanLin X)‖

variable [DecidableEq d]

lemma opn_nonneg (X : Matrix m d ℝ) : 0 ≤ opn X := norm_nonneg _

lemma sqn_mulVec (X : Matrix m d ℝ) (v : d → ℝ) :
    (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ opn X ^ 2 * (v ⬝ᵥ v) := by
  have h1 := (LinearMap.toContinuousLinearMap (toEuclideanLin X)).le_opNorm (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  have e1 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = ∑ i, (X *ᵥ v) i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have e2 : v ⬝ᵥ v = ∑ i, v i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [e1, e2]
  exact h2

lemma sqn_mul_opn (X : Matrix m d ℝ) (Δ : Matrix d t ℝ) : sqn (X * Δ) ≤ opn X ^ 2 * sqn Δ := by
  rw [sqn_cols, sqn_cols, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sqn_mulVec X fun i => Δ i j

lemma opn_le {X : Matrix m d ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : d → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) : opn X ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h1 := h v.ofLp
  have e1 : (X *ᵥ v.ofLp) ⬝ᵥ (X *ᵥ v.ofLp) = ∑ i, (X *ᵥ v.ofLp) i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have e2 : v.ofLp ⬝ᵥ v.ofLp = ∑ i, v.ofLp i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [e1, e2] at h1
  exact h1

lemma opn_lipschitz (X Y : Matrix m d ℝ) : |opn X - opn Y| ≤ 1 * √(sqn (X - Y)) := by
  rw [one_mul]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e : LinearMap.toContinuousLinearMap (toEuclideanLin X) -
      LinearMap.toContinuousLinearMap (toEuclideanLin Y) =
      LinearMap.toContinuousLinearMap (toEuclideanLin (X - Y)) := by
    rw [map_sub, map_sub]
  rw [e]
  change opn (X - Y) ≤ _
  refine opn_le (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (Access.Hull.sqn_nonneg _), dotProduct]
  have h : ∀ i, ((X - Y) *ᵥ v) i * ((X - Y) *ᵥ v) i ≤
      (∑ j, (X - Y) i j ^ 2) * (v ⬝ᵥ v) := by
    intro i
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (X - Y) i j) v
    have e2 : v ⬝ᵥ v = ∑ j, v j ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [e2, ← sq]
    exact h1
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← Finset.sum_mul]
  rfl

lemma continuous_opn : Continuous (opn : Matrix m d ℝ → ℝ) := by
  unfold opn
  have : Continuous fun X : Matrix m d ℝ =>
      LinearMap.toContinuousLinearMap (toEuclideanLin X) := by
    exact LinearMap.continuous_of_finiteDimensional
      ((toEuclideanLin (𝕜 := ℝ) (m := m) (n := d)).trans
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ))).toLinearMap
  exact this.norm

/-- The operator norm of a Gaussian matrix is of the order of the square root of its sides. -/
lemma opn_tail (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] {s : ℝ} (hs : 0 < s) :
    (gmat m d).real {X | √(64 * (Fintype.card m + Fintype.card d)) + s ≤ opn X} ≤
      4 / s ^ 2 := by
  obtain ⟨F, F0, iF, eF, bF⟩ := operator_bound m d
  obtain ⟨mem, var, -⟩ := concentrates (m := m) (d := d) (f := opn) one_pos opn_lipschitz
  have dom : ∀ X : Matrix m d ℝ, opn X ^ 2 ≤ F X := by
    intro X
    have h : opn X ≤ √(F X) := by
      refine opn_le (Real.sqrt_nonneg _) fun v => ?_
      rw [Real.sq_sqrt (F0 X)]
      have h1 := bF Unit X (Matrix.of fun i (_ : Unit) => v i)
      have e1 : sqn (X * Matrix.of fun i (_ : Unit) => v i) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
        rw [sqn_cols, Fintype.sum_unique]
        rfl
      have e2 : sqn (Matrix.of fun i (_ : Unit) => v i) = v ⬝ᵥ v := by
        rw [sqn_cols, Fintype.sum_unique]
        rfl
      rwa [e1, e2] at h1
    have h2 := pow_le_pow_left₀ (opn_nonneg X) h 2
    rwa [Real.sq_sqrt (F0 X)] at h2
  have mean : ∫ X, opn X ∂(gmat m d) ≤ √(64 * (Fintype.card m + Fintype.card d)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := variance_nonneg (opn : Matrix m d ℝ → ℝ) (gmat m d)
    rw [variance_eq_sub mem] at h1
    simp only [Pi.pow_apply] at h1
    have h2 : ∫ X, opn X ^ 2 ∂(gmat m d) ≤ ∫ X, F X ∂(gmat m d) :=
      integral_mono mem.integrable_sq iF dom
    linarith
  have h1 := meas_ge_le_variance_div_sq mem hs
  have h2 : variance (opn : Matrix m d ℝ → ℝ) (gmat m d) ≤ 4 := by
    rw [variance_eq_integral mem.aemeasurable]
    exact var.trans_eq (by norm_num)
  have h3 : {X : Matrix m d ℝ | √(64 * (Fintype.card m + Fintype.card d)) + s ≤ opn X} ⊆
      {X | s ≤ |opn X - ∫ Y, opn Y ∂(gmat m d)|} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    exact le_trans (by linarith) (le_abs_self _)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact (measure_mono h3).trans (h1.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right h2 (sq_nonneg _))))

end norm

end Access.Lift

#print axioms Access.Lift.gram_repair
#print axioms Access.Lift.relift
#print axioms Access.Lift.opn_tail
#print axioms Access.Lift.sqn_mul_opn
