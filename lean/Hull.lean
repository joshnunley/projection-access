import Rotation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Star.Real

/-! **The distance to a rotated frame.** For matrices `A`, `D` the energy is half the squared
distance from `A` to the matrices `U * D` with `U` a contraction. Its residual is a gradient in `A`,
it is semiconcave in `D`, and when `D` is invertible the two gradients have the same Gram matrix. -/

open Matrix Real Set
open scoped Topology

namespace Access.Hull

variable {m s : Type} [Fintype m] [Fintype s]

/-- The squared Frobenius norm. -/
def sqn (A : Matrix m s ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The Frobenius pairing. -/
def dot (A B : Matrix m s ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- The sum of the absolute values of the entries. -/
def size (A : Matrix m s ℝ) : ℝ := ∑ i, ∑ j, |A i j|

lemma sqn_nonneg (A : Matrix m s ℝ) : 0 ≤ sqn A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma size_nonneg (A : Matrix m s ℝ) : 0 ≤ size A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] lemma sqn_zero : sqn (0 : Matrix m s ℝ) = 0 := by simp [sqn]

lemma sqn_add (A B : Matrix m s ℝ) : sqn (A + B) = sqn A + 2 * dot A B + sqn B := by
  unfold sqn dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.add_apply]; ring

lemma sqn_neg (A : Matrix m s ℝ) : sqn (-A) = sqn A := by
  unfold sqn
  simp only [Matrix.neg_apply, neg_sq]

lemma sqn_sub (A B : Matrix m s ℝ) : sqn (A - B) = sqn A - 2 * dot A B + sqn B := by
  rw [sub_eq_add_neg, sqn_add, sqn_neg]
  have : dot A (-B) = -dot A B := by
    unfold dot
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [this]
  ring

lemma sqn_smul (c : ℝ) (A : Matrix m s ℝ) : sqn (c • A) = c ^ 2 * sqn A := by
  unfold sqn
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma dot_comm (A B : Matrix m s ℝ) : dot A B = dot B A := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma dot_add_right (A B C : Matrix m s ℝ) : dot A (B + C) = dot A B + dot A C := by
  unfold dot
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_right (A B C : Matrix m s ℝ) : dot A (B - C) = dot A B - dot A C := by
  unfold dot
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_sub_left (A B C : Matrix m s ℝ) : dot (A - B) C = dot A C - dot B C := by
  rw [dot_comm, dot_sub_right, dot_comm C, dot_comm C]

lemma dot_smul_right (c : ℝ) (A B : Matrix m s ℝ) : dot A (c • B) = c * dot A B := by
  unfold dot
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma dot_neg_left (A B : Matrix m s ℝ) : dot (-A) B = -dot A B := by
  unfold dot
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dot_sq_le (A B : Matrix m s ℝ) : dot A B ^ 2 ≤ sqn A * sqn B := by
  unfold dot sqn
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma abs_dot_le (A B : Matrix m s ℝ) : |dot A B| ≤ √(sqn A) * √(sqn B) := by
  rw [← sqrt_mul (sqn_nonneg A), ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (dot_sq_le A B)

lemma sqn_le_size (A : Matrix m s ℝ) : sqn A ≤ size A ^ 2 := by
  unfold sqn size
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => (sq_abs _).symm)) ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

lemma sqrt_sqn_le_size (A : Matrix m s ℝ) : √(sqn A) ≤ size A := by
  rw [← sqrt_sq (size_nonneg A)]
  exact sqrt_le_sqrt (sqn_le_size A)

lemma abs_dot_le_size (A B : Matrix m s ℝ) : |dot A B| ≤ size A * size B :=
  (abs_dot_le A B).trans (mul_le_mul (sqrt_sqn_le_size A) (sqrt_sqn_le_size B)
    (sqrt_nonneg _) (size_nonneg A))

lemma size_add (A B : Matrix m s ℝ) : size (A + B) ≤ size A + size B := by
  unfold size
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le _ _

lemma size_smul (c : ℝ) (A : Matrix m s ℝ) : size (c • A) = |c| * size A := by
  unfold size
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

lemma size_neg (A : Matrix m s ℝ) : size (-A) = size A := by
  unfold size
  simp only [Matrix.neg_apply, abs_neg]

lemma size_sub (A B : Matrix m s ℝ) : size (A - B) ≤ size A + size B := by
  rw [sub_eq_add_neg]
  exact (size_add _ _).trans_eq (by rw [size_neg])

lemma sqn_add_le (A B : Matrix m s ℝ) : sqn (A + B) ≤ 2 * (sqn A + sqn B) := by
  have h := sqn_nonneg (A - B)
  rw [sqn_sub] at h
  rw [sqn_add]
  linarith

lemma sqn_sub_le (A B : Matrix m s ℝ) : sqn (A - B) ≤ 2 * (sqn A + sqn B) := by
  rw [sub_eq_add_neg]
  exact (sqn_add_le _ _).trans_eq (by rw [sqn_neg])

/-- The squared norm is the sum of the squared lengths of the columns. -/
lemma sqn_cols (A : Matrix m s ℝ) : sqn A = ∑ j, (fun i => A i j) ⬝ᵥ fun i => A i j := by
  unfold sqn dotProduct
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sq _

lemma dot_eq_trace (A B : Matrix m s ℝ) : dot A B = trace (Aᵀ * B) := by
  unfold dot trace
  rw [Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

lemma dot_mul_right {t : Type} [Fintype t] (A : Matrix m s ℝ) (U : Matrix m t ℝ)
    (D : Matrix t s ℝ) : dot A (U * D) = dot (Uᵀ * A) D := by
  rw [dot_eq_trace, dot_eq_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]

lemma dot_mul_transpose {t : Type} [Fintype t] (A : Matrix m s ℝ) (U : Matrix m t ℝ)
    (D : Matrix t s ℝ) : dot A (U * D) = dot (A * Dᵀ) U := by
  rw [dot_eq_trace, dot_eq_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc]

/-- The matrices of operator norm at most one. -/
def contractions (m s : Type) [Fintype m] [Fintype s] : Set (Matrix m s ℝ) :=
  {U | ∀ y : s → ℝ, (U *ᵥ y) ⬝ᵥ (U *ᵥ y) ≤ y ⬝ᵥ y}

lemma zero_mem : (0 : Matrix m s ℝ) ∈ contractions m s := fun y => by
  rw [zero_mulVec, zero_dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma sqn_mul_le {t : Type} [Fintype t] {U : Matrix m s ℝ} (hU : U ∈ contractions m s)
    (B : Matrix s t ℝ) : sqn (U * B) ≤ sqn B := by
  rw [sqn_cols, sqn_cols]
  refine Finset.sum_le_sum fun j _ => ?_
  exact hU fun i => B i j

lemma transpose_mem {U : Matrix m s ℝ} (hU : U ∈ contractions m s) :
    Uᵀ ∈ contractions s m := fun y => by
  set z : s → ℝ := Uᵀ *ᵥ y with hz
  have z0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have y0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have e : z ⬝ᵥ z = y ⬝ᵥ (U *ᵥ z) := by
    have h : y ᵥ* U = z := (mulVec_transpose U y).symm
    rw [dotProduct_mulVec y, h]
  have cs : (y ⬝ᵥ (U *ᵥ z)) ^ 2 ≤ (y ⬝ᵥ y) * ((U *ᵥ z) ⬝ᵥ (U *ᵥ z)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (U *ᵥ z)
    simpa only [dotProduct, sq] using this
  have h : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * (z ⬝ᵥ z) := by
    rw [e] at z0 ⊢
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ y0)
    exact (hU z).trans_eq e
  rcases eq_or_lt_of_le z0 with h0 | h0
  · rw [← h0]
    exact y0
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h0

lemma sqn_transpose_mul_le {t : Type} [Fintype t] {U : Matrix m s ℝ} (hU : U ∈ contractions m s)
    (B : Matrix m t ℝ) : sqn (Uᵀ * B) ≤ sqn B :=
  sqn_mul_le (transpose_mem hU) B

lemma entry_le [DecidableEq s] {U : Matrix m s ℝ} (hU : U ∈ contractions m s) (i : m) (j : s) :
    |U i j| ≤ 1 := by
  have h := hU (Pi.single j 1)
  rw [mulVec_single_one, single_dotProduct, one_mul, Pi.single_eq_same] at h
  have h1 : U i j * U i j ≤ 1 := by
    refine le_trans ?_ h
    exact Finset.single_le_sum (f := fun k => U.col j k * U.col j k)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

lemma isCompact_contractions [DecidableEq s] : IsCompact (contractions m s) := by
  have c : IsClosed (contractions m s) := by
    have e : contractions m s = ⋂ y : s → ℝ, {U | (U *ᵥ y) ⬝ᵥ (U *ᵥ y) ≤ y ⬝ᵥ y} := by
      ext U
      simp [contractions]
    rw [e]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    unfold dotProduct mulVec dotProduct
    fun_prop
  have box : IsCompact (X := Matrix m s ℝ)
      (Set.pi univ fun _ : m => Set.pi univ fun _ : s => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact box.of_isClosed_subset c fun U hU i _ j _ => abs_le.1 (entry_le hU i j)

lemma convex_contractions : Convex ℝ (contractions m s) := by
  intro U hU V hV a b ha hb hab y
  have h1 := hU y
  have h2 := hV y
  rw [add_mulVec, smul_mulVec, smul_mulVec]
  set p := U *ᵥ y
  set q := V *ᵥ y
  have key : (a • p + b • q) ⬝ᵥ (a • p + b • q) ≤ a * (p ⬝ᵥ p) + b * (q ⬝ᵥ q) := by
    have e : a * (p ⬝ᵥ p) + b * (q ⬝ᵥ q) - (a • p + b • q) ⬝ᵥ (a • p + b • q) =
        a * b * ((p - q) ⬝ᵥ (p - q)) := by
      have b1 : b = 1 - a := by linarith
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        sub_dotProduct, dotProduct_sub, dotProduct_comm q p, b1]
      ring
    have : 0 ≤ (p - q) ⬝ᵥ (p - q) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith [mul_nonneg (mul_nonneg ha hb) this]
  refine key.trans ?_
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  rwa [← add_mul, hab, one_mul] at h3

/-! ### The energy -/

variable [DecidableEq s]

lemma exists_best (A : Matrix m s ℝ) (D : Matrix s s ℝ) :
    ∃ U ∈ contractions m s, ∀ U' ∈ contractions m s, sqn (A - U * D) ≤ sqn (A - U' * D) := by
  have c : Continuous fun U : Matrix m s ℝ => sqn (A - U * D) := by
    unfold sqn
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_const.sub (continuous_id.matrix_mul continuous_const)).matrix_elem i j).pow 2
  exact isCompact_contractions.exists_isMinOn ⟨0, zero_mem⟩ c.continuousOn

/-- A nearest frame. -/
noncomputable def best (A : Matrix m s ℝ) (D : Matrix s s ℝ) : Matrix m s ℝ :=
  (exists_best A D).choose

lemma best_mem (A : Matrix m s ℝ) (D : Matrix s s ℝ) : best A D ∈ contractions m s :=
  (exists_best A D).choose_spec.1

lemma best_le (A : Matrix m s ℝ) (D : Matrix s s ℝ) {U : Matrix m s ℝ}
    (hU : U ∈ contractions m s) : sqn (A - best A D * D) ≤ sqn (A - U * D) :=
  (exists_best A D).choose_spec.2 U hU

/-- The residual. -/
noncomputable def resid (A : Matrix m s ℝ) (D : Matrix s s ℝ) : Matrix m s ℝ := A - best A D * D

/-- Half the squared distance to the rotated frames. -/
noncomputable def energy (A : Matrix m s ℝ) (D : Matrix s s ℝ) : ℝ := sqn (resid A D) / 2

lemma energy_nonneg (A : Matrix m s ℝ) (D : Matrix s s ℝ) : 0 ≤ energy A D :=
  div_nonneg (sqn_nonneg _) zero_le_two

lemma energy_le (A : Matrix m s ℝ) (D : Matrix s s ℝ) {U : Matrix m s ℝ}
    (hU : U ∈ contractions m s) : energy A D ≤ sqn (A - U * D) / 2 :=
  div_le_div_of_nonneg_right (best_le A D hU) zero_le_two

lemma energy_le_self (A : Matrix m s ℝ) (D : Matrix s s ℝ) : energy A D ≤ sqn A / 2 := by
  have h := energy_le A D (zero_mem (m := m) (s := s))
  rwa [Matrix.zero_mul, sub_zero] at h

lemma sqn_resid_le (A : Matrix m s ℝ) (D : Matrix s s ℝ) : sqn (resid A D) ≤ sqn A := by
  have h := energy_le_self A D
  unfold energy at h
  linarith

/-- The nearest frame beats every other frame, to first order. -/
lemma opt (A : Matrix m s ℝ) (D : Matrix s s ℝ) {U : Matrix m s ℝ} (hU : U ∈ contractions m s) :
    dot (resid A D) (U * D) ≤ dot (resid A D) (best A D * D) := by
  set V := resid A D with hV
  set E := U * D - best A D * D with hE
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * dot V E ≤ t * sqn E := by
    intro t t0 t1
    have mem : (1 - t) • best A D + t • U ∈ contractions m s :=
      convex_contractions (best_mem A D) hU (by linarith) t0.le (by ring)
    have h := best_le A D mem
    have e : A - ((1 - t) • best A D + t • U) * D = V - t • E := by
      rw [hV, hE, resid, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, sub_smul, one_smul,
        smul_sub]
      abel
    rw [e, show A - best A D * D = V from rfl, sqn_sub, dot_smul_right, sqn_smul] at h
    have h2 : t * (2 * dot V E) ≤ t * (t * sqn E) := by nlinarith
    exact le_of_mul_le_mul_left h2 t0
  have : dot V E ≤ 0 := by
    by_contra h
    push Not at h
    have S0 := sqn_nonneg E
    have d0 : 0 < sqn E + 2 * dot V E := by linarith
    have h1 := key (2 * dot V E / (sqn E + 2 * dot V E)) (div_pos (by linarith) d0)
      (by rw [div_le_one d0]; linarith)
    have h2 : 2 * dot V E / (sqn E + 2 * dot V E) * sqn E < 2 * dot V E := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ d0]
      nlinarith
    linarith
  rw [hE, dot_sub_right] at this
  linarith

/-- The residual is a subgradient. -/
lemma energy_lower (A M : Matrix m s ℝ) (D : Matrix s s ℝ) :
    energy A D + dot (resid A D) M ≤ energy (A + M) D := by
  have h := opt A D (best_mem (A + M) D)
  have e : resid (A + M) D = resid A D + (M + (best A D * D - best (A + M) D * D)) := by
    unfold resid
    abel
  unfold energy
  rw [e, sqn_add, dot_add_right, dot_sub_right]
  have := sqn_nonneg (M + (best A D * D - best (A + M) D * D))
  linarith

lemma energy_upper (A M : Matrix m s ℝ) (D : Matrix s s ℝ) :
    energy (A + M) D ≤ energy A D + dot (resid A D) M + sqn M / 2 := by
  have h := energy_le (A + M) D (best_mem A D)
  have e : A + M - best A D * D = resid A D + M := by
    unfold resid
    abel
  rw [e, sqn_add] at h
  unfold energy at h ⊢
  linarith

/-- The residual is a contraction of the data. -/
lemma resid_lip (A M : Matrix m s ℝ) (D : Matrix s s ℝ) :
    sqn (resid (A + M) D - resid A D) ≤ sqn M := by
  have h1 := opt A D (best_mem (A + M) D)
  have h2 := opt (A + M) D (best_mem A D)
  set Δ := best (A + M) D * D - best A D * D with hΔ
  have e : resid (A + M) D - resid A D = M - Δ := by
    rw [hΔ]
    unfold resid
    abel
  have h3 : 0 ≤ dot (M - Δ) Δ := by
    rw [← e, dot_sub_left, hΔ, dot_sub_right, dot_sub_right]
    linarith
  have h4 : sqn M = sqn (M - Δ) + 2 * dot (M - Δ) Δ + sqn Δ := by
    rw [← sqn_add, sub_add_cancel]
  rw [e]
  have := sqn_nonneg Δ
  linarith

/-- The other gradient. -/
noncomputable def turn (A : Matrix m s ℝ) (D : Matrix s s ℝ) : Matrix s s ℝ :=
  -((best A D)ᵀ * resid A D)

lemma sqn_turn_le (A : Matrix m s ℝ) (D : Matrix s s ℝ) : sqn (turn A D) ≤ sqn (resid A D) := by
  unfold turn
  rw [sqn_neg]
  exact sqn_transpose_mul_le (best_mem A D) _

/-- The energy is semiconcave in the second argument. -/
lemma energy_semi (A : Matrix m s ℝ) (D E : Matrix s s ℝ) :
    energy A (D + E) ≤ energy A D + dot (turn A D) E + sqn E / 2 := by
  have h := energy_le A (D + E) (best_mem A D)
  have e : A - best A D * (D + E) = resid A D - best A D * E := by
    unfold resid
    rw [Matrix.mul_add]
    abel
  rw [e, sqn_sub] at h
  have h1 := sqn_mul_le (best_mem A D) E
  have h2 : dot (turn A D) E = -dot (resid A D) (best A D * E) := by
    unfold turn
    rw [dot_neg_left, dot_mul_right]
  unfold energy at h ⊢
  rw [h2]
  linarith

/-! ### The two Gram matrices agree -/

/-- A frame that is extreme for `M` keeps the whole range of `M`. -/
lemma range_of_maximal {M U : Matrix m s ℝ} (hU : U ∈ contractions m s)
    (h : ∀ U' ∈ contractions m s, dot M U' ≤ dot M U) : U * (Uᵀ * M) = M := by
  have psd : (Mᵀ * M).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  set P : Matrix s s ℝ := (psd.isHermitian.eigenvectorUnitary : Matrix s s ℝ) with hP
  set ev : s → ℝ := psd.isHermitian.eigenvalues with hev
  have ev0 : ∀ i, 0 ≤ ev i := fun i => psd.eigenvalues_nonneg i
  have PtP : Pᵀ * P = 1 := by
    have := Unitary.coe_star_mul_self psd.isHermitian.eigenvectorUnitary
    simpa [hP, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have PPt : P * Pᵀ = 1 := mul_eq_one_comm.1 PtP
  have diag : Pᵀ * (Mᵀ * M) * P = diagonal ev := by
    have := psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [hP, hev, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  set N := M * P with hN
  have NtN : Nᵀ * N = diagonal ev := by
    rw [hN, transpose_mul, ← diag]
    simp only [Matrix.mul_assoc]
  -- the columns of `N` and of `U * P`
  have colN : ∀ i, (fun k => N k i) ⬝ᵥ (fun k => N k i) = ev i := fun i => by
    have := congrFun (congrFun NtN i) i
    simpa [Matrix.mul_apply, dotProduct] using this
  set r : s → ℝ := fun i => √(ev i) with hr
  have r0 : ∀ i, 0 ≤ r i := fun i => sqrt_nonneg _
  have rr : ∀ i, r i * r i = ev i := fun i => mul_self_sqrt (ev0 i)
  have inv : ∀ i, ev i * (r i)⁻¹ = r i := fun i => by
    rcases eq_or_lt_of_le (r0 i) with h0 | h0
    · rw [← h0, _root_.inv_zero, mul_zero]
    · rw [← rr i, mul_inv_cancel_right₀ h0.ne']
  set U0 : Matrix m s ℝ := N * diagonal (fun i => (r i)⁻¹) * Pᵀ with hU0
  have U0mem : U0 ∈ contractions m s := by
    intro y
    set z : s → ℝ := Pᵀ *ᵥ y with hz
    have zz : z ⬝ᵥ z = y ⬝ᵥ y := by
      have : z ᵥ* Pᵀ = y := by
        rw [vecMul_transpose, hz, mulVec_mulVec, PPt, one_mulVec]
      calc z ⬝ᵥ z = z ⬝ᵥ (Pᵀ *ᵥ y) := by rw [hz]
        _ = y ⬝ᵥ y := by rw [dotProduct_mulVec, this]
    set t : s → ℝ := fun i => (r i)⁻¹ * z i with ht
    have e : U0 *ᵥ y = N *ᵥ t := by
      rw [hU0, ← mulVec_mulVec, ← mulVec_mulVec, ← hz]
      exact congrArg _ (funext fun i => mulVec_diagonal _ _ _)
    have e2 : (N *ᵥ t) ⬝ᵥ (N *ᵥ t) = t ⬝ᵥ (diagonal ev *ᵥ t) := by
      rw [← NtN, ← mulVec_mulVec t Nᵀ N, dotProduct_mulVec t Nᵀ, vecMul_transpose]
    rw [e, e2, ← zz]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    simp only [ht]
    rcases eq_or_lt_of_le (r0 i) with h0 | h0
    · rw [← h0, _root_.inv_zero, zero_mul, zero_mul]
      exact mul_self_nonneg _
    · refine le_of_eq ?_
      rw [← rr i]
      field_simp
  -- the value at `U0`
  have val : ∀ U' : Matrix m s ℝ,
      dot M U' = ∑ i, (fun k => N k i) ⬝ᵥ (fun k => (U' * P) k i) := fun U' => by
    have e : dot M U' = dot N (U' * P) := by
      rw [dot_eq_trace, dot_eq_trace, hN, transpose_mul, Matrix.mul_assoc,
        trace_mul_comm Pᵀ, Matrix.mul_assoc, Matrix.mul_assoc, PPt, Matrix.mul_one]
    rw [e]
    unfold dot dotProduct
    rw [Finset.sum_comm]
  have U0P : U0 * P = N * diagonal (fun i => (r i)⁻¹) := by
    rw [hU0, Matrix.mul_assoc, PtP, Matrix.mul_one]
  have at0 : dot M U0 = ∑ i, r i := by
    rw [val, U0P]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (fun k => (N * diagonal (fun i => (r i)⁻¹)) k i) = (r i)⁻¹ • fun k => N k i := by
      funext k
      rw [mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [this, dotProduct_smul, colN, smul_eq_mul, mul_comm, inv]
  -- columns of a contraction
  have colU : ∀ i, (fun k => (U * P) k i) ⬝ᵥ (fun k => (U * P) k i) ≤ 1 := fun i => by
    have h1 := hU fun k => P k i
    have h2 : (fun k => P k i) ⬝ᵥ (fun k => P k i) = 1 := by
      have := congrFun (congrFun PtP i) i
      simpa [Matrix.mul_apply, dotProduct] using this
    rw [h2] at h1
    exact h1
  have each : ∀ i, (fun k => N k i) ⬝ᵥ (fun k => (U * P) k i) ≤ r i := fun i => by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => N k i) (fun k => (U * P) k i)
    have e1 : ∑ k, N k i ^ 2 = ev i := by
      rw [← colN i]
      exact Finset.sum_congr rfl fun k _ => sq _
    have e2 : ∑ k, (U * P) k i ^ 2 ≤ 1 :=
      le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => sq _)) (colU i)
    have h1 : ((fun k => N k i) ⬝ᵥ (fun k => (U * P) k i)) ^ 2 ≤ r i ^ 2 := by
      rw [sq (r i), rr]
      refine cs.trans ?_
      rw [e1]
      exact mul_le_of_le_one_right (ev0 i) e2
    exact le_of_sq_le_sq h1 (r0 i)
  have eq : ∀ i, (fun k => N k i) ⬝ᵥ (fun k => (U * P) k i) = r i := by
    have h1 := h U0 U0mem
    rw [at0, val] at h1
    have h2 : ∑ i, (r i - (fun k => N k i) ⬝ᵥ (fun k => (U * P) k i)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sub_nonneg.2 (each i))
      rw [Finset.sum_sub_distrib]
      linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (each i)).1 h2 i
      (Finset.mem_univ i)
    linarith
  -- each column of `N` is kept
  have keep : U * (Uᵀ * N) = N := by
    ext k i
    change (U *ᵥ (Uᵀ *ᵥ fun k => N k i)) k = N k i
    rcases eq_or_lt_of_le (r0 i) with h0 | h0
    · have z : (fun k => N k i) = 0 := by
        have : (fun k => N k i) ⬝ᵥ (fun k => N k i) = 0 := by rw [colN, ← rr, ← h0, mul_zero]
        exact dotProduct_self_eq_zero.1 this
      rw [z, mulVec_zero, mulVec_zero, Pi.zero_apply]
      exact (congrFun z k).symm
    set x : m → ℝ := fun k => N k i with hx
    set b : s → ℝ := fun k => P k i with hb
    set a : m → ℝ := (r i)⁻¹ • x with ha
    have bb : b ⬝ᵥ b = 1 := by
      have := congrFun (congrFun PtP i) i
      simpa [Matrix.mul_apply, dotProduct, hb] using this
    have aa : a ⬝ᵥ a = 1 := by
      rw [ha, smul_dotProduct, dotProduct_smul, colN, smul_eq_mul, smul_eq_mul, ← rr]
      field_simp
    have Ub : (fun k => (U * P) k i) = U *ᵥ b := rfl
    have aUb : a ⬝ᵥ (U *ᵥ b) = 1 := by
      rw [ha, smul_dotProduct, ← Ub, eq, smul_eq_mul, inv_mul_cancel₀ h0.ne']
    have zero : ∀ {t : Type} [Fintype t] (p q : t → ℝ), p ⬝ᵥ p ≤ 1 → q ⬝ᵥ q ≤ 1 →
        p ⬝ᵥ q = 1 → p = q := by
      intro t _ p q hp hq hpq
      have h1 : (p - q) ⬝ᵥ (p - q) ≤ 0 := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm q p, hpq]
        linarith
      have h2 : (p - q) ⬝ᵥ (p - q) = 0 :=
        le_antisymm h1 (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
    have e1 : U *ᵥ b = a := by
      refine zero _ _ ?_ aa.le ?_
      · exact (hU b).trans bb.le
      · rw [dotProduct_comm]
        exact aUb
    have e2 : Uᵀ *ᵥ a = b := by
      refine zero _ _ ?_ bb.le ?_
      · exact (transpose_mem hU a).trans aa.le
      · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
        exact aUb
    have xa : x = r i • a := by
      rw [ha, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    have : U *ᵥ (Uᵀ *ᵥ x) = x := by
      rw [xa, mulVec_smul, mulVec_smul, e2, e1]
    exact congrFun this k
  calc U * (Uᵀ * M) = U * (Uᵀ * N) * Pᵀ := by
        rw [hN]
        simp only [Matrix.mul_assoc, PPt, Matrix.mul_one]
    _ = M := by rw [keep, hN, Matrix.mul_assoc, PPt, Matrix.mul_one]

/-- When `D` is invertible the two gradients have the same Gram matrix. -/
lemma gram (A : Matrix m s ℝ) {D : Matrix s s ℝ} (hD : IsUnit D.det) :
    (turn A D)ᵀ * turn A D = (resid A D)ᵀ * resid A D := by
  set U := best A D with hU
  set V := resid A D with hV
  have keep : U * (Uᵀ * (V * Dᵀ)) = V * Dᵀ := by
    refine range_of_maximal (best_mem A D) fun U' hU' => ?_
    rw [← dot_mul_transpose, ← dot_mul_transpose]
    exact opt A D hU'
  have hDt : IsUnit (Dᵀ).det := by rwa [det_transpose]
  have ran : U * (Uᵀ * V) = V := by
    have h := congrArg (fun X => X * (Dᵀ)⁻¹) keep
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hDt, Matrix.mul_one] using h
  unfold turn
  rw [← hU, ← hV, transpose_neg, neg_mul_neg, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, ran]

/-! ### Continuity -/

lemma continuous_energy :
    Continuous fun p : Matrix m s ℝ × Matrix s s ℝ => energy p.1 p.2 := by
  set f : Matrix m s ℝ × Matrix s s ℝ → Matrix m s ℝ → ℝ :=
    fun p U => sqn (p.1 - U * p.2) / 2 with hf
  have c : Continuous ↿f := by
    change Continuous fun q : (Matrix m s ℝ × Matrix s s ℝ) × Matrix m s ℝ =>
      sqn (q.1.1 - q.2 * q.1.2) / 2
    unfold sqn
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).div_const _
    refine (Continuous.matrix_elem ?_ i j).pow 2
    exact continuous_fst.fst.sub (continuous_snd.matrix_mul continuous_fst.snd)
  have h := (isCompact_contractions (m := m) (s := s)).continuous_sInf c
  have e : (fun p : Matrix m s ℝ × Matrix s s ℝ => energy p.1 p.2) = fun p =>
      sInf (f p '' contractions m s) := by
    funext p
    refine (IsLeast.csInf_eq ⟨?_, ?_⟩).symm
    · exact ⟨best p.1 p.2, best_mem _ _, rfl⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact energy_le _ _ hU
  rw [e]
  exact h

lemma continuous_resid (D : Matrix s s ℝ) : Continuous fun A : Matrix m s ℝ => resid A D := by
  refine continuous_matrix fun i j => ?_
  rw [continuous_iff_continuousAt]
  intro A
  have h : ∀ B : Matrix m s ℝ, |resid B D i j - resid A D i j| ≤ √(sqn (B - A)) := by
    intro B
    have h1 := resid_lip A (B - A) D
    rw [add_sub_cancel] at h1
    have h2 : (resid B D i j - resid A D i j) ^ 2 ≤ sqn (resid B D - resid A D) := by
      unfold sqn
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => ∑ j, (resid B D - resid A D) i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j => (resid B D - resid A D) i j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (h2.trans h1)
  have c : Continuous fun B : Matrix m s ℝ => √(sqn (B - A)) := by
    unfold sqn
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).sqrt
    exact ((continuous_id.sub continuous_const).matrix_elem i j).pow 2
  have c0 : Filter.Tendsto (fun B : Matrix m s ℝ => √(sqn (B - A))) (𝓝 A) (𝓝 0) := by
    have := c.tendsto A
    rwa [sub_self, sqn_zero, sqrt_zero] at this
  have := squeeze_zero_norm (f := fun B => resid B D i j - resid A D i j)
    (fun B => (Real.norm_eq_abs _).le.trans (h B)) c0
  exact tendsto_sub_nhds_zero_iff.1 this

end Access.Hull

#print axioms Access.Hull.energy_lower
#print axioms Access.Hull.resid_lip
#print axioms Access.Hull.energy_semi
#print axioms Access.Hull.gram
#print axioms Access.Hull.continuous_energy
#print axioms Access.Hull.continuous_resid
