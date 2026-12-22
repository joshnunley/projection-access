import Nudge
import Attain
import Replay

/-! The frame returned by the algorithm of a plan is a Lipschitz function of the matrix, on matrices
of bounded norm for which the algorithm does not normalize a short vector. -/

-- The definitions and first lemmas are copied from the empty-bands companion, commit b8ae4b0,
-- lean/NearPlan.lean. The Lipschitz bounds are proved here.

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius

namespace Access.Near
open Access.Exposure Simulate

noncomputable section

lemma frob_sq {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
  rw [frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h]

/-- The Frobenius norm bounds how much a matrix and its transpose stretch vectors. -/
lemma big_frob {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) : Big ‖M‖ M := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (nm_nonneg _))
    rw [mul_pow, frob_sq, nm_sum, nm_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    change (∑ j, M i j * x j) ^ 2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (nm_nonneg _))
    rw [mul_pow, frob_sq, nm_sum, nm_sum, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    change (∑ i, M i j * y i) ^ 2 ≤ _
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

variable {r m w : ℕ} (p : Plan r m w) {n d : ℕ}

/-- The vector which is orthogonalized for left direction `k`. -/
def rawL (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : Fin n → ℝ :=
  p.rows ω (fun l => M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1) k

/-- The vector which is orthogonalized for right direction `k`. -/
def rawR (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : Fin d → ℝ :=
  Mᵀ *ᵥ (p.dirs ω M k).1

/-- No vector which the algorithm normalizes is short, and it finds a frame. -/
structure Firm (c : ℝ) (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) : Prop where
  left : ∀ k < (m + 1) * w, w ≤ k → p.φ k ≠ 0 →
    c * √n ≤ nm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k))
  right : ∀ k < (m + 1) * w, w ≤ k → p.φ k ≠ 0 →
    c * √n ≤ nm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k))
  whole : (p.combine fun k => (p.dirs ω M k).2)ᵀ * (p.combine fun k => (p.dirs ω M k).2) = 1

lemma left_eq (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) {k : ℕ} (hk : w ≤ k) :
    (p.dirs ω M k).1 = nrm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k)) := by
  rw [p.dirs_left, if_neg (by omega), gs_past]; rfl

lemma right_eq (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) {k : ℕ} (hk : w ≤ k) :
    (p.dirs ω M k).2 = nrm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k)) := by
  rw [p.dirs_right, if_neg (by omega), gs_past]; rfl

lemma left_le (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : nm (p.dirs ω M k).1 ≤ 1 := by
  by_cases hk : k < w
  · rw [p.dirs_left, if_pos hk, nm_zero]; exact zero_le_one
  · rw [left_eq p ω M (by omega)]; exact nrm_le _

lemma right_le (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : nm (p.dirs ω M k).2 ≤ 1 := by
  rw [p.dirs_right, gs_past]; exact nrm_le _

/-- The first directions do not depend on the matrix. -/
lemma dirs_first (ω : Fin n → unitInterval) (M M' : Matrix (Fin n) (Fin d) ℝ) {k : ℕ} (hk : k < w) :
    p.dirs ω M k = p.dirs ω M' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine Prod.ext ?_ ?_
    · rw [p.dirs_left, p.dirs_left, if_pos hk, if_pos hk]
    · rw [p.dirs_right, p.dirs_right, if_pos hk, if_pos hk]
      exact gs_congr (fun l hl => by rw [ih l hl (hl.trans hk)]) _

/-- Unused directions vanish. -/
lemma dirs_idle (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) {k : ℕ} (hk : w ≤ k) (h : p.φ k = 0) :
    p.dirs ω M k = 0 := by
  have h1 : rawL p ω M k = 0 := by funext a; simp [rawL, Plan.rows, h]
  have h2 : (p.dirs ω M k).1 = 0 := by
    rw [left_eq p ω M hk, h1, past_zero]; simp [nrm]
  refine Prod.ext h2 ?_
  rw [right_eq p ω M hk, rawR, h2, mulVec_zero, past_zero]; simp [nrm]

lemma rows_le {k : ℕ} {B : ℝ} (hB : ∀ x, |p.φ k x| ≤ B) (ω : Fin n → unitInterval)
    (g : ℕ → Fin n → ℝ) : nm (p.rows ω g k) ≤ B * √n := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [nm_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i, p.rows ω g k i ^ 2 ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The row functions of a narrow plan are Lipschitz in the noise found so far. -/
lemma rows_lip (q : Narrow p) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (ω : Fin n → unitInterval)
    (g g' : ℕ → Fin n → ℝ), nm (p.rows ω g k - p.rows ω g' k) ≤
      K * ∑ l ∈ Finset.range k, nm (g l - g' l) := by
  obtain ⟨K, hK⟩ := q.lip k
  refine ⟨K, K.2, fun n ω g g' => ?_⟩
  have h2 : ∀ a : Fin n, (p.rows ω g k - p.rows ω g' k) a ^ 2 ≤
      (K : ℝ) ^ 2 * ∑ l ∈ Finset.range k, (g l a - g' l a) ^ 2 := by
    intro a
    have S0 : 0 ≤ ∑ l ∈ Finset.range k, (g l a - g' l a) ^ 2 :=
      Finset.sum_nonneg fun l _ => sq_nonneg _
    have h3 : dist (trim (k / w * w) fun l : Fin ((m + 1) * w) => g l a)
        (trim (k / w * w) fun l : Fin ((m + 1) * w) => g' l a) ≤
          √(∑ l ∈ Finset.range k, (g l a - g' l a) ^ 2) := by
      refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun l => ?_
      unfold trim
      split_ifs with h
      · rw [Real.dist_eq]
        refine Real.abs_le_sqrt ?_
        exact Finset.single_le_sum (f := fun l => (g l a - g' l a) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_range.2 (h.trans_le (Nat.div_mul_le_self k w)))
      · rw [dist_self]; exact Real.sqrt_nonneg _
    have h4 := hK.dist_le_mul (ω a, trim (k / w * w) fun l : Fin ((m + 1) * w) => g l a)
      (ω a, trim (k / w * w) fun l : Fin ((m + 1) * w) => g' l a)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 K.2)
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs, mul_pow, Real.sq_sqrt S0] at h6
    exact h6
  have h7 : nm (p.rows ω g k - p.rows ω g' k) ^ 2 ≤
      ((K : ℝ) * ∑ l ∈ Finset.range k, nm (g l - g' l)) ^ 2 := by
    rw [nm_sum, mul_pow]
    refine (Finset.sum_le_sum fun a _ => h2 a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine le_trans (Finset.sum_le_sum fun l _ => le_of_eq ?_)
      (Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => nm_nonneg _)
    rw [nm_sum]; rfl
  exact le_of_sq_le_sq h7 (mul_nonneg K.2 (Finset.sum_nonneg fun _ _ => nm_nonneg _))

/-- Every direction is a Lipschitz function of the matrix, with a constant of order `1/√n`, as long
as the first matrix is firm. The constant does not depend on the size. -/
theorem dirs_lip (q : Narrow p) {L D c : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hc : 0 < c) (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n d : ℕ, 0 < n → √d ≤ D * √n → ∀ (ω : Fin n → unitInterval)
      (M M' : Matrix (Fin n) (Fin d) ℝ) (e : ℝ), 0 ≤ e → Big (L * √n) M → Big (L * √n) M' →
      Big e (M - M') → Firm p c ω M → ∀ k < N, k < (m + 1) * w →
        nm ((p.dirs ω M k).1 - (p.dirs ω M' k).1) ≤ A * (e / √n) ∧
          nm ((p.dirs ω M k).2 - (p.dirs ω M' k).2) ≤ A * (e / √n) := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨A, A0, h⟩ := ih
    obtain ⟨B, hB⟩ := p.bdd N
    have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0))
    obtain ⟨K, K0, hK⟩ := rows_lip p q N
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = K * (N * (1 + (L + D) * A)) := ⟨_, rfl⟩
    have R0 : 0 ≤ R := by rw [hR]; positivity
    obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = 2 * ((1 + N) * R + 2 * B * (N * A)) / c := ⟨_, rfl⟩
    have A10 : 0 ≤ A1 := by rw [hA1]; positivity
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + L * A1 := ⟨_, rfl⟩
    have S0 : 0 ≤ S := by rw [hS]; positivity
    obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = 2 * ((1 + N) * S + 2 * L * (N * A)) / c := ⟨_, rfl⟩
    refine ⟨max A (max A1 A2), A0.trans (le_max_left _ _), fun n d hn hd ω M M' e e0 hM hM' hclose
      hf k hk hk' => ?_⟩
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = e / √n := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by rw [ht]; positivity
    have est : e = t * √n := by rw [ht, div_mul_cancel₀ _ hs.ne']
    rw [← ht]
    have old : ∀ l < N, l < (m + 1) * w → nm ((p.dirs ω M l).1 - (p.dirs ω M' l).1) ≤ A * t ∧
        nm ((p.dirs ω M l).2 - (p.dirs ω M' l).2) ≤ A * t := fun l hl hl' => by
      rw [ht]; exact h n d hn hd ω M M' e e0 hM hM' hclose hf l hl hl'
    have big : 0 ≤ max A (max A1 A2) * t := mul_nonneg (A0.trans (le_max_left _ _)) t0
    have m0 : A ≤ max A (max A1 A2) := le_max_left _ _
    have m1 : A1 ≤ max A (max A1 A2) := (le_max_left _ _).trans (le_max_right _ _)
    have m2 : A2 ≤ max A (max A1 A2) := (le_max_right _ _).trans (le_max_right _ _)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | hEq
    · exact ⟨(old k hlt hk').1.trans (mul_le_mul_of_nonneg_right m0 t0),
        (old k hlt hk').2.trans (mul_le_mul_of_nonneg_right m0 t0)⟩
    subst k
    by_cases hw : N < w
    · simp only [dirs_first p ω M M' hw, sub_self, nm_zero]
      exact ⟨big, big⟩
    rw [not_lt] at hw
    by_cases h0 : p.φ N = 0
    · simp only [dirs_idle p ω M hw h0, dirs_idle p ω M' hw h0, Prod.fst_zero, Prod.snd_zero,
        sub_self, nm_zero]
      exact ⟨big, big⟩
    have idx : ∀ l < N, l < (m + 1) * w := fun l hl => hl.trans hk'
    have sum1 : ∑ l ∈ Finset.range N, nm ((p.dirs ω M l).1 - (p.dirs ω M' l).1) ≤ N * (A * t) := by
      refine (Finset.sum_le_sum fun l hl => (old l (Finset.mem_range.1 hl)
        (idx l (Finset.mem_range.1 hl))).1).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have sum2 : ∑ l ∈ Finset.range N, nm ((p.dirs ω M l).2 - (p.dirs ω M' l).2) ≤ N * (A * t) := by
      refine (Finset.sum_le_sum fun l hl => (old l (Finset.mem_range.1 hl)
        (idx l (Finset.mem_range.1 hl))).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- the noise found before
    have noise : ∀ l < N, nm ((M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1) -
        (M' *ᵥ (p.dirs ω M' l).2 - √d • (p.dirs ω M' l).1)) ≤ (1 + (L + D) * A) * e := by
      intro l hl
      obtain ⟨i1, i2⟩ := old l hl (idx l hl)
      have h4 : nm (p.dirs ω M l).2 ≤ 1 := right_le p _ _ _
      revert i1 i2 h4
      generalize (p.dirs ω M l).2 = v
      generalize (p.dirs ω M' l).2 = v'
      generalize (p.dirs ω M l).1 = b
      generalize (p.dirs ω M' l).1 = b'
      intro i1 i2 h4
      have h2 : (M *ᵥ v - √d • b) - (M' *ᵥ v' - √d • b') =
          (M *ᵥ v - M' *ᵥ v') - √d • (b - b') := by rw [smul_sub]; abel
      rw [h2]
      refine (nm_sub_le _ _).trans ?_
      rw [nm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h3 := image_near hclose.fwd hM'.fwd v v'
      have h5 := mul_le_mul_of_nonneg_left h4 e0
      have h6 := mul_le_mul_of_nonneg_left i2 (mul_nonneg hL hs.le)
      have h7 := mul_le_mul hd i1 (nm_nonneg _) (mul_nonneg hD hs.le)
      calc _ ≤ (e + L * √n * (A * t)) + D * √n * (A * t) := by linarith
        _ = _ := by rw [est]; ring
    have raw : nm (rawL p ω M N - rawL p ω M' N) ≤ R * e := by
      refine (hK n ω _ _).trans ?_
      have h1 := Finset.sum_le_sum (s := Finset.range N) fun l hl => noise l (Finset.mem_range.1 hl)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      refine (mul_le_mul_of_nonneg_left h1 K0).trans (le_of_eq ?_)
      rw [hR]; ring
    have one : nm ((p.dirs ω M N).1 - (p.dirs ω M' N).1) ≤ A1 * t := by
      have firm := hf.left N hk' hw h0
      have pos : 0 < nm (past N (fun l => (p.dirs ω M l).1) (rawL p ω M N)) :=
        (mul_pos hc hs).trans_le firm
      rw [left_eq p ω M hw, left_eq p ω M' hw]
      refine (nrm_near pos _).trans ?_
      have h1 := past_near (k := N) (b := fun l => (p.dirs ω M l).1)
        (b' := fun l => (p.dirs ω M' l).1) (fun l _ => left_le p _ _ _)
        (fun l _ => left_le p _ _ _) (rawL p ω M N) (rawL p ω M' N)
      have r1 : nm (rawL p ω M N) ≤ B * √n := rows_le p hB _ _
      have r2 : nm (rawL p ω M' N) ≤ B * √n := rows_le p hB _ _
      have h2 : (1 + (N : ℝ)) * nm (rawL p ω M N - rawL p ω M' N) +
          (nm (rawL p ω M N) + nm (rawL p ω M' N)) *
            ∑ l ∈ Finset.range N, nm ((p.dirs ω M l).1 - (p.dirs ω M' l).1) ≤
          ((1 + N) * R + 2 * B * (N * A)) * e := by
        refine (add_le_add (mul_le_mul_of_nonneg_left raw (by positivity))
          (mul_le_mul (add_le_add r1 r2) sum1 (Finset.sum_nonneg fun _ _ => nm_nonneg _)
            (by positivity))).trans (le_of_eq ?_)
        rw [est]; ring
      have h3 := h1.trans h2
      rw [div_le_iff₀ pos]
      refine (mul_le_mul_of_nonneg_left h3 zero_le_two).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left firm (mul_nonneg A10 t0))
      rw [hA1, est]; field_simp
    have two : nm ((p.dirs ω M N).2 - (p.dirs ω M' N).2) ≤ A2 * t := by
      have firm := hf.right N hk' hw h0
      have pos : 0 < nm (past N (fun l => (p.dirs ω M l).2) (rawR p ω M N)) :=
        (mul_pos hc hs).trans_le firm
      have z : ∀ M : Matrix (Fin n) (Fin d) ℝ, Big (L * √n) M → nm (rawR p ω M N) ≤ L * √n :=
        fun M hM => (hM.bwd _).trans (mul_le_of_le_one_right (mul_nonneg hL hs.le)
          (left_le p _ _ _))
      have diff : nm (rawR p ω M N - rawR p ω M' N) ≤ S * e := by
        have h3 := image_near (A := Mᵀ) (A' := M'ᵀ) (e := e) (K := L * √n)
          (fun x => by rw [← transpose_sub]; exact hclose.bwd x) hM'.bwd
          (p.dirs ω M N).1 (p.dirs ω M' N).1
        have h4 := mul_le_mul_of_nonneg_left (left_le p ω M N) e0
        have h5 := mul_le_mul_of_nonneg_left one (mul_nonneg hL hs.le)
        refine h3.trans ?_
        calc _ ≤ e + L * √n * (A1 * t) := by linarith
          _ = _ := by rw [hS, est]; ring
      rw [right_eq p ω M hw, right_eq p ω M' hw]
      refine (nrm_near pos _).trans ?_
      have h1 := past_near (k := N) (b := fun l => (p.dirs ω M l).2)
        (b' := fun l => (p.dirs ω M' l).2) (fun l _ => right_le p _ _ _)
        (fun l _ => right_le p _ _ _) (rawR p ω M N) (rawR p ω M' N)
      have h2 : (1 + (N : ℝ)) * nm (rawR p ω M N - rawR p ω M' N) +
          (nm (rawR p ω M N) + nm (rawR p ω M' N)) *
            ∑ l ∈ Finset.range N, nm ((p.dirs ω M l).2 - (p.dirs ω M' l).2) ≤
          ((1 + N) * S + 2 * L * (N * A)) * e := by
        refine (add_le_add (mul_le_mul_of_nonneg_left diff (by positivity))
          (mul_le_mul (add_le_add (z M hM) (z M' hM')) sum2
            (Finset.sum_nonneg fun _ _ => nm_nonneg _) (by positivity))).trans (le_of_eq ?_)
        rw [est]; ring
      have h3 := h1.trans h2
      rw [div_le_iff₀ pos]
      refine (mul_le_mul_of_nonneg_left h3 zero_le_two).trans ?_
      have A20 : 0 ≤ A2 := by rw [hA2]; positivity
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left firm (mul_nonneg A20 t0))
      rw [hA2, est]; field_simp
    exact ⟨one.trans (mul_le_mul_of_nonneg_right m1 t0),
      two.trans (mul_le_mul_of_nonneg_right m2 t0)⟩

lemma combine_near (v v' : ℕ → Fin d → ℝ) : ‖p.combine v - p.combine v'‖ ≤
    ∑ k ∈ Finset.range ((m + 1) * w), nm (v k - v' k) * nm (p.c k) := by
  have h1 : p.combine v - p.combine v' = ∑ k ∈ Finset.range ((m + 1) * w),
      vecMulVec (v k - v' k) (p.c k) := by
    ext a s
    rw [Matrix.sub_apply, Matrix.sum_apply]
    simp only [Plan.combine, vecMulVec_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  have h2 : ‖vecMulVec (v k - v' k) (p.c k)‖ ^ 2 = (nm (v k - v' k) * nm (p.c k)) ^ 2 := by
    rw [frob_sq, mul_pow, nm_sum, nm_sum, Finset.sum_mul_sum]
    simp only [vecMulVec_apply, mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (nm_nonneg _) (nm_nonneg _)) two_ne_zero).1 h2

/-- **The algorithm of a narrow plan is Lipschitz**, with a constant of order `1/√n` which does not
depend on the size, on matrices of bounded norm for which it does not normalize a short vector. -/
theorem finish_lip (q : Narrow p) {L D c : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n d : ℕ, 0 < n → √d ≤ D * √n → ∀ (ω : Fin n → unitInterval)
      (M M' : Matrix (Fin n) (Fin d) ℝ) (e : ℝ), 0 ≤ e → Big (L * √n) M → Big (L * √n) M' →
      Big e (M - M') → Firm p c ω M → Firm p c ω M' →
        ‖(p.finish fun k => (p.dirs ω M k).2) - p.finish fun k => (p.dirs ω M' k).2‖ ≤
          C * (e / √n) := by
  obtain ⟨A, A0, h⟩ := dirs_lip p q hL hD hc ((m + 1) * w)
  refine ⟨A * ∑ k ∈ Finset.range ((m + 1) * w), nm (p.c k),
    mul_nonneg A0 (Finset.sum_nonneg fun _ _ => nm_nonneg _),
    fun n d hn hd ω M M' e e0 hM hM' hclose hf hf' => ?_⟩
  rw [Plan.finish, Plan.finish, if_pos hf.whole, if_pos hf'.whole]
  refine (combine_near p _ _).trans ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  refine (mul_le_mul_of_nonneg_right (h n d hn hd ω M M' e e0 hM hM' hclose hf k hk' hk').2
    (nm_nonneg _)).trans (le_of_eq ?_)
  ring

end

end Access.Near

#print axioms Access.Near.big_frob
#print axioms Access.Near.rows_lip
#print axioms Access.Near.dirs_lip
#print axioms Access.Near.finish_lip
