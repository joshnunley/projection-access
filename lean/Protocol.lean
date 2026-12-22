import Coupled
import Survey
import Stretch
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Protocol.lean.
/-! The machine as a procedure with matrix products. A round has one forward product, for the column direction that is known
too well, and one backward product, for the row direction. The replies and the seed give the states of the machine back. -/
open MeasureTheory ProbabilityTheory WithLp Set Filter Matrix
open scoped RealInnerProductSpace Topology ENNReal
open Access (Procedure Reply)
open Access.Exposure
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {n d : ℕ}

section change

/-- A vector of entries as a matrix. -/
def mat (b : Mx n d) : Matrix (Fin n) (Fin d) ℝ := fun i l => b (i, l)
/-- A matrix as a vector of entries. -/
def unmat (A : Matrix (Fin n) (Fin d) ℝ) : Mx n d := toLp 2 fun x => A x.1 x.2

theorem mat_meas : Measurable (mat : Mx n d → Matrix (Fin n) (Fin d) ℝ) :=
  measurable_matrix fun i l => (EuclideanSpace.proj (𝕜 := ℝ) (i, l)).continuous.measurable
theorem unmat_meas : Measurable (unmat : Matrix (Fin n) (Fin d) ℝ → Mx n d) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun x => measurable_entry measurable_id x.1 x.2)

theorem mat_sub (a b : Mx n d) : mat (a - b) = mat a - mat b := rfl

theorem inner_unmat (A : Matrix (Fin n) (Fin d) ℝ) (b : Mx n d) : ⟪unmat A, b⟫ = Multi.answer A (mat b) := by
  rw [Multi.answer_sum, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by simp [unmat, mat, mul_comm]

/-- The standard Gaussian law on vectors of entries is the law of a matrix with independent entries. -/
theorem mat_law : (stdGaussian (Mx n d)).map mat = gmat (Fin n) (Fin d) := by
  obtain ⟨f, hf⟩ : ∃ f : Mx n d → Fin n → Fin d → ℝ, f = mat := ⟨_, rfl⟩
  have hm : Measurable f := by rw [hf]; exact mat_meas
  have h0 : (stdGaussian (Mx n d)).map f = gm (Fin n) (Fin d) → (stdGaussian (Mx n d)).map mat = gmat (Fin n) (Fin d) := by rw [hf]; exact id
  refine h0 ?_
  have : IsProbabilityMeasure ((stdGaussian (Mx n d)).map f) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ext_char fun a => ?_
  have h1 := integral_map (μ := stdGaussian (Mx n d)) hm.aemeasurable (continuous_char a).aestronglyMeasurable
  refine h1.trans ?_
  have h2 := charFun_stdGaussian (unmat a : Mx n d)
  rw [charFun_apply] at h2
  have e (b : Mx n d) : (∑ i, f b i ⬝ᵥ a i : ℝ) = ⟪b, unmat a⟫ := by
    rw [hf]
    rw [real_inner_comm, PiLp.inner_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by simp [unmat, mat]
  simp_rw [e]
  rw [h2]
  have h3 := char_gm a
  refine Eq.trans ?_ h3.symm
  congr 3
  have h4 : ‖(unmat a : Mx n d)‖ ^ 2 = ∑ i, a i ⬝ᵥ a i := by
    rw [← real_inner_self_eq_norm_sq, ← e, hf]; rfl
  rw [← h4]; norm_cast

/-- A vector as a matrix with one column. -/
def column {m : ℕ} (v : Vc m) : Matrix (Fin m) (Fin 1) ℝ := fun i _ => v i
/-- A matrix with one column as a vector. -/
def uncol {m : ℕ} (M : Matrix (Fin m) (Fin 1) ℝ) : Vc m := toLp 2 fun i => M i 0

theorem column_meas {m : ℕ} : Measurable (column : Vc m → Matrix (Fin m) (Fin 1) ℝ) :=
  measurable_matrix fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
theorem uncol_meas {m : ℕ} : Measurable (uncol : Matrix (Fin m) (Fin 1) ℝ → Vc m) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => measurable_entry measurable_id i 0)

theorem act_col (p : Vc n →L[ℝ] Vc n) (z : Vc d) (b : Mx n d) : act p (dyad z z) b = ten (p (uncol (mat b * column z))) z := by
  rw [act_dyad_right, ten_map_left]; rfl

theorem act_row (w : Vc n) (r : Vc d →L[ℝ] Vc d) (b : Mx n d) : act (dyad w w) r b = ten w (r (uncol ((mat b)ᵀ * column w))) := by
  rw [act_dyad_left, ten_map_right]; rfl

/-- A bound for all pairs of unit vectors bounds the operator norm. -/
theorem big_of {K : ℝ} (hK : 0 ≤ K) {b : Mx n d} (h : ∀ (u : Vc n) (v : Vc d), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪ten u v, b⟫ ≤ K) : Simulate.Big K (mat b) := by
  have h1 (u : Vc n) (v : Vc d) : ⟪ten u v, b⟫ ≤ K * ‖u‖ * ‖v‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hu' := norm_pos_iff.2 hu
    have hv' := norm_pos_iff.2 hv
    have h2 := h (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne'])
    rw [ten_smul_left, ten_smul_right, real_inner_smul_left, real_inner_smul_left, ← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)] at h2
    linarith
  have e1 (u : Fin n → ℝ) (v : Fin d → ℝ) : ⟪ten (toLp 2 u) (toLp 2 v), b⟫ = u ⬝ᵥ (mat b *ᵥ v) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ten_apply, RCLike.inner_apply, conj_trivial, mat]; ring
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have h2 := h1 (toLp 2 (mat b *ᵥ x)) (toLp 2 x)
    rw [e1, ← Simulate.nm_sq] at h2
    change _ ≤ K * Simulate.nm (mat b *ᵥ x) * Simulate.nm x at h2
    rcases eq_or_lt_of_le (Simulate.nm_nonneg (mat b *ᵥ x)) with h0 | h0
    · rw [← h0]; exact mul_nonneg hK (Simulate.nm_nonneg _)
    · exact le_of_mul_le_mul_right (by nlinarith) h0
  · have h2 := h1 (toLp 2 y) (toLp 2 ((mat b)ᵀ *ᵥ y))
    rw [e1, dotProduct_mulVec, ← mulVec_transpose, ← Simulate.nm_sq] at h2
    change _ ≤ K * Simulate.nm y * Simulate.nm ((mat b)ᵀ *ᵥ y) at h2
    rcases eq_or_lt_of_le (Simulate.nm_nonneg ((mat b)ᵀ *ᵥ y)) with h0 | h0
    · rw [← h0]; exact mul_nonneg hK (Simulate.nm_nonneg _)
    · exact le_of_mul_le_mul_right (by nlinarith) h0
end change

namespace Setup
variable (R : Setup n d)

/-- The revealed part of the second matrix, read from the replies. -/
def shown (h : Reply n d 1) (i : ℕ) (s : St n d) : Mx n d :=
  if i % (R.k + 2) < R.k then 0 else if i % (R.k + 2) = R.k then ten (s.p (uncol (h.1 (i / (R.k + 2))))) (s.zp R.h)
    else ten (s.wp R.h) (s.r (uncol (h.2 (i / (R.k + 2)))))

theorem shown_eq {i : ℕ} (hi : i < R.T) (h : Reply n d 1) (s : St n d) (y : Pr n d) (g : Mx n d)
    (h1 : i % (R.k + 2) = R.k → h.1 (i / (R.k + 2)) = mat g * column (s.zp R.h)) (h2 : i % (R.k + 2) = R.k + 1 → h.2 (i / (R.k + 2)) = (mat g)ᵀ * column (s.wp R.h)) :
    R.shown h i s = s.P g - (R.tick i s y).P g := by
  have hm := Nat.mod_lt i (by omega : R.k + 2 > 0)
  unfold shown tick
  rw [if_pos hi]
  split_ifs with a b
  · unfold ask; split_ifs <;> exact (sub_self _).symm
  · rw [h1 b, ← act_col]
    unfold col
    split_ifs with hz
    · rw [sub_self, hz, act_col, ten_zero_right]
    · change _ = act s.p s.r g - act s.p (s.r - dyad (s.zp R.h) (s.zp R.h)) g
      rw [act_sub_right]; abel
  · rw [h2 (by omega), ← act_row]
    unfold row
    split_ifs with hz
    · rw [sub_self, hz, act_row, ten_zero_left]
    · change _ = act s.p s.r g - act (s.p - dyad (s.wp R.h) (s.wp R.h)) s.r g
      rw [act_sub_left]; abel

/-- The coins of a turn, read from the seed and the replies. -/
def coin (e : R.Sd) (h : Reply n d 1) (i : ℕ) (s : St n d) : Pr n d :=
  if hi : i < R.T + 1 then e ⟨i, hi⟩ + fst₀ (R.shown h i s - (s.P (e ⟨i, hi⟩).fst - (R.tick i s 0).P (e ⟨i, hi⟩).fst)) else 0

/-- The states, read from the seed and the replies. -/
def run (e : R.Sd) (h : Reply n d 1) : ℕ → St n d
  | 0 => start
  | i + 1 => R.tick i (run e h i) (R.coin e h i (run e h i))

theorem run_meas (i : ℕ) : Measurable fun x : R.Sd × Reply n d 1 => R.run x.1 x.2 i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    refine R.tick_meas i ih ?_
    unfold coin
    split_ifs with hi
    · have h1 : Measurable fun x : R.Sd × Reply n d 1 => x.1 ⟨i, hi⟩ :=
        ((measurable_pi_apply _).comp (PiLp.continuous_ofLp 2 _).measurable).comp measurable_fst
      have h2 : Measurable fun x : R.Sd × Reply n d 1 => uncol (x.2.1 (i / (R.k + 2))) :=
        uncol_meas.comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
      have h3 : Measurable fun x : R.Sd × Reply n d 1 => uncol (x.2.2 (i / (R.k + 2))) :=
        uncol_meas.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
      have h4 : Measurable fun x : R.Sd × Reply n d 1 => R.shown x.2 i (R.run x.1 x.2 i) := by
        unfold shown
        split_ifs
        · exact measurable_const
        · exact ten_meas (ap_meas (p_meas ih) h2) (zp_meas ih _)
        · exact ten_meas (wp_meas ih _) (ap_meas (r_meas ih) h3)
      exact h1.add (fst₀.continuous.measurable.comp (h4.sub ((ap_meas (P_meas ih) (pfst_meas h1)).sub
        (ap_meas (P_meas (R.tick_meas i ih measurable_const)) (pfst_meas h1)))))
    · exact measurable_const

/-- The replies up to turn `i` are those of the products with the second matrix. -/
def Right (ξ : ℕ → Cn n d) (h : Reply n d 1) (i : ℕ) : Prop :=
  (∀ t, (R.k + 2) * t + R.k < i → h.1 t = mat (R.G ξ) * column ((R.walk (zs ξ) ((R.k + 2) * t + R.k)).zp R.h)) ∧
  ∀ t, (R.k + 2) * t + (R.k + 1) < i → h.2 t = (mat (R.G ξ))ᵀ * column ((R.walk (zs ξ) ((R.k + 2) * t + (R.k + 1))).wp R.h)

theorem run_eq (ξ : ℕ → Cn n d) {h : Reply n d 1} {i : ℕ} (hi : i ≤ R.T) (H : R.Right ξ h i) : R.run (R.seed ξ) h i = R.walk (zs ξ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h0 := ih (by omega) ⟨fun t ht => H.1 t (by omega), fun t ht => H.2 t (by omega)⟩
    have hd := Nat.div_add_mod i (R.k + 2)
    rw [run, walk, h0]
    congr 1
    unfold coin
    rw [dif_pos (by omega : i < R.T + 1), R.restore ξ ⟨i, by omega⟩]
    have e1 : R.shown h i (R.walk (zs ξ) i) = R.D (zs ξ) i (R.G ξ) := by
      refine R.shown_eq (by omega) h _ (zs ξ i) _ (fun a => ?_) fun a => ?_
      · rw [H.1 (i / (R.k + 2)) (by omega)]; rw [a] at hd; rw [hd]
      · rw [H.2 (i / (R.k + 2)) (by omega)]; rw [a] at hd; rw [hd]
    have e2 (b : Mx n d) : (R.tick i (R.walk (zs ξ) i) 0).P b = (R.walk (zs ξ) (i + 1)).P b := by
      rw [walk, (R.tick_KP i (R.walk (zs ξ) i) 0 (zs ξ i)).2]
    rw [e1, e2]; rfl

/-- The machine as a procedure. It returns nothing: the answers are read from the seed and the replies. -/
def proc : Procedure R.Sd n d 1 0 where
  forward t x := column ((R.run x.1 x.2 ((R.k + 2) * t + R.k)).zp R.h)
  backward t x := column ((R.run x.1 x.2 ((R.k + 2) * t + (R.k + 1))).wp R.h)
  frame _ := 0
  forward_meas _ := column_meas.comp (zp_meas (R.run_meas _) _)
  backward_meas _ := column_meas.comp (wp_meas (R.run_meas _) _)
  frame_meas := measurable_const
  orth _ := by ext i; exact i.elim0

theorem replies_right (ξ : ℕ → Cn n d) {t : ℕ} (ht : t ≤ R.m) : R.Right ξ (R.proc.replies (R.seed ξ) (mat (R.G ξ)) t) ((R.k + 2) * t + R.k) := by
  have mono {a b : ℕ} (hab : (R.k + 2) * a < (R.k + 2) * (b + 1)) : a ≤ b := Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hab)
  induction t with
  | zero => exact ⟨fun t h => by omega, fun t h => by omega⟩
  | succ t ih =>
    have ih := ih (by omega)
    have l0 : (R.k + 2) * (t + 1) = (R.k + 2) * t + (R.k + 2) := by ring
    have l1 := R.T_lt (by omega : t < R.m) (by omega : R.k + 1 < R.k + 2)
    obtain ⟨h, hh⟩ : ∃ h, h = R.proc.replies (R.seed ξ) (mat (R.G ξ)) t := ⟨_, rfl⟩
    rw [← hh] at ih
    have r1 := R.run_eq ξ (by omega) ih
    obtain ⟨h', hh'⟩ : ∃ h', h' = R.proc.ahead t (R.seed ξ) (mat (R.G ξ)) h := ⟨_, rfl⟩
    have a1 : h'.1 = Function.update h.1 t (mat (R.G ξ) * column ((R.walk (zs ξ) ((R.k + 2) * t + R.k)).zp R.h)) := by rw [hh', ← r1]; rfl
    have a2 : h'.2 = h.2 := by rw [hh']; rfl
    have H1 : R.Right ξ h' ((R.k + 2) * t + (R.k + 1)) := by
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · rw [a1]
        rcases eq_or_ne a t with rfl | hne
        · rw [Function.update_self]
        · have := mono (a := a) (b := t) (by omega)
          have h5 : (R.k + 2) * (a + 1) ≤ (R.k + 2) * t := Nat.mul_le_mul_left _ (by omega)
          have h6 : (R.k + 2) * (a + 1) = (R.k + 2) * a + (R.k + 2) := by ring
          rw [Function.update_of_ne hne]; exact ih.1 a (by omega)
      · rw [a2]
        have := mono (a := a) (b := t) (by omega)
        have hne : a ≠ t := by rintro rfl; omega
        have h5 : (R.k + 2) * (a + 1) ≤ (R.k + 2) * t := Nat.mul_le_mul_left _ (by omega)
        have h6 : (R.k + 2) * (a + 1) = (R.k + 2) * a + (R.k + 2) := by ring
        exact ih.2 a (by omega)
    have r2 := R.run_eq ξ l1.le H1
    have b0 : R.proc.replies (R.seed ξ) (mat (R.G ξ)) (t + 1) = R.proc.behind t (R.seed ξ) (mat (R.G ξ)) h' := by rw [hh', hh]; rfl
    have b1 : (R.proc.replies (R.seed ξ) (mat (R.G ξ)) (t + 1)).1 = h'.1 := by rw [b0]; rfl
    have b2 : (R.proc.replies (R.seed ξ) (mat (R.G ξ)) (t + 1)).2 = Function.update h'.2 t ((mat (R.G ξ))ᵀ * column ((R.walk (zs ξ) ((R.k + 2) * t + (R.k + 1))).wp R.h)) := by
      rw [b0, ← r2]; rfl
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [b1]
      have := mono (a := a) (b := t) (by omega)
      have h5 : (R.k + 2) * a ≤ (R.k + 2) * t := Nat.mul_le_mul_left _ this
      exact H1.1 a (by omega)
    · rw [b2]
      rcases eq_or_ne a t with rfl | hne
      · rw [Function.update_self]
      · have h4 : (R.k + 2) * a < (R.k + 2) * (t + 1) := by omega
        have := mono h4
        have h5 : (R.k + 2) * (a + 1) ≤ (R.k + 2) * t := Nat.mul_le_mul_left _ (by omega)
        have h6 : (R.k + 2) * (a + 1) = (R.k + 2) * a + (R.k + 2) := by ring
        rw [Function.update_of_ne hne]; exact H1.2 a (by omega)

/-- The answers, read from the seed and the replies. -/
def read (x : R.Sd × Reply n d 1) : ℕ → ℝ := (R.run x.1 x.2 R.T).y
theorem read_meas : Measurable R.read := y_meas (R.run_meas _)

/-- **The procedure finds the answers to all questions about the first matrix from products with the second one.** -/
theorem read_eq (ξ : ℕ → Cn n d) : R.read (R.seed ξ, R.proc.replies (R.seed ξ) (mat (R.G ξ)) R.m) = R.reply (R.whole (zs ξ)) R.k := by
  rw [← R.answers]
  exact congrArg St.y (R.run_eq ξ le_rfl (R.replies_right ξ le_rfl))
end Setup
end Simulate
#print axioms Simulate.Setup.read_eq
