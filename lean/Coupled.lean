import Walk
import Cover
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Couple.lean.
/-! The two data matrices. The machine runs on fresh coins. The first matrix is the one whose questions it answers. The
second one is put together from the revealed directions. Both are standard Gaussian, the second one is independent of the
seed, and their difference has a small operator norm. -/
open MeasureTheory ProbabilityTheory WithLp Set Filter
open scoped RealInnerProductSpace Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {n d : ℕ}

/-- The coins of one turn: those of the machine, and a spare matrix. -/
abbrev Cn (n d : ℕ) := WithLp 2 (Pr n d × Mx n d)

/-- The coins of the machine. -/
def zs (ξ : ℕ → Cn n d) : ℕ → Pr n d := fun i => (ξ i).fst

theorem zs_meas : Measurable (zs : (ℕ → Cn n d) → ℕ → Pr n d) := measurable_pi_iff.2 fun i => by
  have h : Measurable fun x : Cn n d => x.fst := (WithLp.prod_continuous_ofLp 2 _ _).measurable.fst
  exact h.comp (measurable_pi_apply i)

theorem snd_meas (i : ℕ) : Measurable fun ξ : ℕ → Cn n d => (ξ i).snd := by
  have h : Measurable fun x : Cn n d => x.snd := (WithLp.prod_continuous_ofLp 2 _ _).measurable.snd
  exact h.comp (measurable_pi_apply i)

theorem pfst_meas {α : Type*} [MeasurableSpace α] {f : α → Pr n d} (hf : Measurable f) : Measurable fun a => (f a).fst :=
  ((WithLp.prod_continuous_ofLp 2 _ _).measurable.fst).comp hf
theorem psnd_meas {α : Type*} [MeasurableSpace α] {f : α → Pr n d} (hf : Measurable f) : Measurable fun a => (f a).snd :=
  ((WithLp.prod_continuous_ofLp 2 _ _).measurable.snd).comp hf

/-- A pair with a spare part, as one vector. -/
def join (v : Pr n d) (b : Mx n d) : Cn n d := toLp 2 (v, b)

theorem inner_join (v : Pr n d) (b : Mx n d) (x : Cn n d) : ⟪join v b, x⟫ = ⟪v, x.fst⟫ + ⟪b, x.snd⟫ := WithLp.prod_inner_apply _ _
theorem norm_join (v : Pr n d) (b : Mx n d) : ‖join v b‖ ^ 2 = ‖v‖ ^ 2 + ‖b‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _

theorem join_meas {α : Type*} [MeasurableSpace α] {v : α → Pr n d} {b : α → Mx n d} (hv : Measurable v) (hb : Measurable b) : Measurable fun a => join (v a) (b a) :=
  (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hv.prodMk hb)

theorem inner_fst₀' (x : Pr n d) (b : Mx n d) : ⟪x, fst₀ b⟫ = ⟪x.fst, b⟫ := by rw [real_inner_comm, inner_fst₀, real_inner_comm]

theorem fst_add (x y : Pr n d) : (x + y).fst = x.fst + y.fst := rfl
theorem fst_sub (x y : Pr n d) : (x - y).fst = x.fst - y.fst := rfl
theorem fst_fst₀ (b : Mx n d) : (fst₀ b).fst = b := rfl

namespace Setup
variable (R : Setup n d)

/-- The part of the matrix revealed in turn `i`. -/
def D (z : ℕ → Pr n d) (i : ℕ) (b : Mx n d) : Mx n d := (R.walk z i).P b - (R.walk z (i + 1)).P b

/-- The new knowledge in turn `i`. -/
def N (z : ℕ → Pr n d) (i : ℕ) (x : Pr n d) : Pr n d := (R.walk z (i + 1)).K x - (R.walk z i).K x

/-- The next state can be found without the coins of the turn, apart from the known part and the answers. -/
theorem tick_KP (i : ℕ) (s : St n d) (y y' : Pr n d) : (R.tick i s y).K = (R.tick i s y').K ∧ (R.tick i s y).P = (R.tick i s y').P := by
  unfold tick
  split_ifs
  · unfold ask; split_ifs <;> exact ⟨rfl, rfl⟩
  · unfold col; split_ifs <;> exact ⟨rfl, rfl⟩
  · unfold row; split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem D_past {i : ℕ} {z z' : ℕ → Pr n d} (h : ∀ l < i, z l = z' l) (b : Mx n d) : R.D z i b = R.D z' i b := by
  unfold D
  rw [walk, walk, R.walk_past h, (R.tick_KP i (R.walk z' i) (z i) (z' i)).2]
theorem N_past {i : ℕ} {z z' : ℕ → Pr n d} (h : ∀ l < i, z l = z' l) (x : Pr n d) : R.N z i x = R.N z' i x := by
  unfold N
  rw [walk, walk, R.walk_past h, (R.tick_KP i (R.walk z' i) (z i) (z' i)).1]

section
variable {α : Type*} [MeasurableSpace α] {z : α → ℕ → Pr n d} (hz : Measurable z)
include hz

theorem D_meas (i : ℕ) {b : α → Mx n d} (hb : Measurable b) : Measurable fun a => R.D (z a) i (b a) :=
  (ap_meas (P_meas (R.walk_meas hz i)) hb).sub (ap_meas (P_meas (R.walk_meas hz (i + 1))) hb)
theorem N_meas (i : ℕ) {x : α → Pr n d} (hx : Measurable x) : Measurable fun a => R.N (z a) i (x a) :=
  (ap_meas (K_meas (R.walk_meas hz (i + 1))) hx).sub (ap_meas (K_meas (R.walk_meas hz i)) hx)
theorem whole_meas : Measurable fun a => R.whole (z a) := x_meas (R.walk_meas hz _)
end

section
variable (z : ℕ → Pr n d) (i : ℕ)

theorem D_add (b b' : Mx n d) : R.D z i (b + b') = R.D z i b + R.D z i b' := by unfold D; rw [map_add, map_add]; abel
theorem D_sub (b b' : Mx n d) : R.D z i (b - b') = R.D z i b - R.D z i b' := by unfold D; rw [map_sub, map_sub]; abel
theorem D_sym (b b' : Mx n d) : ⟪R.D z i b, b'⟫ = ⟪b, R.D z i b'⟫ := (R.chain z).Dsym i b b'
theorem N_sym (x y : Pr n d) : ⟪R.N z i x, y⟫ = ⟪x, R.N z i y⟫ := (R.chain z).Nsym i x y
theorem D_idem (b : Mx n d) : R.D z i (R.D z i b) = R.D z i b := by
  have C := R.chain z
  unfold D
  rw [map_sub, map_sub, C.Pidem, C.Pdown, C.Pidem, C.Ple' (Nat.le_succ i)]; abel
end

/-- The first data matrix. -/
def X (ξ : ℕ → Cn n d) : Mx n d := R.c • (R.whole (zs ξ)).fst + R.s₀ • (R.whole (zs ξ)).snd
/-- The second data matrix. -/
def G (ξ : ℕ → Cn n d) : Mx n d := ∑ i ∈ Finset.range (R.T + 1), R.D (zs ξ) i (zs ξ i).fst

/-- The seeds of all turns. -/
abbrev Sd := PiLp 2 fun _ : Fin (R.T + 1) => Pr n d

/-- The seed: the coins of the machine, with the revealed part replaced by the spare matrix. -/
def seed (ξ : ℕ → Cn n d) : R.Sd := toLp 2 fun i => zs ξ i + fst₀ (R.D (zs ξ) i ((ξ i).snd - (zs ξ i).fst))

theorem X_meas : Measurable R.X :=
  ((pfst_meas (R.whole_meas zs_meas)).const_smul R.c).add ((psnd_meas (R.whole_meas zs_meas)).const_smul R.s₀)

theorem z_meas (i : ℕ) : Measurable fun ξ : ℕ → Cn n d => zs ξ i := (measurable_pi_apply i).comp zs_meas

theorem G_meas : Measurable R.G := Finset.measurable_sum _ fun i _ => R.D_meas zs_meas i (pfst_meas (z_meas i))

theorem seed_meas : Measurable R.seed := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  exact (z_meas i).add (fst₀.continuous.measurable.comp (R.D_meas zs_meas i ((snd_meas i).sub (pfst_meas (z_meas i)))))

theorem inner_X (b : Mx n d) (ξ : ℕ → Cn n d) : ⟪b, R.X ξ⟫ = ∑ i ∈ Finset.range (R.T + 1), ⟪R.N (zs ξ) i (tilt R.c R.s₀ b), zs ξ i⟫ := by
  rw [X, ← inner_tilt, whole, R.walk_x, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (R.N_sym _ i _ _).symm

theorem inner_G (b : Mx n d) (ξ : ℕ → Cn n d) : ⟪b, R.G ξ⟫ = ∑ i ∈ Finset.range (R.T + 1), ⟪fst₀ (R.D (zs ξ) i b), zs ξ i⟫ := by
  rw [G, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_fst₀, R.D_sym]

theorem zs_past {i : ℕ} {ξ ζ : ℕ → Cn n d} (h : ∀ l < i, ξ l = ζ l) : ∀ l < i, zs ξ l = zs ζ l := fun l hl => by unfold zs; rw [h l hl]

/-- **The first data matrix is standard Gaussian.** -/
theorem X_law : (coins (Cn n d)).map R.X = stdGaussian (Mx n d) := by
  refine law_one R.X_meas (R.T + 1) fun b => ⟨fun i ξ => join (R.N (zs ξ) i (tilt R.c R.s₀ b)) 0, ⟨fun i => ?_, fun i ξ ζ h => ?_⟩, fun ξ => ?_, fun ξ => ?_⟩
  · exact join_meas (R.N_meas zs_meas i measurable_const) measurable_const
  · rw [R.N_past (zs_past h)]
  · rw [inner_X]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_join, inner_zero_left, add_zero]; rfl
  · simp only [norm_join, norm_zero]
    have := (R.chain (zs ξ)).Nsum (tilt R.c R.s₀ b)
    rw [norm_tilt R.sum_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp [N]

/-- The coefficient of the coins of turn `i` in a linear functional of the seed and the second matrix. -/
def coef (b : R.Sd) (g : Mx n d) (i : ℕ) (ξ : ℕ → Cn n d) : Cn n d :=
  if hi : i < R.T + 1 then join (b ⟨i, hi⟩ - fst₀ (R.D (zs ξ) i (b ⟨i, hi⟩).fst) + fst₀ (R.D (zs ξ) i g)) (R.D (zs ξ) i (b ⟨i, hi⟩).fst) else 0

/-- **The second data matrix is standard Gaussian, and independent of the seed.** -/
theorem seed_law : (coins (Cn n d)).map (fun ξ => (R.seed ξ, R.G ξ)) = (stdGaussian R.Sd).prod (stdGaussian (Mx n d)) := by
  refine law_two R.seed_meas R.G_meas (R.T + 1) fun b g => ⟨R.coef b g, ⟨fun i => ?_, fun i ξ ζ h => ?_⟩, fun ξ => ?_, fun ξ => ?_⟩
  · unfold coef
    split_ifs with hi
    · have h1 (c : Mx n d) : Measurable fun ξ : ℕ → Cn n d => R.D (zs ξ) i c := R.D_meas zs_meas i measurable_const
      exact join_meas ((measurable_const.sub (fst₀.continuous.measurable.comp (h1 _))).add (fst₀.continuous.measurable.comp (h1 _))) (h1 _)
    · exact measurable_const
  · unfold coef
    split_ifs with hi
    · rw [R.D_past (zs_past h), R.D_past (zs_past h)]
    · rfl
  · rw [R.inner_G, PiLp.inner_apply, Finset.sum_range, ← Finset.sum_add_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold coef
    rw [dif_pos i.2, inner_join]
    change ⟪b i, zs ξ i + fst₀ (R.D (zs ξ) i ((ξ i).snd - (zs ξ i).fst))⟫ + _ = ⟪b i - fst₀ (R.D (zs ξ) i (b i).fst) + fst₀ (R.D (zs ξ) i g), zs ξ i⟫ + ⟪R.D (zs ξ) i (b i).fst, (ξ i).snd⟫
    rw [inner_add_right, inner_add_left, inner_sub_left, inner_fst₀', inner_fst₀, inner_fst₀, ← R.D_sym, inner_sub_right]; ring
  · rw [PiLp.norm_sq_eq_of_L2, Finset.sum_range]
    have h2 := (R.chain (zs ξ)).Dsum g
    rw [Finset.sum_range] at h2
    rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold coef
    rw [dif_pos i.2, norm_join]
    change ‖b i - fst₀ (R.D (zs ξ) i (b i).fst) + fst₀ (R.D (zs ξ) i g)‖ ^ 2 + ‖R.D (zs ξ) i (b i).fst‖ ^ 2 = ‖b i‖ ^ 2 + ‖R.D (zs ξ) i g‖ ^ 2
    have a1 : ⟪b i - fst₀ (R.D (zs ξ) i (b i).fst), fst₀ (R.D (zs ξ) i g)⟫ = 0 := by
      rw [inner_fst₀', fst_sub, fst_fst₀, ← R.D_sym, R.D_sub, R.D_idem, sub_self, inner_zero_left]
    have a2 : ⟪b i, fst₀ (R.D (zs ξ) i (b i).fst)⟫ = ‖R.D (zs ξ) i (b i).fst‖ ^ 2 := by
      rw [inner_fst₀', ← real_inner_self_eq_norm_sq, R.D_sym, R.D_idem]
    rw [norm_add_sq_real, a1, norm_sub_sq_real, a2, fst₀.norm_map, fst₀.norm_map]; ring

/-- The coins of the machine can be found from the seed and the revealed parts of the second matrix. -/
theorem restore (ξ : ℕ → Cn n d) (i : Fin (R.T + 1)) : zs ξ i = R.seed ξ i + fst₀ (R.D (zs ξ) i (R.G ξ) - R.D (zs ξ) i (R.seed ξ i).fst) := by
  have h1 : R.D (zs ξ) i (R.G ξ) = R.D (zs ξ) i (zs ξ i).fst := (R.chain (zs ξ)).block (fun i => (zs ξ i).fst) i.2
  have h2 : R.seed ξ i = zs ξ i + fst₀ (R.D (zs ξ) i ((ξ i).snd - (zs ξ i).fst)) := rfl
  rw [h1, h2, fst_add, fst_fst₀, R.D_add, R.D_idem, R.D_sub]
  simp only [map_sub, map_add]; abel

section close

/-- The coefficient of the coins of turn `i` in the difference of the two matrices. -/
def lin (z : ℕ → Pr n d) (i : ℕ) : Mx n d →L[ℝ] Pr n d :=
  ((R.walk z (i + 1)).K - (R.walk z i).K).comp (tilt R.c R.s₀) - (fst₀ : Mx n d →ₗᵢ[ℝ] Pr n d).toContinuousLinearMap.comp ((R.walk z i).P - (R.walk z (i + 1)).P)

theorem lin_apply (z : ℕ → Pr n d) (i : ℕ) (b : Mx n d) : R.lin z i b = R.N z i (tilt R.c R.s₀ b) - fst₀ (R.D z i b) := rfl

/-- The realized variance of the difference. -/
def vr (z : ℕ → Pr n d) : Mx n d →L[ℝ] Mx n d := ∑ i ∈ Finset.range (R.T + 1), (ContinuousLinearMap.adjoint (R.lin z i)).comp (R.lin z i)

theorem form_vr (z : ℕ → Pr n d) (b : Mx n d) : form (R.vr z) b = ∑ i ∈ Finset.range (R.T + 1), ‖R.lin z i b‖ ^ 2 := by
  simp only [form, vr, sum_apply, inner_sum, ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem shift_norm (b : Mx n d) : ‖tilt R.c R.s₀ b - fst₀ b‖ ^ 2 = (2 - 2 * R.c) * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_tilt R.sum_one, fst₀.norm_map, inner_tilt_fst, real_inner_self_eq_norm_sq]; ring

theorem form_err (z : ℕ → Pr n d) (b : Mx n d) : form (R.vr z) b ≤ 2 * R.err z b + 2 * ((2 - 2 * R.c) * ‖b‖ ^ 2) := by
  rw [form_vr, ← R.shift_norm]; exact (R.chain z).error_shift (tilt R.c R.s₀) b

theorem form_le (z : ℕ → Pr n d) (b : Mx n d) : form (R.vr z) b ≤ 12 * ‖b‖ ^ 2 := by
  have h1 := R.form_err z b
  have h2 := R.err_le z b
  have h3 := mul_nonneg R.c_pos.le (sq_nonneg ‖b‖)
  linarith

theorem form_col (z : ℕ → Pr n d) (v : Vc d) : ∑ i, form (R.vr z) (ten (unit i) v) ≤ (2 * R.cap + 2 * ((2 - 2 * R.c) * n)) * ‖v‖ ^ 2 := by
  refine (Finset.sum_le_sum fun i _ => R.form_err z _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : ∑ i : Fin n, 2 * ((2 - 2 * R.c) * ‖ten (unit i) v‖ ^ 2) = 2 * ((2 - 2 * R.c) * n) * ‖v‖ ^ 2 := by
    simp only [norm_ten, PiLp.norm_single, norm_one, one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h]; linarith [R.err_col z v]

theorem form_row (z : ℕ → Pr n d) (u : Vc n) : ∑ l, form (R.vr z) (ten u (unit l)) ≤ (2 * R.cap + 2 * ((2 - 2 * R.c) * d)) * ‖u‖ ^ 2 := by
  refine (Finset.sum_le_sum fun i _ => R.form_err z _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : ∑ i : Fin d, 2 * ((2 - 2 * R.c) * ‖ten u (unit i)‖ ^ 2) = 2 * ((2 - 2 * R.c) * d) * ‖u‖ ^ 2 := by
    simp only [norm_ten, PiLp.norm_single, norm_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h]; linarith [R.err_row z u]

theorem lin_meas (i : ℕ) (b : Mx n d) : Measurable fun ξ : ℕ → Cn n d => R.lin (zs ξ) i b := by
  simp only [lin_apply]
  exact (R.N_meas zs_meas i measurable_const).sub (fst₀.continuous.measurable.comp (R.D_meas zs_meas i measurable_const))

theorem diff_exp (b : Mx n d) (ξ : ℕ → Cn n d) : ⟪b, R.X ξ - R.G ξ⟫ - form (R.vr (zs ξ)) b / 2 =
    ∑ i ∈ Finset.range (R.T + 1), (⟪join (R.lin (zs ξ) i b) 0, ξ i⟫ - ‖join (R.lin (zs ξ) i b) 0‖ ^ 2 / 2) := by
  rw [inner_sub_right, R.inner_X, R.inner_G, R.form_vr, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_join, norm_join, inner_zero_left, norm_zero, lin_apply, ← inner_sub_left]
  simp [zs]

theorem diff_pred (b : Mx n d) : Predictable fun i (ξ : ℕ → Cn n d) => join (R.lin (zs ξ) i b) 0 :=
  ⟨fun i => join_meas (R.lin_meas i b) measurable_const, fun i ξ ζ h => by rw [lin_apply, lin_apply, R.N_past (zs_past h), R.D_past (zs_past h)]⟩
end close
end Setup

/-- **The two matrices are close in operator norm.** -/
theorem close {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) : ∃ b > 0, ∃ a > 0, ∀ {N n d : ℕ} (R : Setup n d), 0 < N → (n:ℝ) ≤ C₀ * N → (d:ℝ) ≤ C₀ * N →
    2 * R.cap + 2 * ((2 - 2 * R.c) * (C₀ * N)) ≤ b * N →
      coins (Cn n d) {ξ | ¬ ∀ (u : Vc n) (v : Vc d), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪ten u v, R.X ξ - R.G ξ⟫ ≤ ε * √N} ≤ ENNReal.ofReal (Real.exp (-(a * N))) := by
  obtain ⟨b, hb, a, ha, H⟩ := norm_tail (C₁ := 12) hC₀ (by norm_num) hε
  refine ⟨b, hb, a, ha, fun {N n d} R hN hn hd hR => ?_⟩
  have hc : 0 ≤ 2 - 2 * R.c := by nlinarith [R.sum_one, R.c_pos, R.s_pos, sq_nonneg R.s₀]
  have e1 (b : Mx n d) (ξ : ℕ → Cn n d) := R.diff_exp b ξ
  refine H hN hn hd (Δ := fun ξ => R.X ξ - R.G ξ) (S := fun ξ => R.vr (zs ξ)) (fun b => ?_) (fun b => ?_) (fun ξ b => ?_) (fun ξ b => R.form_le _ b) (fun ξ v => ?_) (fun ξ u => ?_)
  · have h1 := (R.diff_pred b).meas
    simp only [e1]
    fun_prop
  · simp only [e1]; exact (exp_sum (R.diff_pred b) (R.T + 1)).le
  · rw [R.form_vr]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine (R.form_col _ v).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hR) (sq_nonneg _))
    have := mul_le_mul_of_nonneg_left hn hc; linarith
  · refine (R.form_row _ u).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hR) (sq_nonneg _))
    have := mul_le_mul_of_nonneg_left hd hc; linarith
end Simulate
#print axioms Simulate.close
