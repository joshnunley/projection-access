import Pick
import Adaptive
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/State.lean.
/-! The machine that answers scalar questions about a Gaussian matrix. Its state records what is known. It asks a question
only while no direction of the rows or of the columns is known too well. Otherwise it reveals that direction. -/
open MeasureTheory WithLp Set Filter
open scoped RealInnerProductSpace Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {n d : ℕ}

/-- Pairs of matrices. -/
abbrev Pr (n d : ℕ) := WithLp 2 (Mx n d × Mx n d)

/-- The embedding as the first matrix. -/
def fst₀ : Mx n d →ₗᵢ[ℝ] Pr n d where
  toFun b := toLp 2 (b, 0)
  map_add' b c := WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero (0 : Mx n d)).symm)
  map_smul' a b := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero (A := Mx n d) a).symm)
  norm_map' b := by
    change ‖toLp 2 ((b, 0) : Mx n d × Mx n d)‖ = ‖b‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp

theorem inner_fst₀ (b : Mx n d) (x : Pr n d) : ⟪fst₀ b, x⟫ = ⟪b, x.fst⟫ := by
  change ⟪toLp 2 ((b, 0) : Mx n d × Mx n d), x⟫ = _
  rw [WithLp.prod_inner_apply]; change ⟪b, x.fst⟫ + ⟪(0 : Mx n d), x.snd⟫ = _; rw [inner_zero_left, add_zero]

/-- The embedding as a combination of both matrices. -/
def tilt (c s : ℝ) : Mx n d →L[ℝ] Pr n d := LinearMap.toContinuousLinearMap
  { toFun := fun b => toLp 2 (c • b, s • b)
    map_add' := fun b b' => WithLp.ofLp_injective 2 (Prod.ext (smul_add c b b') (smul_add s b b'))
    map_smul' := fun a b => WithLp.ofLp_injective 2 (Prod.ext (smul_comm c a b) (smul_comm s a b)) }

theorem tilt_apply (c s : ℝ) (b : Mx n d) : tilt c s b = toLp 2 (c • b, s • b) := rfl

theorem inner_tilt (c s : ℝ) (b : Mx n d) (x : Pr n d) : ⟪tilt c s b, x⟫ = ⟪b, c • x.fst + s • x.snd⟫ := by
  rw [tilt_apply, WithLp.prod_inner_apply, inner_add_right]
  change ⟪c • b, x.fst⟫ + ⟪s • b, x.snd⟫ = _
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]

theorem norm_tilt {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (b : Mx n d) : ‖tilt c s b‖ = ‖b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), tilt_apply, WithLp.prod_norm_sq_eq_of_L2]
  change ‖c • b‖ ^ 2 + ‖s • b‖ ^ 2 = _
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul, h, one_mul]

/-- What the machine knows: a projection on pairs, one on the span of the questions, the rows and the columns that are not
revealed, the known part of the pair, the numbers of questions and of revealed directions, and the answers. -/
abbrev St (n d : ℕ) := (Pr n d →L[ℝ] Pr n d) × (Mx n d →L[ℝ] Mx n d) × (Vc n →L[ℝ] Vc n) × (Vc d →L[ℝ] Vc d) × Pr n d × ℕ × ℕ × (ℕ → ℝ)

namespace St
abbrev K (s : St n d) := s.1
abbrev q (s : St n d) := s.2.1
abbrev p (s : St n d) := s.2.2.1
abbrev r (s : St n d) := s.2.2.2.1
abbrev x (s : St n d) := s.2.2.2.2.1
abbrev j (s : St n d) := s.2.2.2.2.2.1
abbrev m (s : St n d) := s.2.2.2.2.2.2.1
abbrev y (s : St n d) := s.2.2.2.2.2.2.2

/-- The projection on the matrices of which nothing is revealed. -/
abbrev P (s : St n d) : Mx n d →L[ℝ] Mx n d := act s.p s.r

/-- What is known about a row direction, in the coordinates of the unrevealed columns. -/
def rows (s : St n d) (i : Fin n) (l : Fin d) : Pr n d := s.K (fst₀ (ten (s.p (unit i)) (s.r (unit l))))

/-- A row direction that is known too well, or zero. -/
def wp (h : ℝ) (s : St n d) : Vc n := pick h (marg s.rows) s.p
/-- A column direction that is known too well, or zero. -/
def zp (h : ℝ) (s : St n d) : Vc d := pick h (marg fun l i => s.rows i l) s.r

/-- The state after the known part has grown to the projection `K'`, with the coins `z`. -/
def shift (s : St n d) (K' : Pr n d →L[ℝ] Pr n d) (z : Pr n d) : Pr n d := s.x + (K' z - s.K z)
end St

/-- The empty state. -/
def start : St n d := (0, 0, ContinuousLinearMap.id ℝ _, ContinuousLinearMap.id ℝ _, 0, 0, 0, 0)

open Classical in
/-- Ask the next question if no direction is known too well. -/
def ask (Q : ℕ → (ℕ → ℝ) → Mx n d) (c s₀ h : ℝ) (k : ℕ) (s : St n d) (z : Pr n d) : St n d :=
  if s.wp h = 0 ∧ s.zp h = 0 ∧ s.j < k then
    (grow s.K (tilt c s₀ (Q s.j s.y)), grow s.q (Q s.j s.y), s.p, s.r, s.shift (grow s.K (tilt c s₀ (Q s.j s.y))) z, s.j + 1, s.m,
      Function.update s.y s.j ⟪tilt c s₀ (Q s.j s.y), s.shift (grow s.K (tilt c s₀ (Q s.j s.y))) z⟫)
  else s

/-- The new knowledge when a column direction is revealed. -/
def colK (h : ℝ) (s : St n d) : Pr n d →L[ℝ] Pr n d := growAll s.K (fun i => if hi : i < n then fst₀ (ten (s.p (unit ⟨i, hi⟩)) (s.zp h)) else 0) n
/-- The new knowledge when a row direction is revealed. -/
def rowK (h : ℝ) (s : St n d) : Pr n d →L[ℝ] Pr n d := growAll s.K (fun l => if hl : l < d then fst₀ (ten (s.wp h) (s.r (unit ⟨l, hl⟩))) else 0) d

open Classical in
/-- Reveal a column direction that is known too well. -/
def col (h : ℝ) (s : St n d) (z : Pr n d) : St n d :=
  if s.zp h = 0 then s else (colK h s, s.q, s.p, s.r - dyad (s.zp h) (s.zp h), s.shift (colK h s) z, s.j, s.m + 1, s.y)

open Classical in
/-- Reveal a row direction that is known too well. -/
def row (h : ℝ) (s : St n d) (z : Pr n d) : St n d :=
  if s.wp h = 0 then s else (rowK h s, s.q, s.p - dyad (s.wp h) (s.wp h), s.r, s.shift (rowK h s) z, s.j, s.m + 1, s.y)

/-- Reveal everything. -/
def fin (s : St n d) (z : Pr n d) : St n d := (ContinuousLinearMap.id ℝ _, s.q, 0, s.r, s.shift (ContinuousLinearMap.id ℝ _) z, s.j, s.m, s.y)

section measurability
variable {α : Type*} [MeasurableSpace α]

theorem ap_meas {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {f : α → E →L[ℝ] F} {g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a (g a) :=
  (isBoundedBilinearMap_apply.continuous.measurable).comp (hf.prodMk hg)

theorem ten_meas {u : α → Vc n} {v : α → Vc d} (hu : Measurable u) (hv : Measurable v) : Measurable fun a => ten (u a) (v a) := ten_cont.measurable.comp (hu.prodMk hv)

theorem dyad_meas {m : ℕ} {u : α → Vc m} (hu : Measurable u) : Measurable fun a => dyad (u a) (u a) := by
  have h1 : Measurable fun x : Vc m × Vc m => dyad x.1 x.2 := dyad_cont.measurable
  have h2 := h1.comp (hu.prodMk hu)
  exact h2

theorem update_meas {y : α → ℕ → ℝ} {j : α → ℕ} {g : α → ℝ} (hy : Measurable y) (hj : Measurable j) (hg : Measurable g) : Measurable fun a => Function.update (y a) (j a) (g a) := by
  refine measurable_pi_iff.2 fun i => ?_
  have e : (fun a => Function.update (y a) (j a) (g a) i) = fun a => if j a = i then g a else y a i := by
    funext a; rw [Function.update_apply]; simp only [eq_comm]
  rw [e]
  exact Measurable.ite (hj (measurableSet_singleton i)) hg ((measurable_pi_apply i).comp hy)

variable {s : α → St n d} (hs : Measurable s)
include hs

theorem K_meas : Measurable fun a => (s a).K := measurable_fst.comp hs
theorem q_meas : Measurable fun a => (s a).q := (measurable_fst.comp measurable_snd).comp hs
theorem p_meas : Measurable fun a => (s a).p := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hs
theorem r_meas : Measurable fun a => (s a).r := (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp hs
theorem tail_meas : Measurable fun a => (s a).2.2.2.2 := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp hs
theorem x_meas : Measurable fun a => (s a).x := measurable_fst.comp (tail_meas hs)
theorem j_meas : Measurable fun a => (s a).j := (measurable_fst.comp measurable_snd).comp (tail_meas hs)
theorem m_meas : Measurable fun a => (s a).m := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (tail_meas hs)
theorem y_meas : Measurable fun a => (s a).y := (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (tail_meas hs)

theorem P_meas : Measurable fun a => (s a).P := by
  have h1 : Measurable fun x : (Vc n →L[ℝ] Vc n) × (Vc d →L[ℝ] Vc d) => act x.1 x.2 := act_cont.measurable
  have h2 := h1.comp ((p_meas hs).prodMk (r_meas hs))
  exact h2

theorem rows_meas (i : Fin n) (l : Fin d) : Measurable fun a => (s a).rows i l :=
  ap_meas (K_meas hs) (fst₀.continuous.measurable.comp (ten_meas (ap_meas (p_meas hs) measurable_const) (ap_meas (r_meas hs) measurable_const)))

theorem wp_meas (h : ℝ) : Measurable fun a => (s a).wp h := pick_meas h (marg_meas fun i l => rows_meas hs i l) (p_meas hs)
theorem zp_meas (h : ℝ) : Measurable fun a => (s a).zp h := pick_meas h (marg_meas fun l i => rows_meas hs i l) (r_meas hs)

theorem shift_meas {K' : α → Pr n d →L[ℝ] Pr n d} {z : α → Pr n d} (hK : Measurable K') (hz : Measurable z) : Measurable fun a => (s a).shift (K' a) (z a) :=
  (x_meas hs).add ((ap_meas hK hz).sub (ap_meas (K_meas hs) hz))

theorem colK_meas (h : ℝ) : Measurable fun a => colK h (s a) := by
  refine growAll_meas (K_meas hs) (fun i => ?_) n
  split_ifs with hi
  · exact fst₀.continuous.measurable.comp (ten_meas (ap_meas (p_meas hs) measurable_const) (zp_meas hs h))
  · exact measurable_const

theorem rowK_meas (h : ℝ) : Measurable fun a => rowK h (s a) := by
  refine growAll_meas (K_meas hs) (fun i => ?_) d
  split_ifs with hi
  · exact fst₀.continuous.measurable.comp (ten_meas (wp_meas hs h) (ap_meas (r_meas hs) measurable_const))
  · exact measurable_const

set_option maxHeartbeats 2000000 in
theorem col_meas (h : ℝ) {z : α → Pr n d} (hz : Measurable z) : Measurable fun a => col h (s a) (z a) := by
  classical
  unfold col
  refine Measurable.ite ((zp_meas hs h) (measurableSet_singleton 0)) hs ?_
  exact (colK_meas hs h).prodMk ((q_meas hs).prodMk ((p_meas hs).prodMk (((r_meas hs).sub (dyad_meas (zp_meas hs h))).prodMk
    ((shift_meas hs (colK_meas hs h) hz).prodMk ((j_meas hs).prodMk (((m_meas hs).add_const 1).prodMk (y_meas hs)))))))

set_option maxHeartbeats 2000000 in
theorem row_meas (h : ℝ) {z : α → Pr n d} (hz : Measurable z) : Measurable fun a => row h (s a) (z a) := by
  classical
  unfold row
  refine Measurable.ite ((wp_meas hs h) (measurableSet_singleton 0)) hs ?_
  exact (rowK_meas hs h).prodMk ((q_meas hs).prodMk (((p_meas hs).sub (dyad_meas (wp_meas hs h))).prodMk ((r_meas hs).prodMk
    ((shift_meas hs (rowK_meas hs h) hz).prodMk ((j_meas hs).prodMk (((m_meas hs).add_const 1).prodMk (y_meas hs)))))))

set_option maxHeartbeats 2000000 in
theorem fin_meas {z : α → Pr n d} (hz : Measurable z) : Measurable fun a => fin (s a) (z a) :=
  measurable_const.prodMk ((q_meas hs).prodMk (measurable_const.prodMk ((r_meas hs).prodMk
    ((shift_meas hs measurable_const hz).prodMk ((j_meas hs).prodMk ((m_meas hs).prodMk (y_meas hs)))))))

set_option maxHeartbeats 2000000 in
theorem ask_meas {Q : ℕ → (ℕ → ℝ) → Mx n d} (hQ : ∀ j, Measurable (Q j)) (c s₀ h : ℝ) (k : ℕ) {z : α → Pr n d} (hz : Measurable z) :
    Measurable fun a => ask Q c s₀ h k (s a) (z a) := by
  classical
  have h1 : Measurable fun a => Q (s a).j (s a).y := by
    have : Measurable fun x : ℕ × (ℕ → ℝ) => Q x.1 x.2 := measurable_from_prod_countable_right fun j => hQ j
    exact this.comp ((j_meas hs).prodMk (y_meas hs))
  have h2 : Measurable fun a => tilt c s₀ (Q (s a).j (s a).y) := (tilt c s₀).continuous.measurable.comp h1
  have h3 : Measurable fun a => grow (s a).K (tilt c s₀ (Q (s a).j (s a).y)) := grow_meas.comp ((K_meas hs).prodMk h2)
  have h4 := shift_meas hs h3 hz
  have h5 := update_meas (y_meas hs) (j_meas hs) (h2.inner h4)
  unfold ask
  refine Measurable.ite ?_ ?_ hs
  · exact ((wp_meas hs h) (measurableSet_singleton 0)).inter (((zp_meas hs h) (measurableSet_singleton 0)).inter ((j_meas hs) measurableSet_Iio))
  · exact h3.prodMk ((grow_meas.comp ((q_meas hs).prodMk h1)).prodMk ((p_meas hs).prodMk ((r_meas hs).prodMk (h4.prodMk (((j_meas hs).add_const 1).prodMk ((m_meas hs).prodMk h5))))))
end measurability
end Simulate
#print axioms Simulate.ask_meas
