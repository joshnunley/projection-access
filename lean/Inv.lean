import State
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Inv.lean.
/-! What stays true during the run of the machine. The known part contains what follows from the questions and the revealed
directions, and nothing else. No direction is known much better than the threshold allows. -/
open MeasureTheory WithLp Set Filter
open scoped RealInnerProductSpace Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {n d : ℕ}

theorem ten_map_left (p : Vc n →L[ℝ] Vc n) (u : Vc n) (w : Vc d) : ten (p u) w = ∑ i, u i • ten (p (unit i)) w := by
  conv_lhs => rw [← sum_unit u, map_sum]
  ext y; simp [Finset.sum_mul, mul_assoc]

theorem ten_map_right (r : Vc d →L[ℝ] Vc d) (w : Vc n) (v : Vc d) : ten w (r v) = ∑ l, v l • ten w (r (unit l)) := by
  conv_lhs => rw [← sum_unit v, map_sum]
  ext y; simp [Finset.mul_sum, mul_left_comm]

/-- The pairs about which something can follow from the questions and the revealed directions. -/
def reach (c s₀ : ℝ) (s : St n d) : Submodule ℝ (Pr n d) :=
  LinearMap.range ((tilt c s₀).comp s.q : Mx n d →L[ℝ] Pr n d).toLinearMap ⊔ (LinearMap.ker (s.P : Mx n d →L[ℝ] Mx n d).toLinearMap).map fst₀.toLinearMap

theorem reach_tilt (c s₀ : ℝ) (s : St n d) (a : Mx n d) : tilt c s₀ (s.q a) ∈ reach c s₀ s := Submodule.mem_sup_left ⟨a, rfl⟩
theorem reach_fst (c s₀ : ℝ) (s : St n d) {b : Mx n d} (hb : s.P b = 0) : fst₀ b ∈ reach c s₀ s := Submodule.mem_sup_right ⟨b, hb, rfl⟩

theorem reach_elim {c s₀ : ℝ} {s : St n d} {x : Pr n d} (hx : x ∈ reach c s₀ s) : ∃ a b, x = tilt c s₀ (s.q a) + fst₀ b ∧ s.P b = 0 := by
  obtain ⟨x1, ⟨a, rfl⟩, x2, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  exact ⟨a, b, rfl, hb⟩

theorem reach_mono {c s₀ : ℝ} {s s' : St n d} (h1 : ∀ a, s'.q (s.q a) = s.q a) (h2 : ∀ b, s.P b = 0 → s'.P b = 0) : reach c s₀ s ≤ reach c s₀ s' := fun x hx => by
  obtain ⟨a, b, rfl, hb⟩ := reach_elim hx
  rw [← h1]
  exact Submodule.add_mem _ (reach_tilt c s₀ s' _) (reach_fst c s₀ s' (h2 b hb))

/-- The invariants. -/
structure Inv (c s₀ h : ℝ) (s : St n d) : Prop where
  kP : IsP s.K
  qP : IsP s.q
  pP : IsP s.p
  rP : IsP s.r
  known : ∀ b, s.P b = 0 → s.K (fst₀ b) = fst₀ b
  seen : ∀ a, s.K (tilt c s₀ (s.q a)) = tilt c s₀ (s.q a)
  inside : ∀ x, s.K x ∈ reach c s₀ s
  capR : ∀ u, ∑ l, ‖s.q (ten (s.p u) (s.r (unit l)))‖ ^ 2 ≤ (h / c ^ 2 + 1) * ‖u‖ ^ 2
  capC : ∀ v, ∑ i, ‖s.q (ten (s.p (unit i)) (s.r v))‖ ^ 2 ≤ (h / c ^ 2 + 1) * ‖v‖ ^ 2

theorem inner_tilt_fst (c s₀ : ℝ) (a b : Mx n d) : ⟪tilt c s₀ a, fst₀ b⟫ = c * ⟪a, b⟫ := by
  rw [real_inner_comm, inner_fst₀, real_inner_comm]
  change ⟪c • a, b⟫ = _
  rw [real_inner_smul_left]

namespace Inv
variable {c s₀ h : ℝ} {s : St n d} (I : Inv c s₀ h s)
include I

theorem PP : IsP s.P := act_isP I.pP I.rP

/-- On the unrevealed part, a pair is known at most as well as a multiple of what the questions say. -/
theorem upper (hs : 0 < s₀) (hc : 0 < c) {b : Mx n d} (hb : s.P b = b) : ‖s.K (fst₀ b)‖ ^ 2 ≤ (c / s₀) ^ 2 * ‖s.q b‖ ^ 2 := by
  obtain ⟨a, b', h1, h2⟩ := reach_elim (I.inside (fst₀ b))
  obtain ⟨X, hX⟩ : ∃ X, X = ‖s.K (fst₀ b)‖ := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact norm_nonneg _
  have e1 : ⟪b', b⟫ = 0 := by rw [← hb, ← I.PP.sym, h2, inner_zero_left]
  have e2 : X ^ 2 = c * ⟪s.q a, s.q b⟫ := by
    rw [hX, I.kP.norm_sq, h1, inner_add_left, fst₀.inner_map_map, e1, add_zero, inner_tilt_fst, ← I.qP.sym, I.qP.idem]
  have e3 : s₀ * ‖s.q a‖ ≤ X := by
    refine le_of_sq_le_sq ?_ X0
    have e4 : ‖s.K (fst₀ b)‖ ^ 2 = ‖(s.K (fst₀ b)).fst‖ ^ 2 + ‖(s.K (fst₀ b)).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    have e5 : (s.K (fst₀ b)).snd = s₀ • s.q a := by rw [h1]; exact add_zero _
    rw [hX, e4, e5, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖(s.K (fst₀ b)).fst‖]
  have e6 := real_inner_le_norm (s.q a) (s.q b)
  have e7 : s₀ * X ^ 2 ≤ c * ‖s.q b‖ * X := by
    rw [e2]
    calc s₀ * (c * ⟪s.q a, s.q b⟫) ≤ s₀ * (c * (‖s.q a‖ * ‖s.q b‖)) := by gcongr
      _ = c * ‖s.q b‖ * (s₀ * ‖s.q a‖) := by ring
      _ ≤ _ := by gcongr
  have e8 : X ≤ c / s₀ * ‖s.q b‖ := by
    rcases eq_or_lt_of_le X0 with h0 | h0
    · rw [← h0]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      exact le_of_mul_le_mul_right (by nlinarith) h0
  rw [← hX, ← mul_pow]
  exact pow_le_pow_left₀ X0 e8 2

/-- A pair is known at least as well as the questions say, up to a factor. -/
theorem lower (hc : 0 < c) (hcs : c ^ 2 + s₀ ^ 2 = 1) (b : Mx n d) : ‖s.q b‖ ^ 2 ≤ ‖s.K (fst₀ b)‖ ^ 2 / c ^ 2 := by
  have h1 : c * ‖s.q b‖ ^ 2 = ⟪s.K (fst₀ b), tilt c s₀ (s.q b)⟫ := by
    rw [I.kP.sym, I.seen, real_inner_comm, inner_tilt_fst, ← I.qP.norm_sq]
  have h2 := real_inner_le_norm (s.K (fst₀ b)) (tilt c s₀ (s.q b))
  rw [← h1, norm_tilt hcs] at h2
  have h3 : c * ‖s.q b‖ ≤ ‖s.K (fst₀ b)‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (s.q b)) with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by nlinarith) h0
  rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) h3 2

theorem P_fix (u : Vc n) (v : Vc d) : s.P (ten (s.p u) (s.r v)) = ten (s.p u) (s.r v) := by rw [act_ten, I.pP.idem, I.rP.idem]
end Inv

section margin
variable (s : St n d)

theorem inner_rows (u u' : Vc n) : ⟪u, marg s.rows u'⟫ = ∑ l, ⟪s.K (fst₀ (ten (s.p u) (s.r (unit l)))), s.K (fst₀ (ten (s.p u') (s.r (unit l))))⟫ := by
  rw [inner_marg]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ten_map_left s.p u, ten_map_left s.p u']; simp only [map_sum, map_smul]; rfl

theorem inner_cols (v v' : Vc d) : ⟪v, marg (fun l i => s.rows i l) v'⟫ = ∑ i, ⟪s.K (fst₀ (ten (s.p (unit i)) (s.r v))), s.K (fst₀ (ten (s.p (unit i)) (s.r v')))⟫ := by
  rw [inner_marg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ten_map_right s.r _ v, ten_map_right s.r _ v']; simp only [map_sum, map_smul]; rfl

variable {s}

theorem rows_range (hp : IsP s.p) (x : Vc n) : s.p (marg s.rows x) = marg s.rows x :=
  ext_inner_left ℝ fun u => by rw [← hp.sym, inner_rows, inner_rows, hp.idem]

theorem cols_range (hr : IsP s.r) (x : Vc d) : s.r (marg (fun l i => s.rows i l) x) = marg (fun l i => s.rows i l) x :=
  ext_inner_left ℝ fun u => by rw [← hr.sym, inner_cols, inner_cols, hr.idem]

/-- No row direction is known too well. -/
theorem rows_small {h : ℝ} (hh : 0 < h) (hp : IsP s.p) (h0 : s.wp h = 0) (u : Vc n) : ∑ l, ‖s.K (fst₀ (ten (s.p u) (s.r (unit l))))‖ ^ 2 ≤ h * ‖u‖ ^ 2 := by
  have := pick_zero hh (marg_sym s.rows) (rows_range hp) h0 u
  rw [inner_rows] at this
  simpa only [real_inner_self_eq_norm_sq] using this

theorem cols_small {h : ℝ} (hh : 0 < h) (hr : IsP s.r) (h0 : s.zp h = 0) (v : Vc d) : ∑ i, ‖s.K (fst₀ (ten (s.p (unit i)) (s.r v)))‖ ^ 2 ≤ h * ‖v‖ ^ 2 := by
  have := pick_zero hh (marg_sym fun l i => s.rows i l) (cols_range hr) h0 v
  rw [inner_cols] at this
  simpa only [real_inner_self_eq_norm_sq] using this
end margin

section bessel

/-- The linear functional `v ↦ ⟪g, a vᵀ⟫` has norm at most `|g| |a|`. -/
theorem sum_right (g : Mx n d) (a : Vc n) {r : Vc d →L[ℝ] Vc d} (hr : IsP r) : ∑ l, ⟪g, ten a (r (unit l))⟫ ^ 2 ≤ ‖g‖ ^ 2 * ‖a‖ ^ 2 := by
  let f : Vc d := toLp 2 fun l => ∑ i, g (i, l) * a i
  have h1 (v : Vc d) : ⟪g, ten a v⟫ = ⟪f, v⟫ := by
    simp only [PiLp.inner_apply, ten_apply, RCLike.inner_apply, conj_trivial, f, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 (l : Fin d) : ⟪g, ten a (r (unit l))⟫ = r f l := by rw [h1, ← hr.sym, EuclideanSpace.inner_single_right]; simp
  simp_rw [h2]
  have h3 : ∑ l, r f l ^ 2 = ‖r f‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  rw [h3]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hr.norm_le f) 2).trans ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Real.norm_eq_abs, sq_abs, f]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sum_left (g : Mx n d) (a : Vc d) {p : Vc n →L[ℝ] Vc n} (hp : IsP p) : ∑ i, ⟪g, ten (p (unit i)) a⟫ ^ 2 ≤ ‖g‖ ^ 2 * ‖a‖ ^ 2 := by
  let f : Vc n := toLp 2 fun i => ∑ l, g (i, l) * a l
  have h1 (v : Vc n) : ⟪g, ten v a⟫ = ⟪f, v⟫ := by
    simp only [PiLp.inner_apply, ten_apply, RCLike.inner_apply, conj_trivial, f, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 (l : Fin n) : ⟪g, ten (p (unit l)) a⟫ = p f l := by rw [h1, ← hp.sym, EuclideanSpace.inner_single_right]; simp
  simp_rw [h2]
  have h3 : ∑ l, p f l ^ 2 = ‖p f‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  rw [h3]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hp.norm_le f) 2).trans ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [Real.norm_eq_abs, sq_abs, f]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sum_both (g : Mx n d) {p : Vc n →L[ℝ] Vc n} {r : Vc d →L[ℝ] Vc d} (hp : IsP p) (hr : IsP r) : ∑ i, ∑ l, ⟪g, ten (p (unit i)) (r (unit l))⟫ ^ 2 ≤ ‖g‖ ^ 2 := by
  have h1 (i : Fin n) (l : Fin d) : ⟪g, ten (p (unit i)) (r (unit l))⟫ = act p r g (i, l) := by
    rw [← act_ten, ← (act_isP hp hr).sym, PiLp.inner_apply, Finset.sum_eq_single (i, l)]
    · simp
    · intro x _ hx
      have : x.1 ≠ i ∨ x.2 ≠ l := by by_contra h; push Not at h; exact hx (Prod.ext h.1 h.2)
      rcases this with h | h <;> simp [h]
    · simp
  simp_rw [h1]
  have h2 : ∑ i, ∑ l, act p r g (i, l) ^ 2 = ‖act p r g‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp
  rw [h2]
  exact pow_le_pow_left₀ (norm_nonneg _) ((act_isP hp hr).norm_le g) 2
end bessel

/-- How much the questions say about the unrevealed part. -/
def phi (s : St n d) : ℝ := ∑ i, ∑ l, ‖s.q (ten (s.p (unit i)) (s.r (unit l)))‖ ^ 2

/-- One step of the machine. -/
structure Step (c s₀ h : ℝ) (s s' : St n d) : Prop where
  up : ∀ x, s'.K (s.K x) = s.K x
  down : ∀ b, s.P (s'.P b) = s'.P b
  tr : ∀ u, ∑ l, ⟪s.K (fst₀ (s.P (ten u (unit l)))), s.K (fst₀ (s.P (ten u (unit l)) - s'.P (ten u (unit l))))⟫ ≤
    (c / s₀) ^ 2 * (h / c ^ 2 + 1) * (‖s.p u‖ ^ 2 - ‖s'.p u‖ ^ 2) + ((s'.m : ℝ) - s.m) * ‖u‖ ^ 2
  tc : ∀ v, ∑ i, ⟪s.K (fst₀ (s.P (ten (unit i) v))), s.K (fst₀ (s.P (ten (unit i) v) - s'.P (ten (unit i) v)))⟫ ≤
    (c / s₀) ^ 2 * (h / c ^ 2 + 1) * (‖s.r v‖ ^ 2 - ‖s'.r v‖ ^ 2) + ((s'.m : ℝ) - s.m) * ‖v‖ ^ 2
  pot : phi s' + h / 2 / (c / s₀) ^ 2 * s'.m - s'.j ≤ phi s + h / 2 / (c / s₀) ^ 2 * s.m - s.j

theorem Step.refl {c s₀ h : ℝ} {s : St n d} (I : Inv c s₀ h s) : Step c s₀ h s s := by
  refine ⟨I.kP.idem, I.PP.idem, fun u => ?_, fun v => ?_, le_rfl⟩ <;> simp
end Simulate
#print axioms Simulate.Step.refl
