import Tensor
import Mathlib.Analysis.InnerProductSpace.LinearMap
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Grow.lean.
/-! Orthogonal projections that grow by one vector at a time, and products of a projection of the rows and one of the
columns. All constructions are explicit, so that they are measurable functions of their arguments. -/
open MeasureTheory WithLp
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The operator `x ↦ ⟪v, x⟫ u`. -/
def dyad (u v : E) : E →L[ℝ] E := (innerSL ℝ v).smulRight u

theorem dyad_apply (u v x : E) : dyad u v x = ⟪v, x⟫ • u := by simp [dyad]

theorem dyad_cont : Continuous fun x : E × E => dyad x.1 x.2 := 
  isBoundedBilinearMap_smulRight.continuous.comp (((innerSL ℝ).continuous.comp continuous_snd).prodMk continuous_fst)

/-- Orthogonal projections. -/
structure IsP (K : E →L[ℝ] E) : Prop where
  sym : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫
  idem : ∀ x, K (K x) = K x

namespace IsP
variable {K : E →L[ℝ] E}

theorem norm_sq (h : IsP K) (x : E) : ‖K x‖ ^ 2 = ⟪K x, x⟫ := by rw [← real_inner_self_eq_norm_sq, h.sym, h.idem, h.sym]

theorem norm_le (h : IsP K) (x : E) : ‖K x‖ ≤ ‖x‖ := by
  have h1 := real_inner_le_norm (K x) x
  rw [← h.norm_sq] at h1
  rcases eq_or_lt_of_le (norm_nonneg (K x)) with h0 | h0
  · rw [← h0]; exact norm_nonneg x
  · nlinarith

theorem zero : IsP (0 : E →L[ℝ] E) := ⟨by simp, by simp⟩
theorem one : IsP (ContinuousLinearMap.id ℝ E) := ⟨by simp, by simp⟩

/-- Remove a direction. -/
theorem drop (h : IsP K) {w : E} (hw : K w = w) (h1 : w = 0 ∨ ‖w‖ = 1) : IsP (K - dyad w w) := by
  have h2 : ⟪w, w⟫ • w = w := by
    rcases h1 with rfl | h1
    · simp
    · rw [real_inner_self_eq_norm_sq, h1]; simp
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [sub_apply, dyad_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h.sym]
    rw [real_inner_comm x w]; ring
  · have h3 : ⟪w, K x⟫ = ⟪w, x⟫ := by rw [← h.sym, hw]
    have h4 : (K - dyad w w) w = 0 := by rw [sub_apply, dyad_apply, hw, h2, sub_self]
    have h5 : (K - dyad w w) x = K x - ⟪w, x⟫ • w := by rw [sub_apply, dyad_apply]
    rw [h5, map_sub, map_smul, h4, smul_zero, sub_zero, sub_apply, dyad_apply, h.idem, h3]
end IsP

/-- Add a vector to the range of a projection. -/
def grow (K : E →L[ℝ] E) (t : E) : E →L[ℝ] E := K + (‖t - K t‖⁻¹ ^ 2) • dyad (t - K t) (t - K t)

section grow
variable {K : E →L[ℝ] E}

theorem grow_apply (K : E →L[ℝ] E) (t x : E) : grow K t x = K x + (‖t - K t‖⁻¹ ^ 2 * ⟪t - K t, x⟫) • (t - K t) := by
  simp only [grow, add_apply, smul_apply, dyad_apply, smul_smul]

theorem scale (q : E) : (‖q‖⁻¹ ^ 2 * ⟪q, q⟫) • q = q := by
  by_cases h : q = 0
  · simp [h]
  · have : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [real_inner_self_eq_norm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 this), one_smul]

theorem res_zero (h : IsP K) (t : E) : K (t - K t) = 0 := by rw [map_sub, h.idem, sub_self]
theorem res_orth (h : IsP K) (t x : E) : ⟪t - K t, K x⟫ = 0 := by rw [← h.sym, res_zero h, inner_zero_left]

theorem grow_up (h : IsP K) (t x : E) : grow K t (K x) = K x := by rw [grow_apply, res_orth h, mul_zero, zero_smul, add_zero, h.idem]

theorem grow_fix (h : IsP K) (t : E) {x : E} (hx : K x = x) : grow K t x = x := by rw [← hx, grow_up h]

theorem grow_self (h : IsP K) (t : E) : grow K t t = t := by
  have h1 : ⟪t - K t, t⟫ = ⟪t - K t, t - K t⟫ := by rw [inner_sub_right _ t (K t), res_orth h, sub_zero]
  rw [grow_apply, h1, scale]; abel

theorem grow_isP (h : IsP K) (t : E) : IsP (grow K t) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [grow_apply, grow_apply, inner_add_left, inner_add_right, h.sym, real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring
  · obtain ⟨c, hc⟩ : ∃ c, c = ‖t - K t‖⁻¹ ^ 2 * ⟪t - K t, x⟫ := ⟨_, rfl⟩
    have h1 : grow K t x = K x + c • (t - K t) := by rw [grow_apply, hc]
    rw [h1, map_add, grow_up h, map_smul, grow_apply K t (t - K t), res_zero h, zero_add, scale]

theorem grow_mem {V : Submodule ℝ E} (hK : ∀ x, K x ∈ V) {t : E} (ht : t ∈ V) (x : E) : grow K t x ∈ V := by
  rw [grow_apply]; exact V.add_mem (hK x) (V.smul_mem _ (V.sub_mem ht (hK t)))

theorem grow_norm (h : IsP K) (t : E) : ∃ s : E, ‖s‖ ≤ 1 ∧ ∀ x, ‖grow K t x‖ ^ 2 = ‖K x‖ ^ 2 + ⟪s, x⟫ ^ 2 := by
  refine ⟨‖t - K t‖⁻¹ • (t - K t), ?_, fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  · rw [(grow_isP h t).norm_sq, h.norm_sq, grow_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem grow_meas : Measurable fun x : (E →L[ℝ] E) × E => grow x.1 x.2 := by
  have h1 : Continuous fun x : (E →L[ℝ] E) × E => x.2 - x.1 x.2 := by fun_prop
  have h2 : Measurable fun x : (E →L[ℝ] E) × E => dyad (x.2 - x.1 x.2) (x.2 - x.1 x.2) := (dyad_cont.comp (h1.prodMk h1)).measurable
  exact measurable_fst.add ((h1.measurable.norm.inv.pow_const 2).smul h2)
end grow

/-- Add several vectors. -/
def growAll (K : E →L[ℝ] E) (f : ℕ → E) : ℕ → E →L[ℝ] E
  | 0 => K
  | m + 1 => grow (growAll K f m) (f m)

section growAll
variable {K : E →L[ℝ] E} {f : ℕ → E}

theorem growAll_isP (h : IsP K) (m : ℕ) : IsP (growAll K f m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact grow_isP ih _

theorem growAll_fix (h : IsP K) (m : ℕ) {x : E} (hx : K x = x) : growAll K f m x = x := by
  induction m with
  | zero => exact hx
  | succ m ih => exact grow_fix (growAll_isP h m) _ ih

theorem growAll_self (h : IsP K) {m i : ℕ} (hi : i < m) : growAll K f m (f i) = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · exact grow_fix (growAll_isP h m) _ (ih h1)
    · exact grow_self (growAll_isP h i) _

theorem growAll_mem {V : Submodule ℝ E} (hK : ∀ x, K x ∈ V) (hf : ∀ i, f i ∈ V) (m : ℕ) (x : E) : growAll K f m x ∈ V := by
  induction m generalizing x with
  | zero => exact hK x
  | succ m ih => exact grow_mem ih (hf m) x

theorem growAll_meas [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {α : Type*} [MeasurableSpace α] {K : α → E →L[ℝ] E} {f : ℕ → α → E}
    (hK : Measurable K) (hf : ∀ i, Measurable (f i)) (m : ℕ) : Measurable fun a => growAll (K a) (fun i => f i a) m := by
  induction m with
  | zero => exact hK
  | succ m ih => exact grow_meas.comp (ih.prodMk (hf m))
end growAll

section act
variable {n d : ℕ}

/-- A matrix is a combination of the coordinate matrices. -/
theorem mx_sum (b : Mx n d) : b = ∑ x : Fin n × Fin d, b x • ten (unit x.1) (unit x.2) := by
  ext y
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ten_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hx
    have : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by by_contra h; push Not at h; exact hx (Prod.ext h.1 h.2)
    rcases this with h | h
    · simp [Ne.symm h]
    · simp [Ne.symm h]
  · simp

/-- Act on the rows and on the columns. -/
def act (p : Vc n →L[ℝ] Vc n) (r : Vc d →L[ℝ] Vc d) : Mx n d →L[ℝ] Mx n d :=
  ∑ x : Fin n × Fin d, dyad (ten (p (unit x.1)) (r (unit x.2))) (ten (unit x.1) (unit x.2))

theorem act_apply (p : Vc n →L[ℝ] Vc n) (r : Vc d →L[ℝ] Vc d) (b : Mx n d) : act p r b = ∑ x : Fin n × Fin d, b x • ten (p (unit x.1)) (r (unit x.2)) := by
  simp only [act, sum_apply, dyad_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have : ten (unit x.1) (unit x.2) = EuclideanSpace.single x (1:ℝ) := by
    ext y; simp only [ten_apply, PiLp.single_apply, Prod.ext_iff]
    by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;> simp [h1, h2]
  rw [this, EuclideanSpace.inner_single_left]; simp

theorem act_ten (p : Vc n →L[ℝ] Vc n) (r : Vc d →L[ℝ] Vc d) (u : Vc n) (v : Vc d) : act p r (ten u v) = ten (p u) (r v) := by
  rw [act_apply, Fintype.sum_prod_type]
  conv_rhs => rw [← sum_unit u, map_sum]
  have h1 (f : Fin n → Vc n) : ten (∑ i, f i) (r v) = ∑ i, ten (f i) (r v) := by ext y; simp [Finset.sum_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← sum_unit v, map_sum]
  have h2 (f : Fin d → Vc d) : ten (p (u i • unit i)) (∑ j, f j) = ∑ j, ten (p (u i • unit i)) (f j) := by ext y; simp [Finset.mul_sum]
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, ten_smul_left, ten_smul_right, smul_smul]; rfl

theorem act_ext {L L' : Mx n d →L[ℝ] Mx n d} (h : ∀ u v, L (ten u v) = L' (ten u v)) (b : Mx n d) : L b = L' b := by
  conv_lhs => rw [mx_sum b]
  conv_rhs => rw [mx_sum b]
  simp only [map_sum, map_smul, h]

theorem act_act (p p' : Vc n →L[ℝ] Vc n) (r r' : Vc d →L[ℝ] Vc d) (b : Mx n d) : act p r (act p' r' b) = act (p.comp p') (r.comp r') b :=
  act_ext (L := (act p r).comp (act p' r')) (fun u v => by simp only [ContinuousLinearMap.comp_apply, act_ten]) b

set_option maxHeartbeats 1000000 in
theorem act_sym {p : Vc n →L[ℝ] Vc n} {r : Vc d →L[ℝ] Vc d} (hp : ∀ x y, ⟪p x, y⟫ = ⟪x, p y⟫) (hr : ∀ x y, ⟪r x, y⟫ = ⟪x, r y⟫) (b c : Mx n d) : ⟪act p r b, c⟫ = ⟪b, act p r c⟫ := by
  rw [mx_sum b, mx_sum c]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, act_ten, inner_ten, hp, hr]

theorem act_isP {p : Vc n →L[ℝ] Vc n} {r : Vc d →L[ℝ] Vc d} (hp : IsP p) (hr : IsP r) : IsP (act p r) := by
  refine ⟨act_sym hp.sym hr.sym, fun b => ?_⟩
  rw [act_act]
  exact act_ext (fun u v => by rw [act_ten, act_ten]; simp only [ContinuousLinearMap.comp_apply, hp.idem, hr.idem]) b

theorem ten_cont : Continuous fun x : Vc n × Vc d => ten x.1 x.2 := by unfold ten; fun_prop

theorem act_cont : Continuous fun x : (Vc n →L[ℝ] Vc n) × (Vc d →L[ℝ] Vc d) => act x.1 x.2 := by
  unfold act
  refine continuous_finsetSum _ fun y _ => dyad_cont.comp (Continuous.prodMk ?_ continuous_const)
  exact ten_cont.comp ((continuous_fst.clm_apply continuous_const).prodMk (continuous_snd.clm_apply continuous_const))

/-- The rank-one part in the rows. -/
theorem act_dyad_left (w : Vc n) (r : Vc d →L[ℝ] Vc d) (b : Mx n d) : act (dyad w w) r b = ∑ j, (∑ i, b (i, j) * w i) • ten w (r (unit j)) := by
  rw [act_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dyad_apply, ten_smul_left, smul_smul, EuclideanSpace.inner_single_right]; simp

theorem act_dyad_right (p : Vc n →L[ℝ] Vc n) (z : Vc d) (b : Mx n d) : act p (dyad z z) b = ∑ i, (∑ j, b (i, j) * z j) • ten (p (unit i)) z := by
  rw [act_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dyad_apply, ten_smul_right, smul_smul, EuclideanSpace.inner_single_right]; simp

theorem act_sub_left (p p' : Vc n →L[ℝ] Vc n) (r : Vc d →L[ℝ] Vc d) (b : Mx n d) : act (p - p') r b = act p r b - act p' r b := by
  simp only [act_apply, ← Finset.sum_sub_distrib, ← smul_sub, sub_apply, ten_sub_left]

theorem act_sub_right (p : Vc n →L[ℝ] Vc n) (r r' : Vc d →L[ℝ] Vc d) (b : Mx n d) : act p (r - r') b = act p r b - act p r' b := by
  simp only [act_apply, ← Finset.sum_sub_distrib, ← smul_sub, sub_apply, ten_sub_right]
end act

section trace
variable {m : ℕ}

/-- Removing a direction from a projection takes its contribution out of a sum of squares over the coordinates. -/
theorem trace_drop {r : Vc m →L[ℝ] Vc m} {z : Vc m} (hz : r z = z) (h1 : z = 0 ∨ ‖z‖ = 1) (C : Vc m →ₗ[ℝ] H) :
    ∑ l, ‖C (r (unit l))‖ ^ 2 = ∑ l, ‖C ((r - dyad z z) (unit l))‖ ^ 2 + ‖C z‖ ^ 2 := by
  have e (l : Fin m) : r (unit l) = (r - dyad z z) (unit l) + z l • z := by
    rw [sub_apply, dyad_apply, EuclideanSpace.inner_single_right]; simp
  have h2 : (r - dyad z z) z = 0 := by
    rcases h1 with rfl | h1
    · simp
    · rw [sub_apply, dyad_apply, hz, real_inner_self_eq_norm_sq, h1]; simp
  have h3 : ∑ l, z l • C ((r - dyad z z) (unit l)) = 0 := by
    simp only [← map_smul, ← map_sum, sum_unit]; rw [h2, map_zero]
  have h4 : ∑ l, z l ^ 2 = ‖z‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  have e2 (l : Fin m) : ‖C (r (unit l))‖ ^ 2 = ‖C ((r - dyad z z) (unit l))‖ ^ 2 + 2 * ⟪z l • C ((r - dyad z z) (unit l)), C z⟫ + z l ^ 2 * ‖C z‖ ^ 2 := by
    conv_lhs => rw [e, map_add, map_smul, norm_add_sq_real]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_smul_left]
  simp_rw [e2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, h3, inner_zero_left, ← Finset.sum_mul, h4]
  rcases h1 with rfl | h1
  · simp
  · rw [h1]; ring
end trace
end Simulate
#print axioms Simulate.trace_drop
