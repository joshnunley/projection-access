import Tail
import Micro
import Pair

/-! The probability that two directions with a given overlap are both long. -/

open MeasureTheory ProbabilityTheory Matrix Real

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The combination of rows of a Gaussian matrix with coefficients `w`. -/
def comb (w : ι → ℝ) (X : ι → κ → ℝ) : κ → ℝ := ∑ l, w l • X l

omit [Fintype κ] in
@[fun_prop] lemma measurable_comb (w : ι → ℝ) :
    Measurable (comb w : (ι → κ → ℝ) → κ → ℝ) := by unfold comb; fun_prop

omit [Fintype κ] in
lemma comb_linear (a b : ℝ) (v w : ι → ℝ) (X : ι → κ → ℝ) :
    comb (a • v + b • w) X = a • comb v X + b • comb w X := by
  unfold comb
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]

/-- A combination with unit coefficients has independent standard normal entries. -/
lemma comb_law {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) : (gm ι κ).map (comb w) = gv κ := by
  have h := congrArg (fun μ => μ.map Prod.fst) (reveal_left (κ := κ) w hw)
  rw [Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map measurable_fst (by fun_prop)] at h
  have e : (Prod.fst ∘ fun p : (κ → ℝ) × (ι → κ → ℝ) =>
      (p.1, fun i => p.2 i - w i • (∑ l, w l • p.2 l) + w i • p.1)) = Prod.fst := rfl
  rw [e, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- Combinations along orthonormal coefficients are independent. -/
lemma comb_pair {v w : ι → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (h0 : v ⬝ᵥ w = 0) :
    (gm ι κ).map (fun X => (comb v X, comb w X)) = (gv κ).prod (gv κ) := by
  have h := congrArg (fun μ => μ.map (fun p : (κ → ℝ) × (ι → κ → ℝ) => (p.1, comb w p.2)))
    (reveal_left (κ := κ) v hv)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · have e : (fun p : (κ → ℝ) × (ι → κ → ℝ) => (p.1, comb w p.2)) ∘ (fun p =>
        (p.1, fun i => p.2 i - v i • (∑ l, v l • p.2 l) + v i • p.1)) =
        Prod.map id (comb w) := by
      funext p
      refine Prod.ext rfl ?_
      change comb w _ = comb w p.2
      unfold comb
      simp only [smul_add, smul_sub, smul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul]
      have h1 : ∑ i, w i * v i = 0 := by rw [← h0]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, zero_smul, zero_smul, sub_zero, add_zero]
    rw [e, ← Measure.map_prod_map _ _ measurable_id (measurable_comb w), Measure.map_id,
      comb_law hw]

/-- One direction. -/
lemma single_tail {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) {s : ℝ} (hs : 1 < s) :
    (gm ι κ).real {X | s * Fintype.card κ ≤ comb w X ⬝ᵥ comb w X} ≤
      exp (-(Fintype.card κ * rate s)) := by
  refine le_trans (le_of_eq ?_) (chi_upper (ι := κ) hs)
  rw [← comb_law (κ := κ) hw, measureReal_def, measureReal_def, Measure.map_apply
    (measurable_comb w) (measurableSet_le measurable_const (by unfold dotProduct; fun_prop))]
  rfl

/-- The exponential moment of the two squared lengths. -/
lemma joint_moment {v w : ι → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) {l : ℝ} (hl : 0 ≤ l)
    (h : l * (1 + |v ⬝ᵥ w|) < 1) :
    Integrable (fun X : ι → κ → ℝ =>
      exp (l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X))) (gm ι κ) ∧
    ∫ X, exp (l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X)) ∂(gm ι κ) =
      √(1 / ((1 - l) ^ 2 - (v ⬝ᵥ w) ^ 2 * l ^ 2)) ^ Fintype.card κ := by
  set ρ := v ⬝ᵥ w with hρ
  have hvw : w ⬝ᵥ v = ρ := by rw [hρ, dotProduct_comm]
  have b1 : (v + w) ⬝ᵥ (v + w) = 2 * (1 + ρ) := by
    simp only [add_dotProduct, dotProduct_add, hv, hw, hvw, ← hρ]; ring
  have b2 : (v - w) ⬝ᵥ (v - w) = 2 * (1 - ρ) := by
    simp only [sub_dotProduct, dotProduct_sub, hv, hw, hvw, ← hρ]; ring
  have n0 : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have r1 : 0 ≤ 1 + ρ := by linarith [n0 (v + w), b1]
  have r2 : 0 ≤ 1 - ρ := by linarith [n0 (v - w), b2]
  have l1 : l * (1 + ρ) < 1 := (mul_le_mul_of_nonneg_left (by linarith [le_abs_self ρ]) hl).trans_lt h
  have l2 : l * (1 - ρ) < 1 := (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le ρ]) hl).trans_lt h
  have z0 : ∀ x : ι → ℝ, x ⬝ᵥ x = 0 → x = 0 := fun x hx => dotProduct_self_eq_zero.1 hx
  have fin : ∀ (e : ι → ℝ), e ⬝ᵥ e = 1 → ∀ c : ℝ, c < 1 / 2 →
      (∀ X : ι → κ → ℝ, exp (l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X)) =
        exp (c * (comb e X ⬝ᵥ comb e X))) →
      1 / (1 - 2 * c) = 1 / ((1 - l) ^ 2 - ρ ^ 2 * l ^ 2) →
      Integrable (fun X : ι → κ → ℝ =>
        exp (l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X))) (gm ι κ) ∧
      ∫ X, exp (l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X)) ∂(gm ι κ) =
        √(1 / ((1 - l) ^ 2 - ρ ^ 2 * l ^ 2)) ^ Fintype.card κ := by
    intro e he c hc h1 h2
    simp_rw [h1]
    have m1 : AEStronglyMeasurable (fun z : κ → ℝ => exp (c * (z ⬝ᵥ z)))
        ((gm ι κ).map (comb e)) := by
      refine Measurable.aestronglyMeasurable ?_
      unfold dotProduct; fun_prop
    constructor
    · have h3 := integrable_exp_dot (ι := κ) hc
      rw [← comb_law he] at h3
      exact (integrable_map_measure m1 (measurable_comb e).aemeasurable).1 h3
    · rw [← h2, ← integral_exp_dot (ι := κ) hc, ← comb_law he,
        integral_map (measurable_comb e).aemeasurable m1]
  by_cases c1 : 1 + ρ = 0
  · have h1 : w = (-1 : ℝ) • v := by
      have := z0 (v + w) (by rw [b1, c1, mul_zero])
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right this
    have h2 : ρ = -1 := by linarith
    refine fin v hv l (by rw [h2] at l2; linarith) (fun X => ?_) (by rw [h2]; ring_nf)
    have h3 : comb w X = (-1 : ℝ) • comb v X := by
      have := comb_linear (-1) 0 v v X
      rwa [zero_smul, add_zero, zero_smul, add_zero, ← h1] at this
    rw [h3]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring_nf
  by_cases c2 : 1 - ρ = 0
  · have h1 : w = v := (sub_eq_zero.1 (z0 (v - w) (by rw [b2, c2, mul_zero]))).symm
    have h2 : ρ = 1 := by linarith
    refine fin v hv l (by rw [h2] at l1; linarith) (fun X => ?_) (by rw [h2]; ring_nf)
    rw [h1]
    ring_nf
  have p1 : 0 < 1 + ρ := lt_of_le_of_ne r1 (Ne.symm c1)
  have p2 : 0 < 1 - ρ := lt_of_le_of_ne r2 (Ne.symm c2)
  set a := √(2 * (1 + ρ)) with ha
  set b := √(2 * (1 - ρ)) with hb
  have a0 : 0 < a := sqrt_pos.2 (by linarith)
  have b0 : 0 < b := sqrt_pos.2 (by linarith)
  have a2 : a * a = 2 * (1 + ρ) := mul_self_sqrt (by linarith)
  have b2' : b * b = 2 * (1 - ρ) := mul_self_sqrt (by linarith)
  set e := a⁻¹ • v + a⁻¹ • w with he
  set f := b⁻¹ • v + (-b⁻¹) • w with hf
  have he1 : e ⬝ᵥ e = 1 := by
    rw [he, ← smul_add, smul_dotProduct, dotProduct_smul, b1, smul_eq_mul, smul_eq_mul, ← a2]
    field_simp
  have hf' : f = b⁻¹ • (v - w) := by rw [hf, smul_sub, neg_smul, sub_eq_add_neg]
  have hf1 : f ⬝ᵥ f = 1 := by
    rw [hf', smul_dotProduct, dotProduct_smul, b2, smul_eq_mul, smul_eq_mul, ← b2']
    field_simp
  have hef : e ⬝ᵥ f = 0 := by
    rw [he, hf', ← smul_add, smul_dotProduct, dotProduct_smul]
    simp only [add_dotProduct, dotProduct_sub, hv, hw, hvw, ← hρ]
    rw [show 1 + ρ - (ρ + 1) = 0 by ring, smul_zero, smul_zero]
  have key : ∀ X : ι → κ → ℝ, l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X) =
      l * (1 + ρ) / 2 * (comb e X ⬝ᵥ comb e X) + l * (1 - ρ) / 2 * (comb f X ⬝ᵥ comb f X) := by
    intro X
    rw [he, hf, comb_linear, comb_linear]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have e1 : a⁻¹ * a⁻¹ = (2 * (1 + ρ))⁻¹ := by rw [← mul_inv, a2]
    have e2 : b⁻¹ * b⁻¹ = (2 * (1 - ρ))⁻¹ := by rw [← mul_inv, b2']
    have e3 : (1 + ρ) * (2 * (1 + ρ))⁻¹ = 1 / 2 := by field_simp
    have e4 : (1 - ρ) * (2 * (1 - ρ))⁻¹ = 1 / 2 := by field_simp
    have e5 : (1 + ρ) * (a⁻¹ * a⁻¹) = 1 / 2 := by rw [e1, e3]
    have e6 : (1 - ρ) * (b⁻¹ * b⁻¹) = 1 / 2 := by rw [e2, e4]
    rw [dotProduct_comm (comb w X) (comb v X)]
    linear_combination (-(l / 2) * (comb v X ⬝ᵥ comb v X + 2 * (comb v X ⬝ᵥ comb w X) +
      comb w X ⬝ᵥ comb w X)) * e5 + (-(l / 2) * (comb v X ⬝ᵥ comb v X -
        2 * (comb v X ⬝ᵥ comb w X) + comb w X ⬝ᵥ comb w X)) * e6
  have c1' : l * (1 + ρ) / 2 < 1 / 2 := by linarith
  have c2' : l * (1 - ρ) / 2 < 1 / 2 := by linarith
  simp_rw [key, exp_add]
  let F : (κ → ℝ) × (κ → ℝ) → ℝ := fun p =>
    exp (l * (1 + ρ) / 2 * (p.1 ⬝ᵥ p.1)) * exp (l * (1 - ρ) / 2 * (p.2 ⬝ᵥ p.2))
  have m1 : Measurable F := by unfold F dotProduct; fun_prop
  have m2 : Measurable fun X : ι → κ → ℝ => (comb e X, comb f X) := by fun_prop
  have i1 : Integrable F ((gv κ).prod (gv κ)) :=
    (integrable_exp_dot c1').mul_prod (integrable_exp_dot c2')
  constructor
  · rw [← comb_pair he1 hf1 hef] at i1
    exact (integrable_map_measure m1.aestronglyMeasurable m2.aemeasurable).1 i1
  · have h1 : ∫ X, F (comb e X, comb f X) ∂(gm ι κ) = ∫ p, F p ∂((gv κ).prod (gv κ)) := by
      rw [← comb_pair he1 hf1 hef, integral_map m2.aemeasurable m1.aestronglyMeasurable]
    refine Eq.trans h1 ?_
    simp only [F]
    rw [integral_prod_mul (fun z : κ → ℝ => exp (l * (1 + ρ) / 2 * (z ⬝ᵥ z)))
      (fun z : κ → ℝ => exp (l * (1 - ρ) / 2 * (z ⬝ᵥ z))), integral_exp_dot c1',
      integral_exp_dot c2', ← mul_pow, ← sqrt_mul (by
        have : 0 < 1 - 2 * (l * (1 + ρ) / 2) := by linarith
        positivity)]
    congr 2
    rw [div_mul_div_comm, one_mul]
    congr 1
    ring

/-- Two directions are both long with probability at most the pair cost. -/
theorem joint_tail {v w : ι → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1 / 2) (hρ : |v ⬝ᵥ w| ≤ 1) :
    (gm ι κ).real {X | (1 + s) * Fintype.card κ ≤ comb v X ⬝ᵥ comb v X ∧
      (1 + s) * Fintype.card κ ≤ comb w X ⬝ᵥ comb w X} ≤
      exp (-(Fintype.card κ : ℝ) * Sparse.pair s ((v ⬝ᵥ w) ^ 2)) := by
  set ρ := v ⬝ᵥ w with hr
  set l := Sparse.tilt s (ρ ^ 2) with hl
  obtain ⟨l0, l1⟩ := Sparse.small_tilt hs hs' (sq_nonneg ρ) hρ
  rw [← hl] at l0 l1
  obtain ⟨i1, e1⟩ := joint_moment (κ := κ) hv hw l0 l1
  have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun X => (exp_pos _).le)
    i1 (exp (l * ((1 + s) * Fintype.card κ)))
  rw [e1] at h1
  have h2 : (gm ι κ).real {X | (1 + s) * Fintype.card κ ≤ comb v X ⬝ᵥ comb v X ∧
      (1 + s) * Fintype.card κ ≤ comb w X ⬝ᵥ comb w X} ≤ (gm ι κ).real
      {X | exp (l * ((1 + s) * Fintype.card κ)) ≤
        exp (l / 2 * (comb v X ⬝ᵥ comb v X + comb w X ⬝ᵥ comb w X))} := by
    refine measureReal_mono fun X hX => exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hX.1 hX.2) (half_pos (lt_of_lt_of_le zero_lt_one le_rfl)).le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hX.1 hX.2) l0]
  have h3 := (mul_le_mul_of_nonneg_left h2 (exp_pos (l * ((1 + s) * Fintype.card κ))).le).trans h1
  have h4 : l * (1 + |ρ|) < 1 := l1
  have q0 : 0 < 1 - l := by nlinarith [abs_nonneg ρ]
  have q1 : 0 < (1 - l) ^ 2 - ρ ^ 2 * l ^ 2 := by
    have h5 : l * |ρ| < 1 - l := by linarith
    have h6 := mul_self_lt_mul_self (by positivity) h5
    have h7 : (l * |ρ|) * (l * |ρ|) = ρ ^ 2 * l ^ 2 := by
      rw [mul_mul_mul_comm, abs_mul_abs_self]; ring
    nlinarith
  have h5 : √(1 / ((1 - l) ^ 2 - ρ ^ 2 * l ^ 2)) ^ Fintype.card κ =
      exp (l * ((1 + s) * Fintype.card κ)) *
        exp (-(Fintype.card κ : ℝ) * Sparse.pair s (ρ ^ 2)) := by
    have h6 : 1 - ρ ^ 2 * l ^ 2 / (1 - l) ^ 2 = ((1 - l) ^ 2 - ρ ^ 2 * l ^ 2) / (1 - l) ^ 2 := by
      field_simp
    have h7 : log (1 - ρ ^ 2 * l ^ 2 / (1 - l) ^ 2) =
        log ((1 - l) ^ 2 - ρ ^ 2 * l ^ 2) - 2 * log (1 - l) := by
      rw [h6, log_div q1.ne' (by positivity), log_pow]
      push_cast
      ring
    rw [← exp_add, Sparse.pair, ← hl, h7,
      ← exp_log (sqrt_pos.2 (one_div_pos.2 q1)), ← exp_nat_mul, log_sqrt (one_div_pos.2 q1).le,
      one_div, log_inv]
    congr 1
    ring
  rw [h5] at h3
  exact le_of_mul_le_mul_left h3 (exp_pos _)

end Access.Exposure

#print axioms Access.Exposure.joint_tail
