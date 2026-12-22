import Blowup
import Tail
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Averaging a bounded vector function over Gaussian noise makes it insensitive to a small part of
the input. The bound on the fourth moment of the change has no dimension in it. It replaces the
Hermite expansion and hypercontractivity in Section 5 of the paper. -/

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal

namespace Access.Exposure

variable {ι : Type*} [Fintype ι]

section shift

lemma tilt_one (y : ℝ) {s : Set ℝ} (hs : MeasurableSet s) : gaussianReal y 1 s =
    ENNReal.ofReal (∫ x, s.indicator (fun x => exp (x * y - y ^ 2 / 2)) x ∂(gaussianReal 0 1)) := by
  rw [gaussianReal_apply_eq_integral y one_ne_zero s, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator hs]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  · simp [Set.indicator_of_notMem hx]

/-- Shifting a Gaussian vector is the same as an exponential change of density. -/
lemma shift_law (p : ι → ℝ) : (gv ι).map (fun z => z + p) =
    (gv ι).withDensity fun z => ENNReal.ofReal (exp (z ⬝ᵥ p - p ⬝ᵥ p / 2)) := by
  have h1 : (gv ι).map (fun z => z + p) = Measure.pi fun i => gaussianReal (p i) 1 := by
    rw [gv, show (fun z : ι → ℝ => z + p) = fun z i => (fun x => x + p i) (z i) from rfl,
      Measure.pi_map_pi fun i => (by fun_prop : AEMeasurable (fun x : ℝ => x + p i) (gaussianReal 0 1))]
    congr 1
    funext i
    rw [gaussianReal_map_add_const, zero_add]
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  have h2 : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have h3 : ∀ z : ι → ℝ, exp (z ⬝ᵥ p - p ⬝ᵥ p / 2) = ∏ i, exp (z i * p i - p i ^ 2 / 2) := by
    intro z
    rw [← exp_sum, Finset.sum_sub_distrib, dotProduct, dotProduct, Finset.sum_div]
    simp_rw [sq]
  have h4 : Integrable (fun z => exp (z ⬝ᵥ p - p ⬝ᵥ p / 2)) (gv ι) := by
    simp_rw [exp_sub]
    exact (integrable_exp_linear p).div_const _
  rw [withDensity_apply _ h2, ← lintegral_indicator h2]
  have h5 : ∀ z : ι → ℝ, (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal (exp (z ⬝ᵥ p - p ⬝ᵥ p / 2))) z =
      ENNReal.ofReal (∏ i, (s i).indicator (fun x => exp (x * p i - p i ^ 2 / 2)) (z i)) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz, h3]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i (Set.mem_univ i))
        (fun x => exp (x * p i - p i ^ 2 / 2))).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  simp_rw [h5]
  have h6 : ∀ i, 0 ≤ fun x : ℝ => (s i).indicator (fun x => exp (x * p i - p i ^ 2 / 2)) x :=
    fun i x => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) x
  have h7 : ∀ i, Integrable (fun x : ℝ => (s i).indicator (fun x => exp (x * p i - p i ^ 2 / 2)) x)
      (gaussianReal 0 1) := fun i => by
    refine Integrable.indicator ?_ (hs i)
    simp_rw [exp_sub, mul_comm _ (p i)]
    exact (integrable_exp_mul_gaussianReal (p i)).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [gv, integral_fintype_prod_eq_prod
      (fun i (x : ℝ) => (s i).indicator (fun x => exp (x * p i - p i ^ 2 / 2)) x),
      ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h6 i)]
    exact Finset.prod_congr rfl fun i _ => (tilt_one (p i) (hs i)).symm
  · exact Integrable.fintype_prod h7
  · exact Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => h6 i (z i)

lemma integral_shift {F : (ι → ℝ) → ℝ} (hF : Measurable F) (p : ι → ℝ) :
    ∫ z, F (z + p) ∂(gv ι) = ∫ z, exp (z ⬝ᵥ p - p ⬝ᵥ p / 2) * F z ∂(gv ι) := by
  have m1 : Measurable fun z : ι → ℝ => z + p := by fun_prop
  have m2 : Measurable fun z : ι → ℝ => ENNReal.ofReal (exp (z ⬝ᵥ p - p ⬝ᵥ p / 2)) := by
    unfold dotProduct; fun_prop
  rw [← integral_map m1.aemeasurable hF.aestronglyMeasurable, shift_law,
    integral_withDensity_eq_integral_toReal_smul m2 (Filter.Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul])

end shift

section moment

/-- The fourth moment of a linear form. -/
lemma fourth (a : ι → ℝ) : Integrable (fun v => (v ⬝ᵥ a) ^ 4) (gv ι) ∧
    ∫ v, (v ⬝ᵥ a) ^ 4 ∂(gv ι) ≤ 80 * (a ⬝ᵥ a) ^ 2 := by
  by_cases h0 : a ⬝ᵥ a = 0
  · have h1 : a = 0 := dotProduct_self_eq_zero.1 h0
    subst h1
    simp
  have hα : 0 < a ⬝ᵥ a := lt_of_le_of_ne (dot_nonneg' a) (Ne.symm h0)
  set α := a ⬝ᵥ a with hαdef
  have hs : 0 < √α := sqrt_pos.2 hα
  set c := (√α)⁻¹ • a with hc
  have hcc : c ⬝ᵥ c = 1 := by
    rw [hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      mul_self_sqrt hα.le, ← hαdef, inv_mul_cancel₀ h0]
  have hv : ∀ v : ι → ℝ, (v ⬝ᵥ a) ^ 4 = α ^ 2 * (v ⬝ᵥ c) ^ 4 := fun v => by
    have h1 : v ⬝ᵥ a = √α * (v ⬝ᵥ c) := by
      rw [hc, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [h1, mul_pow, show (√α) ^ 4 = ((√α) ^ 2) ^ 2 by ring, sq_sqrt hα.le]
  have h1 : ∀ x : ℝ, x ^ 4 ≤ 24 * (exp x + exp (-x)) := fun x => by
    have h2 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
    have h3 : exp |x| ≤ exp x + exp (-x) := by
      rcases abs_choice x with h | h <;> rw [h]
      · linarith [exp_pos (-x)]
      · linarith [exp_pos x]
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)] at h2
    have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4, div_le_iff₀ (by norm_num)] at h2
    linarith
  have i1 := integrable_exp_linear c
  have i2 : Integrable (fun v => exp (-(v ⬝ᵥ c))) (gv ι) := by
    simpa only [dotProduct_neg] using integrable_exp_linear (-c)
  have i3 : Integrable (fun v => 24 * (exp (v ⬝ᵥ c) + exp (-(v ⬝ᵥ c)))) (gv ι) :=
    (i1.add i2).const_mul 24
  have i4 : Integrable (fun v => (v ⬝ᵥ c) ^ 4) (gv ι) :=
    i3.mono' ((measurable_dot measurable_id measurable_const).pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [norm_of_nonneg (by positivity)]; exact h1 _)
  simp_rw [hv]
  refine ⟨i4.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e2 : ∫ v, exp (-(v ⬝ᵥ c)) ∂(gv ι) = exp (1 / 2) := by
    have h2 := integral_exp_linear (-c)
    simpa only [dotProduct_neg, neg_dotProduct, neg_neg, hcc] using h2
  have h5 : ∫ v, (v ⬝ᵥ c) ^ 4 ∂(gv ι) ≤ 24 * (exp (1 / 2) + exp (1 / 2)) := by
    refine (integral_mono i4 i3 fun v => h1 _).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add i1 i2, e2, integral_exp_linear, hcc]
  have h6 : exp (1 / 2) ≤ 5 / 3 := by
    have h7 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have h8 := exp_one_lt_d9
    nlinarith [exp_pos (1 / 2 : ℝ)]
  linarith

/-- The mean of a product of two squared linear forms. -/
lemma fourth_pair (a b : ι → ℝ) : Integrable (fun v => (v ⬝ᵥ a) ^ 2 * (v ⬝ᵥ b) ^ 2) (gv ι) ∧
    ∫ v, (v ⬝ᵥ a) ^ 2 * (v ⬝ᵥ b) ^ 2 ∂(gv ι) ≤ 80 * ((a ⬝ᵥ a) * (b ⬝ᵥ b)) := by
  obtain ⟨i1, m1⟩ := fourth a
  obtain ⟨i2, m2⟩ := fourth b
  have i3 : Integrable (fun v => (v ⬝ᵥ a) ^ 2 * (v ⬝ᵥ b) ^ 2) (gv ι) :=
    (i1.add i2).mono' (((measurable_dot measurable_id measurable_const).pow_const 2).mul
      ((measurable_dot measurable_id measurable_const).pow_const 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((v ⬝ᵥ a) ^ 2 - (v ⬝ᵥ b) ^ 2), sq_nonneg ((v ⬝ᵥ a) ^ 2),
        sq_nonneg ((v ⬝ᵥ b) ^ 2)])
  refine ⟨i3, ?_⟩
  by_cases ha : a ⬝ᵥ a = 0
  · have h1 : a = 0 := dotProduct_self_eq_zero.1 ha
    subst h1; simp
  by_cases hb : b ⬝ᵥ b = 0
  · have h1 : b = 0 := dotProduct_self_eq_zero.1 hb
    subst h1; simp
  have hα : 0 < a ⬝ᵥ a := lt_of_le_of_ne (dot_nonneg' a) (Ne.symm ha)
  have hβ : 0 < b ⬝ᵥ b := lt_of_le_of_ne (dot_nonneg' b) (Ne.symm hb)
  set α := a ⬝ᵥ a
  set β := b ⬝ᵥ b
  have h1 : ∀ v : ι → ℝ, (v ⬝ᵥ a) ^ 2 * (v ⬝ᵥ b) ^ 2 ≤
      (β / α / 2) * (v ⬝ᵥ a) ^ 4 + (α / β / 2) * (v ⬝ᵥ b) ^ 4 := fun v => by
    have h2 : (β / α / 2) * (v ⬝ᵥ a) ^ 4 + (α / β / 2) * (v ⬝ᵥ b) ^ 4 -
        (v ⬝ᵥ a) ^ 2 * (v ⬝ᵥ b) ^ 2 =
        (β * (v ⬝ᵥ a) ^ 2 - α * (v ⬝ᵥ b) ^ 2) ^ 2 / (2 * α * β) := by
      field_simp
      ring
    have h3 : 0 ≤ (β * (v ⬝ᵥ a) ^ 2 - α * (v ⬝ᵥ b) ^ 2) ^ 2 / (2 * α * β) := by positivity
    linarith
  refine (integral_mono i3 ((i1.const_mul _).add (i2.const_mul _)) h1).trans ?_
  have h4 : ∫ v, ((β / α / 2) * (v ⬝ᵥ a) ^ 4 + (α / β / 2) * (v ⬝ᵥ b) ^ 4) ∂(gv ι) =
      (β / α / 2) * ∫ v, (v ⬝ᵥ a) ^ 4 ∂(gv ι) + (α / β / 2) * ∫ v, (v ⬝ᵥ b) ^ 4 ∂(gv ι) := by
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  refine (le_of_eq h4).trans ?_
  have h5 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ β / α / 2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ α / β / 2 by positivity)
  refine (add_le_add h5 h6).trans (le_of_eq ?_)
  field_simp
  ring

variable {J : Type*} [Fintype J]

/-- The fourth moment of a Gaussian vector is controlled by its total variance. -/
lemma fourth_sum (h : J → ι → ℝ) : Integrable (fun v => (∑ k, (v ⬝ᵥ h k) ^ 2) ^ 2) (gv ι) ∧
    ∫ v, (∑ k, (v ⬝ᵥ h k) ^ 2) ^ 2 ∂(gv ι) ≤ 80 * (∑ k, h k ⬝ᵥ h k) ^ 2 := by
  have e1 : ∀ v : ι → ℝ, (∑ k, (v ⬝ᵥ h k) ^ 2) ^ 2 =
      ∑ k, ∑ l, (v ⬝ᵥ h k) ^ 2 * (v ⬝ᵥ h l) ^ 2 := fun v => by rw [sq, Finset.sum_mul_sum]
  simp_rw [e1]
  have i1 : ∀ k, Integrable (fun v => ∑ l, (v ⬝ᵥ h k) ^ 2 * (v ⬝ᵥ h l) ^ 2) (gv ι) := fun k =>
    integrable_finsetSum _ fun l _ => (fourth_pair _ _).1
  refine ⟨integrable_finsetSum _ fun k _ => i1 k, ?_⟩
  rw [integral_finsetSum _ fun k _ => i1 k, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (fourth_pair _ _).1, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => (fourth_pair _ _).2

end moment

section bessel

lemma gv_coord (i : ι) : Integrable (fun z : ι → ℝ => z i) (gv ι) ∧
    Integrable (fun z : ι → ℝ => z i ^ 2) (gv ι) ∧ ∫ z, z i ∂(gv ι) = 0 ∧
      ∫ z, z i ^ 2 ∂(gv ι) = 1 := by
  have h1 : (gv ι).map (fun z => z i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq
  have m1 : MemLp (fun z : ι → ℝ => z i) 2 (gv ι) := by
    have h2 : MemLp (id : ℝ → ℝ) 2 ((gv ι).map fun z => z i) := by
      rw [h1]; exact memLp_id_gaussianReal 2
    exact h2.comp_of_map (measurable_pi_apply i).aemeasurable
  have h3 : ∫ z, z i ∂(gv ι) = 0 := by
    have h4 := integral_map (μ := gv ι) (measurable_pi_apply i).aemeasurable
      (f := fun y : ℝ => y) (by fun_prop)
    rw [h1, integral_id_gaussianReal] at h4
    exact h4.symm
  refine ⟨m1.integrable (by norm_num), m1.integrable_sq, h3, ?_⟩
  have h5 : ∫ y, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h6 := variance_eq_sub (μ := gaussianReal 0 1) (memLp_id_gaussianReal 2)
    rw [variance_id_gaussianReal] at h6
    simpa using h6.symm
  have h7 := integral_map (μ := gv ι) (measurable_pi_apply i).aemeasurable
    (f := fun y : ℝ => y ^ 2) (by fun_prop)
  rw [h1, h5] at h7
  exact h7.symm

lemma gv_cross {i j : ι} (hij : i ≠ j) : Integrable (fun z : ι → ℝ => z i * z j) (gv ι) ∧
    ∫ z, z i * z j ∂(gv ι) = 0 := by
  have h1 : IndepFun (fun z : ι → ℝ => z i) (fun z => z j) (gv ι) :=
    (iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ => id)
      fun _ => aemeasurable_id).indepFun hij
  refine ⟨h1.integrable_mul (gv_coord i).1 (gv_coord j).1, ?_⟩
  have h2 := h1.integral_mul_eq_mul_integral (gv_coord i).1.aestronglyMeasurable
    (gv_coord j).1.aestronglyMeasurable
  rw [(gv_coord i).2.2.1, zero_mul] at h2
  exact h2

/-- Second moment of a linear form. -/
lemma gv_dot_sq (a : ι → ℝ) : Integrable (fun z => (z ⬝ᵥ a) ^ 2) (gv ι) ∧
    ∫ z, (z ⬝ᵥ a) ^ 2 ∂(gv ι) = a ⬝ᵥ a := by
  classical
  have e1 : ∀ z : ι → ℝ, (z ⬝ᵥ a) ^ 2 = ∑ i, ∑ j, (a i * a j) * (z i * z j) := fun z => by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have i1 : ∀ i j, Integrable (fun z : ι → ℝ => (a i * a j) * (z i * z j)) (gv ι) := fun i j => by
    refine Integrable.const_mul ?_ _
    by_cases h : i = j
    · subst h; simpa only [← sq] using (gv_coord i).2.1
    · exact (gv_cross h).1
  simp_rw [e1]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i1 i j, Finset.sum_eq_single i]
  · rw [integral_const_mul]
    simp only [← sq, (gv_coord i).2.2.2, mul_one]
  · intro j _ hj
    rw [integral_const_mul, (gv_cross (Ne.symm hj)).2, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Bessel's inequality for the first Hermite coefficients. -/
lemma bessel {F : (ι → ℝ) → ℝ} (hF : MemLp F 2 (gv ι)) :
    ∑ i, (∫ z, F z * z i ∂(gv ι)) ^ 2 ≤ ∫ z, F z ^ 2 ∂(gv ι) := by
  have mz : ∀ i, MemLp (fun z : ι → ℝ => z i) 2 (gv ι) := fun i =>
    (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 (gv_coord i).2.1
  have i1 : ∀ i, Integrable (fun z => F z * z i) (gv ι) := fun i => hF.integrable_mul (mz i)
  set c : ι → ℝ := fun i => ∫ z, F z * z i ∂(gv ι) with hc
  have h1 : 0 ≤ ∫ z, (F z - z ⬝ᵥ c) ^ 2 ∂(gv ι) := integral_nonneg fun z => sq_nonneg _
  have e1 : ∀ z, (F z - z ⬝ᵥ c) ^ 2 = F z ^ 2 - 2 * ∑ i, c i * (F z * z i) + (z ⬝ᵥ c) ^ 2 :=
    fun z => by
      have : ∑ i, c i * (F z * z i) = F z * (z ⬝ᵥ c) := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
  have i2 : Integrable (fun z => 2 * ∑ i, c i * (F z * z i)) (gv ι) :=
    (integrable_finsetSum _ fun i _ => (i1 i).const_mul _).const_mul _
  simp_rw [e1] at h1
  have i3 : Integrable (fun z => F z ^ 2 - 2 * ∑ i, c i * (F z * z i)) (gv ι) :=
    hF.integrable_sq.sub i2
  rw [integral_add i3 (gv_dot_sq c).1, integral_sub hF.integrable_sq i2,
    integral_const_mul, integral_finsetSum _ fun i _ => (i1 i).const_mul _, (gv_dot_sq c).2] at h1
  simp_rw [integral_const_mul] at h1
  have e2 : ∑ i, c i * ∫ z, F z * z i ∂(gv ι) = ∑ i, c i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [sq]
  have e3 : c ⬝ᵥ c = ∑ i, c i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [e2, e3] at h1
  linarith

end bessel

end Access.Exposure

#print axioms Access.Exposure.integral_shift
#print axioms Access.Exposure.fourth_sum
#print axioms Access.Exposure.bessel
