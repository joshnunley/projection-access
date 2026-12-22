import Score
import Peak

/-! How early the exceptional points must be known. A weight `W` with mean `p` and a displacement
that is close to it, revealed along finitely many times, give a bound on the mean of `|Z| W`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Access.Timing

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

lemma int_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun x => f x * g x) P := hf.integrable_mul hg

lemma int_add {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun x => f x + g x) P := hf.add hg

lemma mem_abs {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp (fun x => |f x|) 2 P := hf.abs

variable [IsProbabilityMeasure P]

/-- Conditional expectations may be inserted next to an available factor. -/
lemma pull {m : MeasurableSpace Ω} (hm : m ≤ m0) {g f : Ω → ℝ} (hgm : StronglyMeasurable[m] g)
    (hg : MemLp g 2 P) (hf : MemLp f 2 P) : ∫ x, g x * (P[f | m]) x ∂P = ∫ x, g x * f x ∂P := by
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hgm (hg.integrable_mul hf)
    (hf.integrable (by norm_num))
  rw [← integral_condExp hm (f := fun x => g x * f x)]
  exact (integral_congr_ae h).symm

section weight
variable {W : Ω → ℝ}

lemma weight_memLp (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) : MemLp W 2 P :=
  MemLp.of_bound hW.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]; exact (h x).2)

lemma weight_sq (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (T : Set Ω) :
    ∫ x in T, W x ^ 2 ∂P ≤ ∫ x in T, W x ∂P := by
  refine integral_mono (weight_memLp hW h).integrable_sq.integrableOn
    (integrable_weight hW.aestronglyMeasurable h).integrableOn fun x => ?_
  have := h x
  simp only
  nlinarith

/-- A weight that nearly attains the mean of the displacement is largely known by the time at
which most of the displacement can be predicted. -/
theorem early (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) {p : ℝ} (h0 : 0 < p)
    (hp : ∫ x, W x ∂P = p) {D s : Ω → ℝ} (hD : MemLp D 2 P) (hD1 : ∫ x, D x ^ 2 ∂P ≤ 1)
    (hs : Measurable s) (hs1 : ∀ x, |s x| ≤ 1) {θ : ℝ}
    (hθ : √p * (1 - θ) ≤ ∫ x, s x * D x * W x ∂P) {m : MeasurableSpace Ω} (hm : m ≤ m0) {t : ℝ}
    (ht0 : 0 ≤ t) (hDt : ∫ x, (D x - (P[D | m]) x) ^ 2 ∂P ≤ 1 - t) :
    p * (t - (2 * θ + 2 * √(2 * θ))) ≤ ∫ x, W x * (P[W | m]) x ∂P := by
  set E := P[D | m] with hE
  set M := P[W | m] with hM
  set v := √p with hv
  have hv0 : 0 < v := Real.sqrt_pos.2 h0
  have hv2 : v ^ 2 = p := Real.sq_sqrt h0.le
  have mW : MemLp W 2 P := weight_memLp hW h
  have mE : MemLp E 2 P := hD.condExp (by norm_num)
  have mM : MemLp M 2 P := mW.condExp (by norm_num)
  have sE : StronglyMeasurable[m] E := stronglyMeasurable_condExp
  have sM : StronglyMeasurable[m] M := stronglyMeasurable_condExp
  have msW : MemLp (fun x => s x * W x) 2 P :=
    MemLp.of_bound (hs.mul hW).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h x).1]
      exact mul_le_one₀ (hs1 x) (h x).1 (h x).2)
  have a1 : ∫ x, W x * M x ∂P = ∫ x, M x ^ 2 ∂P := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm (M x) (W x)),
      ← pull hm sM mM mW]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (sq (M x)).symm)
  have a2 : ∫ x, |E x| * M x ∂P = ∫ x, |E x| * W x ∂P := pull hm sE.norm mE.abs mW
  have a3 : ∫ x, E x * D x ∂P = ∫ x, E x ^ 2 ∂P := by
    rw [← pull hm sE mE hD]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (sq (E x)).symm)
  -- the residual
  have b1 : ∫ x, (D x - E x) ^ 2 ∂P = ∫ x, D x ^ 2 ∂P - ∫ x, E x ^ 2 ∂P := by
    have e : ∀ x, (D x - E x) ^ 2 = D x ^ 2 + E x ^ 2 - 2 * (E x * D x) := fun x => by ring
    simp_rw [e]
    rw [integral_sub (int_add hD.integrable_sq mE.integrable_sq) ((int_mul mE hD).const_mul 2),
      integral_add hD.integrable_sq mE.integrable_sq, integral_const_mul, a3]
    ring
  have b2 : ∫ x, D x * (D x - E x) ∂P = ∫ x, D x ^ 2 ∂P - ∫ x, E x ^ 2 ∂P := by
    have e : ∀ x, D x * (D x - E x) = D x ^ 2 - E x * D x := fun x => by ring
    simp_rw [e]
    rw [integral_sub hD.integrable_sq (int_mul mE hD), ← a3]
  set ρ := ∫ x, D x ^ 2 ∂P - ∫ x, E x ^ 2 ∂P with hρ
  have hρ0 : 0 ≤ ρ := by rw [← b1]; exact integral_nonneg fun x => sq_nonneg _
  have hρ1 : ρ ≤ 1 - t := by rw [← b1]; exact hDt
  -- the distance between the weight and the displacement
  have mS : MemLp (fun x => v⁻¹ * (s x * W x) - D x) 2 P := (msW.const_mul v⁻¹).sub hD
  have c0 : ∫ x, (s x * W x) ^ 2 ∂P ≤ p := by
    rw [← hp]
    refine integral_mono msW.integrable_sq (integrable_weight hW.aestronglyMeasurable h)
      fun x => ?_
    have h1 : s x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hs1 x)
    have h2 : W x ^ 2 ≤ W x := by nlinarith [h x]
    simp only [mul_pow]
    nlinarith [sq_nonneg (W x), sq_nonneg (s x)]
  have c1 : ∫ x, (v⁻¹ * (s x * W x) - D x) ^ 2 ∂P ≤ 2 * θ := by
    have e : ∀ x, (v⁻¹ * (s x * W x) - D x) ^ 2 =
        (v⁻¹ ^ 2 * (s x * W x) ^ 2 + D x ^ 2) - 2 * v⁻¹ * (s x * D x * W x) := fun x => by ring
    have i1 : Integrable (fun x => s x * D x * W x) P := by
      refine (hD.integrable_mul msW).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    simp_rw [e]
    rw [integral_sub (int_add (msW.integrable_sq.const_mul (v⁻¹ ^ 2)) hD.integrable_sq)
      (i1.const_mul (2 * v⁻¹)),
      integral_add (msW.integrable_sq.const_mul (v⁻¹ ^ 2)) hD.integrable_sq, integral_const_mul,
      integral_const_mul]
    have h1 : v⁻¹ ^ 2 * ∫ x, (s x * W x) ^ 2 ∂P ≤ 1 := by
      calc _ ≤ v⁻¹ ^ 2 * p := mul_le_mul_of_nonneg_left c0 (sq_nonneg _)
        _ = 1 := by rw [← hv2]; field_simp
    have h2 : 2 * (1 - θ) ≤ 2 * v⁻¹ * ∫ x, s x * D x * W x ∂P := by
      calc 2 * (1 - θ) = 2 * v⁻¹ * (v * (1 - θ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hθ (by positivity)
    linarith
  have mR : MemLp (fun x => D x - E x) 2 P := hD.sub mE
  have c2 : ∫ x, (v⁻¹ * (s x * W x) - D x) * (D x - E x) ∂P ≤ √(2 * θ) := by
    have h1 := integral_abs_mul_le mS mR
    have h2 : √(∫ x, (D x - E x) ^ 2 ∂P) ≤ 1 := by
      rw [b1]; exact Real.sqrt_le_one.2 (by linarith)
    have h3 := Real.sqrt_le_sqrt c1
    calc _ ≤ ∫ x, |v⁻¹ * (s x * W x) - D x| * |D x - E x| ∂P :=
          integral_mono (mS.integrable_mul mR) (integrable_abs_mul mS mR) fun x => by
            simp only [Pi.mul_apply, ← abs_mul]; exact le_abs_self _
      _ ≤ _ := h1
      _ ≤ √(2 * θ) * 1 := mul_le_mul h3 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have c3 : ∫ x, v⁻¹ * (s x * W x) * (D x - E x) ∂P ≤ √(2 * θ) + ρ := by
    have e : ∀ x, v⁻¹ * (s x * W x) * (D x - E x) =
        (v⁻¹ * (s x * W x) - D x) * (D x - E x) + D x * (D x - E x) := fun x => by ring
    simp_rw [e]
    rw [integral_add (int_mul mS mR) (int_mul hD mR), b2]
    linarith
  have c4 : v * (1 - θ - √(2 * θ) - ρ) ≤ ∫ x, |E x| * W x ∂P := by
    have h1 : ∫ x, s x * E x * W x ∂P ≤ ∫ x, |E x| * W x ∂P := by
      have i1 : Integrable (fun x => s x * E x * W x) P := by
        refine (mE.integrable_mul msW).congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.mul_apply]; ring
      refine integral_mono i1 (mE.abs.integrable_mul mW) fun x => ?_
      refine mul_le_mul_of_nonneg_right ?_ (h x).1
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hs1 x)
    refine le_trans ?_ h1
    have e : ∀ x, s x * E x * W x =
        s x * D x * W x - v * (v⁻¹ * (s x * W x) * (D x - E x)) := fun x => by
      field_simp; ring
    have i1 : Integrable (fun x => s x * D x * W x) P := by
      refine (hD.integrable_mul msW).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    simp_rw [e]
    rw [integral_sub i1 ((int_mul (msW.const_mul v⁻¹) mR).const_mul v), integral_const_mul]
    have h2 := mul_le_mul_of_nonneg_left c3 hv0.le
    linarith
  have d1 : 2 * v * ∫ x, |E x| * W x ∂P - p * ∫ x, E x ^ 2 ∂P ≤ ∫ x, M x ^ 2 ∂P := by
    rw [← a2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((int_mul (mem_abs mE) mM).const_mul (2 * v)) (mE.integrable_sq.const_mul p)]
    refine integral_mono (((int_mul (mem_abs mE) mM).const_mul (2 * v)).sub
      (mE.integrable_sq.const_mul p)) mM.integrable_sq fun x => ?_
    simp only
    rw [← hv2, ← sq_abs (E x)]
    nlinarith [sq_nonneg (M x - v * |E x|)]
  rw [a1]
  refine le_trans ?_ d1
  have d2 := mul_le_mul_of_nonneg_left c4 (show 0 ≤ 2 * v by positivity)
  have d3 : ∫ x, E x ^ 2 ∂P ≤ 1 - ρ := by rw [hρ]; linarith
  have d4 := mul_le_mul_of_nonneg_left d3 h0.le
  have d5 := mul_le_mul_of_nonneg_left hρ1 h0.le
  have d6 : 2 * v * (v * (1 - θ - √(2 * θ) - ρ)) = p * (2 * (1 - θ - √(2 * θ) - ρ)) := by
    rw [← hv2]; ring
  rw [d6] at d2
  nlinarith

/-- One term of the sum over the times at which the weight becomes likely. -/
lemma piece (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) {p : ℝ} (hp : ∫ x, W x ∂P = p)
    {Z B : Ω → ℝ} (hZ : MemLp Z 2 P) (hB : MemLp B 2 P) (T : Set Ω) {c q : ℝ}
    (hq : ∫ x, (max (|B x| - c) 0) ^ 2 ∂P ≤ q) :
    ∫ x in T, |Z x| * W x ∂P ≤ c * ∫ x in T, W x ∂P + √q * √p +
      √(∫ x in T, (Z x - B x) ^ 2 ∂P) * √(∫ x in T, W x ∂P) := by
  have mW : MemLp W 2 P := weight_memLp hW h
  have iW : Integrable W P := integrable_weight hW.aestronglyMeasurable h
  have mBc : MemLp (fun x => |B x| - c) 2 P := (mem_abs hB).sub (memLp_const c)
  have mF : MemLp (fun x => max (|B x| - c) 0) 2 P := by
    refine mBc.of_le (mBc.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right (|B x| - c) 0)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have mR : MemLp (fun x => Z x - B x) 2 P := hZ.sub hB
  have h1 := integral_abs_mul_le (mR.restrict T) (mW.restrict T)
  have h2 := integral_abs_mul_le mF mW
  have i0 : Integrable (fun x => c * W x) (P.restrict T) := iW.integrableOn.const_mul c
  have i1 := integrable_abs_mul (mR.restrict T) (mW.restrict T)
  have i2 := integrable_abs_mul mF mW
  have i3 := integrable_abs_mul (mF.restrict T) (mW.restrict T)
  have h3 : ∫ x in T, |Z x| * W x ∂P ≤
      ∫ x in T, (c * W x + |max (|B x| - c) 0| * |W x|) + |Z x - B x| * |W x| ∂P := by
    refine integral_mono (int_mul (mem_abs hZ) mW).integrableOn
      (int_add (int_add i0 i3) i1) fun x => ?_
    simp only
    rw [abs_of_nonneg (h x).1, abs_of_nonneg (le_max_right (|B x| - c) 0), ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h x).1
    have h4 := abs_sub_abs_le_abs_sub (Z x) (B x)
    linarith [le_max_left (|B x| - c) 0]
  rw [integral_add (int_add i0 i3) i1, integral_add i0 i3, integral_const_mul] at h3
  have h4 : ∫ x in T, |max (|B x| - c) 0| * |W x| ∂P ≤ √q * √p := by
    refine (setIntegral_le_integral i2 (Filter.Eventually.of_forall fun x =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (h2.trans ?_)
    refine mul_le_mul (Real.sqrt_le_sqrt hq) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    have := weight_sq (P := P) hW h Set.univ
    rwa [setIntegral_univ, setIntegral_univ, hp] at this
  have h5 : √(∫ x in T, W x ^ 2 ∂P) ≤ √(∫ x in T, W x ∂P) := Real.sqrt_le_sqrt (weight_sq hW h T)
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (∫ x in T, (Z x - B x) ^ 2 ∂P))
  linarith

end weight

end Access.Timing

#print axioms Access.Timing.early
#print axioms Access.Timing.piece
