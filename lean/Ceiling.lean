import Hitting
import Partial

/-! The score of every output law of the scalar prediction problem is at most
`u + (2√2/3 + o(1)) √(p log (1/p))`, here with explicit error terms. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

/-- A coordinate of a Gaussian vector. -/
lemma gauss_coord {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (i : Fin r) :
    (gauss A).map (fun x => x i) = gaussianReal 0 (A i i).toNNReal := by
  have h := (measurePreserving_eval_multivariateGaussian (μ := 0) hA (i := i)).map_eq
  rw [gauss, Measure.map_map (by fun_prop) (by fun_prop)]
  exact h

lemma quad_coord {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    (Pi.single i 1 : Fin r → ℝ) ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := by simp

section scalar
variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

lemma past_memLp (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) :
    MemLp (fun x : Input 1 J => past j x 0) 2 (inputs J S) := by
  have h1 : MemLp (fun y : Fin 1 → ℝ => y 0) 2 ((inputs J S).map (past j)) := by
    rw [past_law hS hj]
    exact (memLp_pi_iff.1 (gauss_memLp (S j))) 0
  exact h1.comp_measurePreserving ⟨measurable_partialSum _, rfl⟩

/-- The sum of the first increments rarely exceeds its scale by much. -/
lemma past_peak (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1)
    (h : S j 0 0 ≤ t) :
    ∫ x, (max (|past j x 0| - a * √t) 0) ^ 2 ∂(inputs J S) ≤ Real.exp (-a ^ 2 / 2) := by
  have h1 := Peak.peak_scaled ha ((hS.nonneg hj).diag_nonneg (i := 0)) h ht
  rw [← gauss_coord (hS.nonneg hj), ← past_law hS hj,
    Measure.map_map (by fun_prop) (measurable_partialSum _),
    integral_map ((by fun_prop : Measurable fun x : Fin 1 → ℝ => x 0).comp
      (measurable_partialSum _)).aemeasurable (by fun_prop :
        Measurable fun x : ℝ => (max (|x| - a * √t) 0) ^ 2).aestronglyMeasurable] at h1
  exact h1

lemma schedule_le (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) : S j 0 0 ≤ 1 := by
  have h := (hS.le_one hj).diag_nonneg (i := 0)
  rw [Matrix.sub_apply, one_apply_eq] at h
  linarith

/-- The bound on the score of an output law. -/
theorem output_score {u : ℝ} (hu : 0 < u) (hS : Schedule J S) {D : Input 1 J → Fin 1 → ℝ}
    (hD : Delayed J S 1 D) {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) {k : ℕ} (hk : 0 < k) {δ θ : ℝ}
    (hδ : 0 < δ) (hθ : θ = √p * (√(2 * Real.log (1 / p)) + 1) / u) :
    score p (outputLaw J S u D) ≤ u + √p * (√(2 * Real.log (1 / p)) *
      (2 / 3 + 1 / k + (δ + (2 * θ + 2 * √(2 * θ)))) + (k + 1) + 1 / √δ) := by
  set P := inputs J S with hP
  set a := √(2 * Real.log (1 / p)) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hq : Real.exp (-a ^ 2 / 2) = p := by
    rw [ha, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div h0).2 h1))),
      one_div, Real.log_inv]
    rw [show -(2 * -Real.log p) / 2 = Real.log p by ring, Real.exp_log h0]
  have hv0 : 0 < √p := Real.sqrt_pos.2 h0
  have hv2 : √p * √p = p := Real.mul_self_sqrt h0.le
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set E := a * (2 / 3 + 1 / k + (δ + (2 * θ + 2 * √(2 * θ)))) + (k + 1) + 1 / √δ with hE
  have hE0 : 0 ≤ E := by positivity
  let Y : Input 1 J → Fin 1 → ℝ := fun x => ∑ j, x.2 j + u • D x
  have mY : Measurable Y := by have := hD.meas; fun_prop
  have : IsProbabilityMeasure (outputLaw J S u D) :=
    Measure.isProbabilityMeasure_map mY.aemeasurable
  refine score_le h0 h1 fun w hw => ?_
  obtain ⟨w1, w2, w3⟩ := hw
  let W : Input 1 J → ℝ := fun x => w (Y x)
  have mW : Measurable W := w1.comp mY
  have hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := fun x => w2 _
  have hWp : ∫ x, W x ∂P = p := by
    rw [← w3, outputLaw, integral_map mY.aemeasurable w1.aestronglyMeasurable]
  have LW : MemLp W 2 P := Timing.weight_memLp mW hW
  have e0 : ∫ y, |y 0| * w y ∂(outputLaw J S u D) = ∫ x, |Y x 0| * W x ∂P := by
    exact integral_map (μ := P) (f := fun y : Fin 1 → ℝ => |y 0| * w y) mY.aemeasurable
      (measurable_mag.mul w1).aestronglyMeasurable
  rw [e0]
  let Z : Input 1 J → ℝ := fun x => past J x 0
  have eZ : ∀ x : Input 1 J, (∑ j, x.2 j) 0 = Z x := by
    intro x
    simp only [Z, past, partialSum, Fin.is_lt, if_true]
  have LZ : MemLp Z 2 P := past_memLp hS le_rfl
  let D0 : Input 1 J → ℝ := fun x => D x 0
  have LD : MemLp D0 2 P := (memLp_pi_iff.1 hD.sq) 0
  have hD1 : ∫ x, D0 x ^ 2 ∂P ≤ 1 := by
    have h2 := hD.total (Pi.single 0 1)
    rw [quad_coord, one_apply_eq] at h2
    simpa only [single_one_dotProduct] using h2
  let s : Input 1 J → ℝ := fun x => if 0 ≤ Y x 0 then 1 else -1
  have ms : Measurable s := Measurable.ite
    (measurableSet_le measurable_const ((measurable_pi_apply 0).comp mY)) measurable_const
    measurable_const
  have hs1 : ∀ x, |s x| ≤ 1 := fun x => by simp only [s]; split_ifs <;> simp
  have hsY : ∀ x, |Y x 0| = s x * (Z x + u * D0 x) := fun x => by
    have e1 : Y x 0 = Z x + u * D0 x := by rw [← eZ]; rfl
    rw [← e1]
    simp only [s]
    split_ifs with h2
    · rw [abs_of_nonneg h2, one_mul]
    · rw [abs_of_neg (not_le.1 h2), neg_one_mul]
  have LsW : MemLp (fun x => s x * W x) 2 P :=
    MemLp.of_bound (ms.mul mW).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW x).1]
      exact mul_le_one₀ (hs1 x) (hW x).1 (hW x).2)
  have iD : Integrable (fun x => s x * D0 x * W x) P :=
    (Timing.int_mul LD LsW).congr (Filter.Eventually.of_forall fun x => by simp only; ring)
  have iZ : Integrable (fun x => |Z x| * W x) P := Timing.int_mul (Timing.mem_abs LZ) LW
  have main : ∫ x, |Y x 0| * W x ∂P ≤
      ∫ x, |Z x| * W x ∂P + u * ∫ x, s x * D0 x * W x ∂P := by
    rw [← integral_const_mul, ← integral_add iZ (iD.const_mul u)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      mul_nonneg (abs_nonneg _) (hW x).1) (Timing.int_add iZ (iD.const_mul u))
      (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [hsY]
    have h2 : s x * Z x ≤ |Z x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hs1 x)
    nlinarith [mul_le_mul_of_nonneg_right h2 (hW x).1]
  have hqZ : ∫ x, (max (|Z x| - a) 0) ^ 2 ∂P ≤ p := by
    have h2 := past_peak hS le_rfl ha0 le_rfl (schedule_le hS le_rfl)
    rwa [Real.sqrt_one, mul_one, hq] at h2
  by_cases hc : ∫ x, |Y x 0| * W x ∂P ≤ √p * u
  · refine hc.trans (mul_le_mul_of_nonneg_left ?_ hv0.le)
    have := mul_nonneg hv0.le hE0
    linarith
  -- the displacement nearly attains its largest mean against the weight
  have crude : ∫ x, |Z x| * W x ∂P ≤ p * (a + 1) := by
    have h2 := Timing.piece mW hW hWp LZ LZ Set.univ hqZ
    simp only [setIntegral_univ, hWp, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, Real.sqrt_zero, zero_mul, add_zero, hv2] at h2
    linarith
  have near : √p * (1 - θ) ≤ ∫ x, s x * D0 x * W x ∂P := by
    have h2 : u * (√p * (1 - θ)) ≤ u * ∫ x, s x * D0 x * W x ∂P := by
      have h3 : u * (√p * (1 - θ)) = √p * u - √p * √p * (a + 1) := by rw [hθ]; field_simp
      rw [h3, hv2]
      linarith [not_le.1 hc]
    exact le_of_mul_le_mul_left h2 hu
  -- the times of the grid
  let c : ℕ → ℕ := fun i => Nat.findGreatest (fun j => S j 0 0 ≤ (i : ℝ) / k) J
  have c1 : ∀ i, c i ≤ J := fun i => Nat.findGreatest_le J
  have c2 : ∀ i, S (c i) 0 0 ≤ (i : ℝ) / k := fun i =>
    Nat.findGreatest_spec (P := fun j => S j 0 0 ≤ (i : ℝ) / k) (Nat.zero_le J)
      (by rw [hS.zero]; rw [Matrix.zero_apply]; positivity)
  have c3 : ∀ i < k, c i < J := by
    intro i hi
    refine lt_of_le_of_ne (c1 i) fun h2 => ?_
    have h3 := c2 i
    rw [h2, hS.one, one_apply_eq, le_div_iff₀ hk0, one_mul] at h3
    exact absurd (Nat.cast_le.1 h3) (not_le.2 hi)
  have c4 : ∀ i < k, (i : ℝ) / k ≤ S (c i + 1) 0 0 := fun i hi =>
    (not_le.1 (Nat.findGreatest_is_greatest (P := fun j => S j 0 0 ≤ (i : ℝ) / k)
      (Nat.lt_succ_self _) (c3 i hi))).le
  have c5 : Monotone c := fun i j hij =>
    Nat.findGreatest_mono_left (fun n hn => hn.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hk0.le)) J
  have b1 : ∀ i < k, (i : ℝ) / k ≤ 1 := fun i hi => by
    rw [div_le_one hk0]; exact Nat.cast_le.2 hi.le
  have known : ∀ i < k, p * ((i : ℝ) / k - (2 * θ + 2 * √(2 * θ))) ≤
      ∫ x, W x * (P[W | before 1 J (c i)]) x ∂P := by
    intro i hi
    refine Timing.early mW hW h0 hWp LD hD1 ms hs1 near (before_le 1 J (c i)) (by positivity) ?_
    have h2 := hD.delay (c i) (c3 i hi) (Pi.single 0 1)
    rw [quad_coord, Matrix.sub_apply, one_apply_eq] at h2
    simp only [single_one_dotProduct, Pi.sub_apply] at h2
    refine le_trans ?_ (h2.trans (by linarith [c4 i hi]))
    refine condExp_best (before_le 1 J (c i)) LD ((memLp_pi_iff.1 (hD.sq.condExp (by norm_num))) 0)
      ?_
    exact (continuous_apply 0).comp_stronglyMeasurable stronglyMeasurable_condExp
  have key := Timing.hitting mW hW h0 hWp LZ (β := fun i x => past (c i) x 0)
    (fun i => past_memLp hS (c1 i)) (G := fun i => before 1 J (c i))
    (fun i => before_le 1 J (c i)) (fun i j hij => before_mono 1 J (c5 hij)) hk ha0
    (fun i hi => by
      have h2 := past_peak hS (c1 i) ha0 (b1 i hi) (c2 i)
      rwa [hq] at h2) hqZ
    (fun i _ T hT => by
      have h2 := rest_sq hS (c1 i) (Pi.single 0 1) hT
      rw [quad_coord, Matrix.sub_apply, one_apply_eq] at h2
      simp only [single_one_dotProduct] at h2
      have h3 : ∀ x : Input 1 J, Z x - past (c i) x 0 = rest (c i) x 0 := fun x => by
        rw [← eZ, ← past_add_rest (c i) x, Pi.add_apply]; ring
      simp_rw [h3]
      rw [h2]
      refine mul_le_of_le_one_right measureReal_nonneg ?_
      linarith [(hS.nonneg (c1 i)).diag_nonneg (i := 0)]) hδ known
  have last : ∫ x, s x * D0 x * W x ∂P ≤ √p := by
    have h2 := integral_abs_mul_le LD LW
    have h3 : √(∫ x, D0 x ^ 2 ∂P) ≤ 1 := Real.sqrt_le_one.2 hD1
    have h4 : √(∫ x, W x ^ 2 ∂P) ≤ √p := by
      have := Timing.weight_sq (P := P) mW hW Set.univ
      rw [setIntegral_univ, setIntegral_univ, hWp] at this
      exact Real.sqrt_le_sqrt this
    calc _ ≤ ∫ x, |D0 x| * |W x| ∂P := by
          refine integral_mono iD (integrable_abs_mul LD LW) fun x => ?_
          simp only
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_of_le_one_left (by positivity) (hs1 x)
      _ ≤ 1 * √p := h2.trans (mul_le_mul h3 h4 (Real.sqrt_nonneg _) zero_le_one)
      _ = √p := one_mul _
  have h2 := mul_le_mul_of_nonneg_left last hu.le
  calc ∫ x, |Y x 0| * W x ∂P
      ≤ a * (p * (2 / 3 + 1 / k + (δ + (2 * θ + 2 * √(2 * θ))))) + (k + 1) * (√p * √p) +
          p / √δ + u * √p := by linarith
    _ = √p * (u + √p * E) := by
        have e2 : √p * (u + √p * E) = √p * u + (√p * √p) * E := by ring
        rw [e2, hv2, hE]; ring

end scalar

end Access

#print axioms Access.output_score
