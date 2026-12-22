import Smooth

/-! The change of a noise average when part of its input is redrawn. -/

open MeasureTheory ProbabilityTheory Real Matrix Filter
open scoped ENNReal

namespace Access.Exposure

variable {ι : Type*} [Fintype ι]

/-- A point on the arc between two inputs, scaled by `c`, and its velocity. -/
noncomputable def place (c θ : ℝ) (q : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  (c * cos θ) • q.1 + (c * sin θ) • q.2

noncomputable def speed (c θ : ℝ) (q : (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  (-(c * sin θ)) • q.1 + (c * cos θ) • q.2

section derivative
variable (c : ℝ) (q : (ι → ℝ) × (ι → ℝ))

/-- A bound for the coordinates of both. -/
noncomputable def cap (i : ι) : ℝ := |c| * (|q.1 i| + |q.2 i|)

omit [Fintype ι] in
lemma cap_nonneg (i : ι) : 0 ≤ cap c q i := by unfold cap; positivity

omit [Fintype ι] in
lemma place_le (θ : ℝ) (i : ι) : |place c θ q i| ≤ cap c q i := by
  simp only [place, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cap]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, mul_add]
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg c) (abs_cos_le_one θ)) (abs_nonneg (q.1 i))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg c) (abs_sin_le_one θ)) (abs_nonneg (q.2 i))
  linarith

omit [Fintype ι] in
lemma speed_le (θ : ℝ) (i : ι) : |speed c θ q i| ≤ cap c q i := by
  simp only [speed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cap]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, mul_add]
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg c) (abs_sin_le_one θ)) (abs_nonneg (q.1 i))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg c) (abs_cos_le_one θ)) (abs_nonneg (q.2 i))
  linarith

omit [Fintype ι] in
lemma place_deriv (θ : ℝ) (i : ι) :
    HasDerivAt (fun t => place c t q i) (speed c θ q i) θ := by
  have h1 := (((hasDerivAt_cos θ).const_mul c).mul_const (q.1 i)).add
    (((hasDerivAt_sin θ).const_mul c).mul_const (q.2 i))
  refine h1.congr_deriv ?_
  simp only [speed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The exponential bound used under the integral. -/
noncomputable def length (z : ι → ℝ) : ℝ := ∑ i, |z i| * cap c q i

lemma dot_length (z : ι → ℝ) {p : ι → ℝ} (hp : ∀ i, |p i| ≤ cap c q i) :
    |z ⬝ᵥ p| ≤ length c q z := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)

lemma length_integrable : Integrable (fun z => exp (2 * length c q z)) (gv ι) := by
  have e1 : ∀ z : ι → ℝ, exp (2 * length c q z) = ∏ i, exp (2 * cap c q i * |z i|) := fun z => by
    rw [← exp_sum, length, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [e1]
  refine Integrable.fintype_prod (f := fun i (x : ℝ) => exp (2 * cap c q i * |x|)) fun i => ?_
  refine ((integrable_exp_mul_gaussianReal (2 * cap c q i)).add
    (integrable_exp_mul_gaussianReal (-(2 * cap c q i)))).mono' (by fun_prop)
      (Eventually.of_forall fun x => ?_)
  rw [norm_of_nonneg (exp_pos _).le]
  simp only [Pi.add_apply]
  rcases abs_choice x with h | h <;> rw [h]
  · linarith [exp_pos (-(2 * cap c q i) * x)]
  · rw [mul_neg, ← neg_mul]; linarith [exp_pos (2 * cap c q i * x)]

/-- Derivative of a noise average along the arc. -/
lemma average_deriv {f : (ι → ℝ) → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) (θ : ℝ) :
    HasDerivAt (fun t => ∫ z, f (z + place c t q) ∂(gv ι))
      (∫ z, f (z + place c θ q) * (z ⬝ᵥ speed c θ q) ∂(gv ι)) θ := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  set m2 := ∑ i, cap c q i ^ 2 with hm2
  have mdot : ∀ p : ι → ℝ, Measurable fun z : ι → ℝ => z ⬝ᵥ p := fun p =>
    measurable_dot measurable_id measurable_const
  let G : ℝ → (ι → ℝ) → ℝ := fun t z =>
    exp (z ⬝ᵥ place c t q - place c t q ⬝ᵥ place c t q / 2) * f z
  let G' : ℝ → (ι → ℝ) → ℝ := fun t z =>
    exp (z ⬝ᵥ place c t q - place c t q ⬝ᵥ place c t q / 2) *
      (z ⬝ᵥ speed c t q - place c t q ⬝ᵥ speed c t q) * f z
  have mG : ∀ t, Measurable (G t) := fun t =>
    (((mdot _).sub_const _).exp).mul hf
  have mG' : ∀ t, Measurable (G' t) := fun t =>
    ((((mdot _).sub_const _).exp).mul ((mdot _).sub_const _)).mul hf
  have elen : ∀ (z : ι → ℝ) t, exp (z ⬝ᵥ place c t q - place c t q ⬝ᵥ place c t q / 2) ≤
      exp (length c q z) := fun z t => by
    refine exp_le_exp.2 ?_
    have h1 := (le_abs_self _).trans (dot_length c q z (place_le c q t))
    have h2 := dot_nonneg' (place c t q)
    linarith
  have l0 : ∀ z, 0 ≤ length c q z := fun z =>
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (cap_nonneg c q i)
  have m20 : 0 ≤ m2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbound : ∀ z t, ‖G' t z‖ ≤ b * exp m2 * exp (2 * length c q z) := fun z t => by
    have h1 : |z ⬝ᵥ speed c t q - place c t q ⬝ᵥ speed c t q| ≤ length c q z + m2 := by
      refine (abs_sub _ _).trans (add_le_add (dot_length c q z (speed_le c q t)) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, sq]
      exact mul_le_mul (place_le c q t i) (speed_le c q t i) (abs_nonneg _) (cap_nonneg c q i)
    have h2 : length c q z + m2 ≤ exp (length c q z + m2) := by
      linarith [add_one_le_exp (length c q z + m2)]
    simp only [G', norm_mul, norm_eq_abs, abs_exp]
    calc _ ≤ exp (length c q z) * exp (length c q z + m2) * b :=
          mul_le_mul (mul_le_mul (elen z t) (h1.trans h2) (abs_nonneg _) (exp_pos _).le) (hb z)
            (abs_nonneg _) (by positivity)
      _ = _ := by
          rw [exp_add, two_mul, exp_add]; ring
  have hint := (length_integrable c q).const_mul (b * exp m2)
  have hG0 : Integrable (G θ) (gv ι) := by
    refine ((length_integrable c q).const_mul b).mono' (mG θ).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [G, norm_mul, norm_eq_abs, abs_exp]
    rw [mul_comm b]
    refine mul_le_mul ((elen z θ).trans (exp_le_exp.2 ?_)) (hb z) (abs_nonneg _) (exp_pos _).le
    linarith [l0 z]
  have hd : ∀ z t, HasDerivAt (fun t => G t z) (G' t z) t := fun z t => by
    have h1 : ∀ i, HasDerivAt (fun t => place c t q i) (speed c t q i) t :=
      fun i => place_deriv c q t i
    have h2 : HasDerivAt (fun t => z ⬝ᵥ place c t q) (z ⬝ᵥ speed c t q) t := by
      unfold dotProduct
      exact HasDerivAt.fun_sum fun i _ => (h1 i).const_mul (z i)
    have h3 : HasDerivAt (fun t => place c t q ⬝ᵥ place c t q)
        (2 * (place c t q ⬝ᵥ speed c t q)) t := by
      unfold dotProduct
      rw [Finset.mul_sum]
      exact HasDerivAt.fun_sum fun i _ => ((h1 i).mul (h1 i)).congr_deriv (by ring)
    refine ((h2.fun_sub (h3.div_const 2)).exp.mul_const (f z)).congr_deriv ?_
    simp only [G']
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gv ι) (F := G) (F' := G')
    (x₀ := θ) (s := Set.univ) univ_mem (Eventually.of_forall fun t => (mG t).aestronglyMeasurable)
    hG0 (mG' θ).aestronglyMeasurable (Eventually.of_forall fun z t _ => hbound z t) hint
    (Eventually.of_forall fun z t _ => hd z t)
  have e1 : (fun t => ∫ z, f (z + place c t q) ∂(gv ι)) = fun t => ∫ z, G t z ∂(gv ι) :=
    funext fun t => integral_shift hf _
  have e2 : ∫ z, f (z + place c θ q) * (z ⬝ᵥ speed c θ q) ∂(gv ι) = ∫ z, G' θ z ∂(gv ι) := by
    have h1 := integral_shift (F := fun x => f x * ((x - place c θ q) ⬝ᵥ speed c θ q))
      (hf.mul (measurable_dot (measurable_id.sub_const _) measurable_const)) (place c θ q)
    simp only [add_sub_cancel_right] at h1
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [G', sub_dotProduct]
    ring
  rw [e1, e2]
  exact key.2

end derivative

section law

/-- Rotating two independent Gaussian vectors gives two independent Gaussian vectors. -/
lemma turn_law (θ : ℝ) : ((gv ι).prod (gv ι)).map (fun q => (place 1 θ q, speed 1 θ q)) =
    (gv ι).prod (gv ι) := by
  let T : EuclideanSpace ℝ ι → ι → ℝ := fun x => x.ofLp
  have mT : Measurable T := WithLp.measurable_ofLp 2 _
  have h1 : (stdGaussian (EuclideanSpace ℝ ι)).map T = gv ι := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ),
      Measure.map_map mT (by fun_prop)]
    have h2 : (T ∘ fun x : ι → ℝ => ∑ i, x i • (EuclideanSpace.basisFun ι ℝ) i) = id := by
      classical
      funext x j
      simp [T, Pi.single_apply]
    rw [h2, Measure.map_id]
    rfl
  have m1 : Measurable fun q : (ι → ℝ) × (ι → ℝ) => (place 1 θ q, speed 1 θ q) := by
    unfold place speed; fun_prop
  have m2 : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (Blow.arc θ p, Blow.vel θ p) := by
    unfold Blow.arc Blow.vel; fun_prop
  have h3 := congrArg (Measure.map (Prod.map T T)) (Blow.rotated_law (E := EuclideanSpace ℝ ι) θ)
  rw [Measure.map_map (mT.prodMap mT) m2, ← Measure.map_prod_map _ _ mT mT, h1] at h3
  have h4 : (Prod.map T T ∘ fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      (Blow.arc θ p, Blow.vel θ p)) =
      (fun q : (ι → ℝ) × (ι → ℝ) => (place 1 θ q, speed 1 θ q)) ∘ Prod.map T T := by
    funext p
    refine Prod.ext ?_ ?_
    · funext i; simp [T, place, Blow.arc]
    · funext i; simp [T, speed, Blow.vel]
  rw [h4, ← Measure.map_map m1 (mT.prodMap mT), ← Measure.map_prod_map _ _ mT mT, h1] at h3
  exact h3

omit [Fintype ι] in
lemma place_scale (c θ : ℝ) (q : (ι → ℝ) × (ι → ℝ)) : place c θ q = c • place 1 θ q := by
  simp only [place, one_mul, smul_add, smul_smul]

omit [Fintype ι] in
lemma speed_scale (c θ : ℝ) (q : (ι → ℝ) × (ι → ℝ)) : speed c θ q = c • speed 1 θ q := by
  simp only [speed, one_mul, smul_add, smul_smul, mul_neg]

end law

section influence
variable {J : Type*} [Fintype J]

/-- Velocity of the noise average, one output coordinate. -/
noncomputable def drift (F : (ι → ℝ) → J → ℝ) (p v : ι → ℝ) (k : J) : ℝ :=
  ∫ z, F (z + p) k * (z ⬝ᵥ v) ∂(gv ι)

/-- The velocity is linear in the direction, with coefficients controlled by Bessel's inequality. -/
lemma drift_linear {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (p : ι → ℝ) :
    ∃ h : J → ι → ℝ, (∀ v k, drift F p v k = v ⬝ᵥ h k) ∧ ∑ k, h k ⬝ᵥ h k ≤ B := by
  have hk : ∀ x k, F x k ^ 2 ≤ B := fun x k =>
    (Finset.single_le_sum (f := fun k => F x k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)).trans (hB x)
  have mk : ∀ k, Measurable fun z => F (z + p) k := fun k =>
    (measurable_pi_apply k).comp (hF.comp (by fun_prop))
  have Lk : ∀ k, MemLp (fun z => F (z + p) k) 2 (gv ι) := fun k =>
    MemLp.of_bound (mk k).aestronglyMeasurable √B (Eventually.of_forall fun z => by
      rw [norm_eq_abs]; exact abs_le_sqrt (hk _ k))
  have Lz : ∀ i, MemLp (fun z : ι → ℝ => z i) 2 (gv ι) := fun i =>
    (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 (gv_coord i).2.1
  have i1 : ∀ k i, Integrable (fun z => F (z + p) k * z i) (gv ι) := fun k i =>
    (Lk k).integrable_mul (Lz i)
  refine ⟨fun k i => ∫ z, F (z + p) k * z i ∂(gv ι), fun v k => ?_, ?_⟩
  · have h1 : ∀ z : ι → ℝ, F (z + p) k * (z ⬝ᵥ v) = ∑ i, v i * (F (z + p) k * z i) := fun z => by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold drift
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => (i1 k i).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  · refine (Finset.sum_le_sum fun k _ => ?_).trans
      ((integral_finsetSum _ fun k _ => (Lk k).integrable_sq).symm.le.trans
        ((integral_mono (integrable_finsetSum _ fun k _ => (Lk k).integrable_sq)
          (integrable_const B) fun z => hB _).trans (by simp)))
    refine le_trans (le_of_eq ?_) (bessel (Lk k))
    exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- The velocity in a Gaussian direction has a bounded fourth moment. -/
lemma drift_fourth {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (p : ι → ℝ) :
    ∫⁻ v, ENNReal.ofReal ((∑ k, drift F p v k ^ 2) ^ 2) ∂(gv ι) ≤ ENNReal.ofReal (80 * B ^ 2) := by
  obtain ⟨h, e1, e2⟩ := drift_linear hF hB p
  simp_rw [e1]
  obtain ⟨i1, h2⟩ := fourth_sum h
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun v => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ e2 2) (by norm_num)
  exact Finset.sum_nonneg fun k _ => dot_nonneg' _

lemma drift_sq {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (p v : ι → ℝ) (k : J) :
    drift F p v k ^ 2 ≤ (v ⬝ᵥ v) * B := by
  obtain ⟨h, e1, e2⟩ := drift_linear hF hB p
  rw [e1]
  have h1 : (v ⬝ᵥ h k) ^ 2 ≤ (v ⬝ᵥ v) * (h k ⬝ᵥ h k) := by
    simp only [dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ e2) (dot_nonneg' v))
  exact Finset.single_le_sum (f := fun k => h k ⬝ᵥ h k) (fun k _ => dot_nonneg' _)
    (Finset.mem_univ k)

omit [Fintype J] in
lemma drift_scale (F : (ι → ℝ) → J → ℝ) (p v : ι → ℝ) (c : ℝ) (k : J) :
    drift F p (c • v) k = c * drift F p v k := by
  unfold drift
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype J] in
lemma measurable_drift {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) (k : J) :
    Measurable fun q : (ι → ℝ) × (ι → ℝ) => drift F q.1 q.2 k := by
  have h1 : Measurable fun x : ((ι → ℝ) × (ι → ℝ)) × (ι → ℝ) =>
      F (x.2 + x.1.1) k * (x.2 ⬝ᵥ x.1.2) :=
    ((measurable_pi_apply k).comp (hF.comp (by fun_prop))).mul
      (measurable_dot measurable_snd (measurable_snd.comp measurable_fst))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := gv ι)).measurable

/-- The average of `F` over Gaussian noise. -/
noncomputable def smear (F : (ι → ℝ) → J → ℝ) (p : ι → ℝ) (k : J) : ℝ :=
  ∫ z, F (z + p) k ∂(gv ι)

/-- Cauchy's inequality on an interval. -/
lemma interval_sq {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (h1 : IntervalIntegrable f volume 0 T)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 T) :
    (∫ x in (0 : ℝ)..T, f x) ^ 2 ≤ T * ∫ x in (0 : ℝ)..T, f x ^ 2 := by
  set I := ∫ x in (0 : ℝ)..T, f x
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..T, (f x - I / T) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun x _ => sq_nonneg _
  have e1 : ∀ x, (f x - I / T) ^ 2 = f x ^ 2 - 2 * (I / T) * f x + (I / T) ^ 2 := fun x => by ring
  simp_rw [e1] at h3
  rw [intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h3
  have e2 : 2 * (I / T) * I = 2 * (I ^ 2 / T) := by ring
  have e3 : T * (I / T) ^ 2 = I ^ 2 / T := by field_simp
  change 0 ≤ _ - 2 * (I / T) * I + _ at h3
  rw [e2, e3] at h3
  have h4 : I ^ 2 / T ≤ ∫ x in (0 : ℝ)..T, f x ^ 2 := by linarith
  rw [div_le_iff₀ hT] at h4
  linarith

/-- Squared velocity along the arc. -/
noncomputable def power (F : (ι → ℝ) → J → ℝ) (c : ℝ) (q : (ι → ℝ) × (ι → ℝ)) (θ : ℝ) : ℝ :=
  ∑ k, drift F (place c θ q) (speed c θ q) k ^ 2

omit [Fintype J] in
lemma measurable_along {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) (c : ℝ) (k : J) :
    Measurable fun x : ((ι → ℝ) × (ι → ℝ)) × ℝ =>
      drift F (place c x.2 x.1) (speed c x.2 x.1) k := by
  have mps : Measurable fun x : ((ι → ℝ) × (ι → ℝ)) × ℝ => (place c x.2 x.1, speed c x.2 x.1) := by
    unfold place speed; fun_prop
  exact (measurable_drift hF k).comp mps

lemma measurable_power {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) (c : ℝ) :
    Measurable fun x : ((ι → ℝ) × (ι → ℝ)) × ℝ => power F c x.1 x.2 :=
  Finset.measurable_sum _ fun k _ => (measurable_along hF c k).pow_const 2

lemma power_nonneg (F : (ι → ℝ) → J → ℝ) (c : ℝ) (q : (ι → ℝ) × (ι → ℝ)) (θ : ℝ) :
    0 ≤ power F c q θ := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bounded_interval {T b : ℝ} {f : ℝ → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ b) :
    IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_const (c := b)).mono_fun' mf.aestronglyMeasurable
    (Eventually.of_forall fun x => hf x)

lemma along_le {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (c : ℝ) (q : (ι → ℝ) × (ι → ℝ)) (k : J) (θ : ℝ) :
    drift F (place c θ q) (speed c θ q) k ^ 2 ≤ (∑ i, cap c q i ^ 2) * B := by
  have B0 : 0 ≤ B := (Finset.sum_nonneg fun k _ => sq_nonneg _).trans (hB 0)
  refine (drift_sq hF hB _ _ k).trans (mul_le_mul_of_nonneg_right ?_ B0)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (speed_le c q θ i) 2

lemma power_integrable {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (c T : ℝ) (q : (ι → ℝ) × (ι → ℝ)) :
    IntervalIntegrable (power F c q) volume 0 T ∧
      IntervalIntegrable (fun θ => power F c q θ ^ 2) volume 0 T := by
  have mq : Measurable fun θ : ℝ => (q, θ) := measurable_prodMk_left
  have mN : Measurable fun θ => power F c q θ := by
    have h := (measurable_power hF c).comp mq
    exact h
  have hN : ∀ θ, power F c q θ ≤ Fintype.card J * ((∑ i, cap c q i ^ 2) * B) := fun θ => by
    refine (Finset.sum_le_sum fun k _ => along_le hF hB c q k θ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨bounded_interval (b := Fintype.card J * ((∑ i, cap c q i ^ 2) * B)) mN fun θ => ?_,
    bounded_interval (b := (Fintype.card J * ((∑ i, cap c q i ^ 2) * B)) ^ 2) (mN.pow_const 2)
      fun θ => ?_⟩
  · rw [abs_of_nonneg (power_nonneg F c q θ)]; exact hN θ
  · rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (power_nonneg F c q θ) (hN θ) 2

/-- The change along the arc is controlled by the squared velocity. -/
lemma change_sq {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (c : ℝ) (q : (ι → ℝ) × (ι → ℝ)) :
    ∑ k, (smear F (c • q.2) k - smear F (c • q.1) k) ^ 2 ≤
      π / 2 * ∫ θ in (0 : ℝ)..π / 2, power F c q θ := by
  have T0 : 0 < π / 2 := by positivity
  have mq : Measurable fun θ : ℝ => (q, θ) := measurable_prodMk_left
  have mW : ∀ k, Measurable fun θ => drift F (place c θ q) (speed c θ q) k := fun k => by
    have h := (measurable_along hF c k).comp mq
    exact h
  have iW : ∀ k, IntervalIntegrable (fun θ => drift F (place c θ q) (speed c θ q) k)
      volume 0 (π / 2) := fun k =>
    bounded_interval (mW k) fun θ => abs_le_sqrt (along_le hF hB c q k θ)
  have iW2 : ∀ k, IntervalIntegrable (fun θ => drift F (place c θ q) (speed c θ q) k ^ 2)
      volume 0 (π / 2) := fun k =>
    bounded_interval ((mW k).pow_const 2) fun θ => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact along_le hF hB c q k θ
  have hF1 : ∀ k x, |F x k| ≤ √B := fun k x => abs_le_sqrt
    ((Finset.single_le_sum (f := fun k => F x k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)).trans (hB x))
  have e1 : ∀ k, smear F (c • q.2) k - smear F (c • q.1) k =
      ∫ θ in (0 : ℝ)..π / 2, drift F (place c θ q) (speed c θ q) k := by
    intro k
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π / 2)
      (f := fun t => ∫ z, F (z + place c t q) k ∂(gv ι))
      (f' := fun θ => drift F (place c θ q) (speed c θ q) k)
      (fun θ _ => average_deriv c q (f := fun x => F x k)
        ((measurable_pi_apply k).comp hF) (hF1 k) θ) (iW k)
    rw [h1]
    have h2 : place c (π / 2) q = c • q.2 := by simp [place]
    have h3 : place c 0 q = c • q.1 := by simp [place]
    simp only [smear, h2, h3]
  have e2 : ∫ θ in (0 : ℝ)..π / 2, power F c q θ =
      ∑ k, ∫ θ in (0 : ℝ)..π / 2, drift F (place c θ q) (speed c θ q) k ^ 2 :=
    intervalIntegral.integral_finsetSum fun k _ => iW2 k
  rw [e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [e1]
  exact interval_sq T0 (iW k) (iW2 k)

lemma change_fourth {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (c : ℝ) (q : (ι → ℝ) × (ι → ℝ)) :
    ENNReal.ofReal ((∑ k, (smear F (c • q.2) k - smear F (c • q.1) k) ^ 2) ^ 2) ≤
      ENNReal.ofReal ((π / 2) ^ 3) *
        ∫⁻ θ in Set.Ioc 0 (π / 2), ENNReal.ofReal (power F c q θ ^ 2) := by
  have T0 : 0 < π / 2 := by positivity
  obtain ⟨iN, iN2⟩ := power_integrable hF hB c (π / 2) q
  have h2 := interval_sq T0 iN iN2
  have h3 : (∑ k, (smear F (c • q.2) k - smear F (c • q.1) k) ^ 2) ^ 2 ≤
      (π / 2) ^ 3 * ∫ θ in (0 : ℝ)..π / 2, power F c q θ ^ 2 := by
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg _)
      (change_sq hF hB c q) 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg (π / 2))).trans (le_of_eq ?_)
    ring
  refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le T0.le,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le T0.le).1 iN2)
      (Eventually.of_forall fun θ => sq_nonneg _)]

/-- At one angle the point and the direction are independent Gaussian vectors. -/
lemma angle_fourth {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (c θ : ℝ) :
    ∫⁻ q, ENNReal.ofReal (power F c q θ ^ 2) ∂((gv ι).prod (gv ι)) ≤
      ENNReal.ofReal (c ^ 4 * (80 * B ^ 2)) := by
  let H : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (c ^ 4) * ENNReal.ofReal ((∑ k, drift F (c • x.1) x.2 k ^ 2) ^ 2)
  have m0 : ∀ k, Measurable fun x : (ι → ℝ) × (ι → ℝ) => drift F (c • x.1) x.2 k := fun k =>
    (measurable_drift hF k).comp
      (by fun_prop : Measurable fun x : (ι → ℝ) × (ι → ℝ) => (c • x.1, x.2))
  have m1 : Measurable fun x : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal ((∑ k, drift F (c • x.1) x.2 k ^ 2) ^ 2) :=
    ((Finset.measurable_sum _ fun k _ => (m0 k).pow_const 2).pow_const 2).ennreal_ofReal
  have mH : Measurable H := m1.const_mul _
  have mt : Measurable fun q : (ι → ℝ) × (ι → ℝ) => (place 1 θ q, speed 1 θ q) := by
    unfold place speed; fun_prop
  have e1 : ∀ q, ENNReal.ofReal (power F c q θ ^ 2) = H (place 1 θ q, speed 1 θ q) := fun q => by
    simp only [power, H]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [place_scale c, speed_scale c, drift_scale, mul_pow, ← Finset.mul_sum]
    ring
  simp_rw [e1]
  rw [← lintegral_map mH mt, turn_law, lintegral_prod _ mH.aemeasurable]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (c ^ 4 * (80 * B ^ 2)) ∂(gv ι) := by
        refine lintegral_mono fun p => ?_
        have mp : Measurable fun v : ι → ℝ => (p, v) := measurable_prodMk_left
        have m4 : Measurable fun v : ι → ℝ =>
            ENNReal.ofReal ((∑ k, drift F (c • p) v k ^ 2) ^ 2) := by
          have h := m1.comp mp
          exact h
        simp only [H]
        rw [lintegral_const_mul _ m4, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_right (drift_fourth hF hB _) _
    _ = _ := by simp

/-- **Influence bound.** Redrawing the input of a noise average changes it by an amount whose
fourth moment is of order `c ^ 4`, whatever the dimension. -/
theorem influence {F : (ι → ℝ) → J → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x, ∑ k, F x k ^ 2 ≤ B) (c : ℝ) :
    ∫⁻ q, ENNReal.ofReal ((∑ k, (smear F (c • q.2) k - smear F (c • q.1) k) ^ 2) ^ 2)
      ∂((gv ι).prod (gv ι)) ≤ ENNReal.ofReal ((π / 2) ^ 4 * (c ^ 4 * (80 * B ^ 2))) := by
  refine (lintegral_mono (change_fourth hF hB c)).trans ?_
  have m3 : Measurable fun x : ((ι → ℝ) × (ι → ℝ)) × ℝ => ENNReal.ofReal (power F c x.1 x.2 ^ 2) :=
    ((measurable_power hF c).pow_const 2).ennreal_ofReal
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' m3),
    lintegral_lintegral_swap m3.aemeasurable]
  refine (mul_le_mul_right (lintegral_mono fun θ => angle_fourth hF hB c θ) _).trans (le_of_eq ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end influence

end Access.Exposure

#print axioms Access.Exposure.average_deriv
#print axioms Access.Exposure.turn_law
#print axioms Access.Exposure.influence
