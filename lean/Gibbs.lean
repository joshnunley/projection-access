import Smooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Weighted averages on a finite set of states, their derivatives in a linear term, and Gaussian
integration by parts. These are the tools for the positivity of overlaps in Section 6. -/

open MeasureTheory ProbabilityTheory Real Matrix Access.Exposure
open scoped ENNReal Topology

namespace Access.Gibbs

section finite

variable {S : Type} [Fintype S] (w a b : S → ℝ)

/-- The normalizer. -/
noncomputable def total : ℝ := ∑ σ, w σ * exp (a σ)

/-- The weight of a state. -/
noncomputable def pr (σ : S) : ℝ := w σ * exp (a σ) / total w a

/-- The average over states. -/
noncomputable def ev (f : S → ℝ) : ℝ := ∑ σ, pr w a σ * f σ

/-- The average over several independent states. -/
noncomputable def rep {n : ℕ} (f : (Fin n → S) → ℝ) : ℝ := ∑ s : Fin n → S, (∏ l, pr w a (s l)) * f s

variable {w}

lemma total_pos [Nonempty S] (hw : ∀ σ, 0 < w σ) : 0 < total w a :=
  Finset.sum_pos (fun σ _ => mul_pos (hw σ) (exp_pos _)) Finset.univ_nonempty

lemma pr_nonneg [Nonempty S] (hw : ∀ σ, 0 < w σ) (σ : S) : 0 ≤ pr w a σ :=
  div_nonneg (mul_pos (hw σ) (exp_pos _)).le (total_pos a hw).le

lemma pr_sum [Nonempty S] (hw : ∀ σ, 0 < w σ) : ∑ σ, pr w a σ = 1 := by
  unfold pr
  rw [← Finset.sum_div]
  exact div_self (total_pos a hw).ne'

lemma ev_const [Nonempty S] (hw : ∀ σ, 0 < w σ) (c : ℝ) : ev w a (fun _ => c) = c := by
  unfold ev
  rw [← Finset.sum_mul, pr_sum a hw, one_mul]

lemma ev_mono [Nonempty S] (hw : ∀ σ, 0 < w σ) {f g : S → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    ev w a f ≤ ev w a g :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (pr_nonneg a hw σ)

lemma ev_add (f g : S → ℝ) : ev w a (fun σ => f σ + g σ) = ev w a f + ev w a g := by
  unfold ev
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

lemma ev_sub (f g : S → ℝ) : ev w a (fun σ => f σ - g σ) = ev w a f - ev w a g := by
  unfold ev
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

lemma ev_const_mul (c : ℝ) (f : S → ℝ) : ev w a (fun σ => c * f σ) = c * ev w a f := by
  unfold ev
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

lemma ev_sum {J : Type*} (s : Finset J) (f : J → S → ℝ) :
    ev w a (fun σ => ∑ j ∈ s, f j σ) = ∑ j ∈ s, ev w a (f j) := by
  unfold ev
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _

lemma abs_ev_le [Nonempty S] (hw : ∀ σ, 0 < w σ) {f : S → ℝ} {B : ℝ} (h : ∀ σ, |f σ| ≤ B) :
    |ev w a f| ≤ B := by
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← ev_const (w := w) a hw (-B)]
    exact ev_mono a hw fun σ => (abs_le.1 (h σ)).1
  · exact (ev_mono a hw fun σ => (abs_le.1 (h σ)).2).trans_eq (ev_const a hw B)

lemma ev_nonneg [Nonempty S] (hw : ∀ σ, 0 < w σ) {f : S → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ ev w a f :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (pr_nonneg a hw σ) (h σ)

lemma ev_le_sum [Nonempty S] (hw : ∀ σ, 0 < w σ) {f : S → ℝ} (h : ∀ σ, 0 ≤ f σ) :
    ev w a f ≤ ∑ σ, f σ := by
  refine Finset.sum_le_sum fun σ _ => mul_le_of_le_one_left (h σ) ?_
  rw [← pr_sum a hw]
  exact Finset.single_le_sum (fun τ _ => pr_nonneg a hw τ) (Finset.mem_univ σ)

/-! Replicas. -/

lemma rep_mass [Nonempty S] (hw : ∀ σ, 0 < w σ) (n : ℕ) :
    ∑ s : Fin n → S, ∏ l, pr w a (s l) = 1 := by
  rw [← Fintype.prod_sum fun (_ : Fin n) σ => pr w a σ]
  simp only [pr_sum a hw, Finset.prod_const_one]

lemma rep_mono [Nonempty S] (hw : ∀ σ, 0 < w σ) {n : ℕ} {f g : (Fin n → S) → ℝ}
    (h : ∀ s, f s ≤ g s) : rep w a f ≤ rep w a g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s)
    (Finset.prod_nonneg fun _ _ => pr_nonneg a hw _)

lemma rep_const [Nonempty S] (hw : ∀ σ, 0 < w σ) {n : ℕ} (c : ℝ) :
    rep w a (fun _ : Fin n → S => c) = c := by
  unfold rep
  rw [← Finset.sum_mul, rep_mass a hw, one_mul]

lemma abs_rep_le [Nonempty S] (hw : ∀ σ, 0 < w σ) {n : ℕ} {f : (Fin n → S) → ℝ} {B : ℝ}
    (h : ∀ s, |f s| ≤ B) : |rep w a f| ≤ B := by
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← rep_const (w := w) a hw (n := n) (-B)]
    exact rep_mono a hw fun s => (abs_le.1 (h s)).1
  · exact (rep_mono a hw fun s => (abs_le.1 (h s)).2).trans_eq (rep_const a hw B)

lemma rep_add {n : ℕ} (f g : (Fin n → S) → ℝ) :
    rep w a (fun s => f s + g s) = rep w a f + rep w a g := by
  unfold rep
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma rep_sub {n : ℕ} (f g : (Fin n → S) → ℝ) :
    rep w a (fun s => f s - g s) = rep w a f - rep w a g := by
  unfold rep
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma rep_const_mul {n : ℕ} (c : ℝ) (f : (Fin n → S) → ℝ) :
    rep w a (fun s => c * f s) = c * rep w a f := by
  unfold rep
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma rep_sum {J : Type*} {n : ℕ} (t : Finset J) (f : J → (Fin n → S) → ℝ) :
    rep w a (fun s => ∑ j ∈ t, f j s) = ∑ j ∈ t, rep w a (f j) := by
  unfold rep
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _

/-- A function of one of the states has its one state average. -/
lemma rep_coord [Nonempty S] (hw : ∀ σ, 0 < w σ) {n : ℕ} (i : Fin n) (h : S → ℝ) :
    rep w a (fun s => h (s i)) = ev w a h := by
  classical
  have e : ∀ s : Fin n → S, (∏ l, pr w a (s l)) * h (s i) =
      ∏ l, pr w a (s l) * (if l = i then h (s l) else 1) := fun s => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun l => h (s l)]
    simp
  unfold rep
  simp only [e]
  rw [← Fintype.prod_sum fun (l : Fin n) σ => pr w a σ * if l = i then h σ else 1,
    Finset.prod_eq_single i]
  · simp [ev]
  · intro l _ hl
    simp only [hl, if_false, mul_one, pr_sum a hw]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- One more state can be averaged first. -/
lemma rep_cons {n : ℕ} (F : (Fin (n + 1) → S) → ℝ) :
    rep w a F = rep w a (fun s : Fin n → S => ev w a fun τ => F (Fin.cons τ s)) := by
  unfold rep ev
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => S).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have e : (Fin.consEquiv fun _ : Fin (n + 1) => S) (τ, s) = Fin.cons τ s := rfl
  rw [e]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-! Derivatives in a linear term. -/

lemma total_deriv (w : S → ℝ) (t : ℝ) : HasDerivAt (fun t => total w fun σ => a σ + t * b σ)
    (∑ σ, w σ * exp (a σ + t * b σ) * b σ) t := by
  unfold total
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have h : HasDerivAt (fun t => a σ + t * b σ) (b σ) t := by
    simpa using ((hasDerivAt_id t).mul_const (b σ)).const_add (a σ)
  exact (h.exp.const_mul (w σ)).congr_deriv (by ring)

lemma log_deriv [Nonempty S] (hw : ∀ σ, 0 < w σ) (t : ℝ) :
    HasDerivAt (fun t => log (total w fun σ => a σ + t * b σ))
      (ev w (fun σ => a σ + t * b σ) b) t := by
  refine ((total_deriv a b w t).log (total_pos _ hw).ne').congr_deriv ?_
  unfold ev pr
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

lemma pr_deriv [Nonempty S] (hw : ∀ σ, 0 < w σ) (t : ℝ) (σ : S) :
    HasDerivAt (fun t => pr w (fun σ => a σ + t * b σ) σ)
      (pr w (fun σ => a σ + t * b σ) σ * (b σ - ev w (fun σ => a σ + t * b σ) b)) t := by
  have h : HasDerivAt (fun t => a σ + t * b σ) (b σ) t := by
    simpa using ((hasDerivAt_id t).mul_const (b σ)).const_add (a σ)
  have hZ := (total_pos (fun σ => a σ + t * b σ) hw).ne'
  have e : ev w (fun σ => a σ + t * b σ) b =
      (∑ τ, w τ * exp (a τ + t * b τ) * b τ) / total w fun σ => a σ + t * b σ := by
    unfold ev pr
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ => by ring
  refine ((h.exp.const_mul (w σ)).div (total_deriv a b w t) hZ).congr_deriv ?_
  rw [e]
  unfold pr
  field_simp

lemma prod_deriv [Nonempty S] (hw : ∀ σ, 0 < w σ) (t : ℝ) {n : ℕ} (s : Fin n → S) :
    HasDerivAt (fun t => ∏ l, pr w (fun σ => a σ + t * b σ) (s l))
      ((∏ l, pr w (fun σ => a σ + t * b σ) (s l)) *
        ∑ l, (b (s l) - ev w (fun σ => a σ + t * b σ) b)) t := by
  classical
  refine (HasDerivAt.fun_finsetProd fun l _ => pr_deriv a b hw t (s l)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]

/-- The logarithm of the normalizer lies above its tangents. -/
lemma secant [Nonempty S] (hw : ∀ σ, 0 < w σ) (c : ℝ) :
    c * ev w a b ≤ log (total w fun σ => a σ + c * b σ) - log (total w a) := by
  have hZ := total_pos a hw
  have key : exp (c * ev w a b) ≤ (total w fun σ => a σ + c * b σ) / total w a := by
    have e : (total w fun σ => a σ + c * b σ) / total w a = ∑ σ, pr w a σ * exp (c * b σ) := by
      unfold pr total
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun σ _ => by rw [exp_add]; ring
    have h : ∀ σ, exp (c * ev w a b) * (1 + (c * b σ - c * ev w a b)) ≤ exp (c * b σ) := fun σ => by
      have h1 := add_one_le_exp (c * b σ - c * ev w a b)
      have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (c * ev w a b)).le
      rw [← exp_add, add_sub_cancel] at h2
      linarith
    have h3 : ev w a (fun σ => exp (c * ev w a b) * (1 + (c * b σ - c * ev w a b))) =
        exp (c * ev w a b) := by
      rw [ev_const_mul, ev_add, ev_sub, ev_const a hw, ev_const a hw, ev_const_mul]
      ring
    rw [e, ← h3]
    exact ev_mono a hw h
  have := Real.log_le_log (exp_pos _) key
  rw [log_exp, log_div (total_pos _ hw).ne' hZ.ne'] at this
  exact this

end finite

section gauss

variable {ι : Type*} [Fintype ι]

/-- Gaussian integration by parts for a bounded function with a bounded derivative along one
direction. -/
lemma stein (v : ι → ℝ) {F F' : (ι → ℝ) → ℝ} (hF : Measurable F) (hF' : Measurable F')
    {B B' : ℝ} (bF : ∀ z, |F z| ≤ B) (bF' : ∀ z, |F' z| ≤ B')
    (d : ∀ z (t : ℝ), HasDerivAt (fun t : ℝ => F (z + t • v)) (F' (z + t • v)) t) :
    ∫ z, (z ⬝ᵥ v) * F z ∂(gv ι) = ∫ z, F' z ∂(gv ι) := by
  have mshift : ∀ t : ℝ, Measurable fun z : ι → ℝ => z + t • v := fun t => by fun_prop
  have first : HasDerivAt (fun t : ℝ => ∫ z, F (z + t • v) ∂(gv ι)) (∫ z, F' z ∂(gv ι)) 0 := by
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gv ι)
      (F := fun (t : ℝ) z => F (z + t • v)) (F' := fun (t : ℝ) z => F' (z + t • v)) (x₀ := 0)
      (s := Set.univ) (bound := fun _ => B') Filter.univ_mem
      (Filter.Eventually.of_forall fun t => (hF.comp (mshift t)).aestronglyMeasurable)
      (Integrable.of_bound (hF.comp (mshift 0)).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact bF _))
      (hF'.comp (mshift 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z t _ => by rw [Real.norm_eq_abs]; exact bF' _)
      (integrable_const _) (Filter.Eventually.of_forall fun z t _ => d z t)
    exact key.2.congr_deriv (by simp)
  have dot : Measurable fun z : ι → ℝ => z ⬝ᵥ v := by
    unfold dotProduct; fun_prop
  set q := v ⬝ᵥ v with hq
  have q0 : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bF 0)
  have second : HasDerivAt (fun t : ℝ => ∫ z, F (z + t • v) ∂(gv ι))
      (∫ z, (z ⬝ᵥ v) * F z ∂(gv ι)) 0 := by
    let G (t : ℝ) (z : ι → ℝ) := exp (t * (z ⬝ᵥ v) - t ^ 2 * q / 2) * F z
    let G' (t : ℝ) (z : ι → ℝ) := exp (t * (z ⬝ᵥ v) - t ^ 2 * q / 2) * ((z ⬝ᵥ v) - t * q) * F z
    have e : (fun t : ℝ => ∫ z, F (z + t • v) ∂(gv ι)) = fun t => ∫ z, G t z ∂(gv ι) := by
      funext t
      rw [integral_shift hF]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [G, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hq]
      ring_nf
    have mG : ∀ t, Measurable (G t) := fun t => (((dot.const_mul t).sub_const _).exp).mul hF
    have mG' : Measurable (G' 0) :=
      ((((dot.const_mul 0).sub_const _).exp).mul (dot.sub_const _)).mul hF
    have i2 : Integrable (fun z => B * exp q * (exp (z ⬝ᵥ ((2 : ℝ) • v)) + exp (z ⬝ᵥ ((-2 : ℝ) • v))))
        (gv ι) := ((integrable_exp_linear _).add (integrable_exp_linear _)).const_mul _
    have bound : ∀ z, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖G' t z‖ ≤
        B * exp q * (exp (z ⬝ᵥ ((2 : ℝ) • v)) + exp (z ⬝ᵥ ((-2 : ℝ) • v))) := by
      intro z t ht
      have ht1 : |t| ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht; exact ht.le
      set y := z ⬝ᵥ v with hy
      have h1 : exp (t * y - t ^ 2 * q / 2) ≤ exp |y| := by
        refine exp_le_exp.2 ?_
        have h2 : t * y ≤ |y| := (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht1)
        nlinarith [mul_nonneg (sq_nonneg t) q0]
      have h3 : |y - t * q| ≤ exp (|y| + q) := by
        have h4 : |y - t * q| ≤ |y| + q := (abs_sub _ _).trans (add_le_add le_rfl (by
          rw [abs_mul, abs_of_nonneg q0]; exact mul_le_of_le_one_left q0 ht1))
        linarith [add_one_le_exp (|y| + q)]
      have h5 : exp (2 * |y|) ≤ exp (z ⬝ᵥ ((2 : ℝ) • v)) + exp (z ⬝ᵥ ((-2 : ℝ) • v)) := by
        rw [dotProduct_smul, dotProduct_smul, ← hy, smul_eq_mul, smul_eq_mul]
        rcases abs_choice y with h | h <;> rw [h]
        · linarith [exp_pos (-2 * y)]
        · rw [show 2 * -y = -2 * y by ring]; linarith [exp_pos (2 * y)]
      rw [Real.norm_eq_abs]
      simp only [G', abs_mul, abs_exp, ← hy]
      calc _ ≤ exp |y| * exp (|y| + q) * B :=
            mul_le_mul (mul_le_mul h1 h3 (abs_nonneg _) (exp_pos _).le) (bF z) (abs_nonneg _)
              (by positivity)
        _ = B * exp q * exp (2 * |y|) := by rw [exp_add, two_mul, exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (mul_nonneg B0 (exp_pos _).le)
    have der : ∀ z, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun t => G t z) (G' t z) t := by
      intro z t _
      have h1 : HasDerivAt (fun t : ℝ => t * (z ⬝ᵥ v) - t ^ 2 * q / 2) ((z ⬝ᵥ v) - t * q) t := by
        have h2 := ((hasDerivAt_id t).mul_const (z ⬝ᵥ v)).sub
          (((hasDerivAt_pow 2 t).mul_const q).div_const 2)
        exact h2.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]; ring)
      exact h1.exp.mul_const (F z)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gv ι) (F := G) (F' := G')
      (x₀ := 0) (s := Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
      (Filter.Eventually.of_forall fun t => (mG t).aestronglyMeasurable)
      (Integrable.of_bound (mG 0).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun z => by
          simp only [G, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero, exp_zero, one_mul,
            Real.norm_eq_abs]
          exact bF z))
      mG'.aestronglyMeasurable (Filter.Eventually.of_forall fun z t ht => bound z t ht) i2
      (Filter.Eventually.of_forall fun z t ht => der z t ht)
    rw [e]
    refine key.2.congr_deriv (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
    simp [G']
  exact second.unique first

end gauss

end Access.Gibbs
#print axioms Access.Gibbs.rep_coord
#print axioms Access.Gibbs.rep_cons
#print axioms Access.Gibbs.prod_deriv
#print axioms Access.Gibbs.secant
#print axioms Access.Gibbs.stein
