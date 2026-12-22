import Positive
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! **Overlaps are nearly nonnegative.** Averaged over the strengths of a small random tilt, two
states drawn from any weights have an overlap below `-δ` with small probability. The bound does not
depend on the number of states or the length of the feature vectors. -/

open MeasureTheory ProbabilityTheory Real Matrix Access.Exposure
open scoped ENNReal Topology

namespace Access.Gibbs

/-- Independent uniform strengths in `[1, 2]`. -/
noncomputable def flat (K : Type*) [Fintype K] : Measure (K → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (1 : ℝ) 2)

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

instance (K : Type*) [Fintype K] : IsProbabilityMeasure (flat K) := by
  unfold flat; infer_instance

lemma flat_range (K : Type*) [Fintype K] : ∀ᵐ x ∂(flat K), ∀ k, x k ∈ Set.Icc (1 : ℝ) 2 :=
  ae_all_iff.2 fun k => (measurePreserving_eval
    (fun _ : K => volume.restrict (Set.Icc (1 : ℝ) 2)) k).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)

section tilt

variable {S : Type} [Fintype S] [Nonempty S] {w : S → ℝ} {K : Type} [Fintype K] [DecidableEq K]
  {M : K → Type} [∀ k, Fintype (M k)] {Φ : (k : K) → S → M k → ℝ}

variable (w Φ) in
/-- The logarithm of the normalizer. -/
noncomputable def free (s : ℝ) (x : K → ℝ) (g : ((k : K) × M k) → ℝ) : ℝ :=
  log (total w (tilt Φ s x g))

variable (w Φ) in
/-- The average of one field over states. -/
noncomputable def level (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ) : ℝ :=
  ev w (tilt Φ s x g) (lin Φ g k)

variable (w Φ) in
/-- The variance of one field over states. -/
noncomputable def width (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ) : ℝ :=
  ev w (tilt Φ s x g) (fun σ => (lin Φ g k σ - level w Φ s x k g) ^ 2)

omit [Fintype S] [Nonempty S] in
lemma tilt_update (s : ℝ) (x : K → ℝ) (k : K) (y : ℝ) (g : ((k : K) × M k) → ℝ) (σ : S) :
    tilt Φ s (Function.update x k y) g σ = tilt Φ s x g σ + (y - x k) * (s * lin Φ g k σ) := by
  unfold tilt
  have e : ∀ j, Function.update x k y j * lin Φ g j σ =
      x j * lin Φ g j σ + if j = k then (y - x k) * lin Φ g k σ else 0 := fun j => by
    by_cases h : j = k
    · subst h; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

lemma secant_level (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (y z : ℝ)
    (g : ((k : K) × M k) → ℝ) :
    (z - y) * (s * level w Φ s (Function.update x k y) k g) ≤
      free w Φ s (Function.update x k z) g - free w Φ s (Function.update x k y) g := by
  have h := secant (tilt Φ s (Function.update x k y) g) (fun σ => s * lin Φ g k σ) hw (z - y)
  rw [ev_const_mul] at h
  have e : (fun σ => tilt Φ s (Function.update x k y) g σ + (z - y) * (s * lin Φ g k σ)) =
      tilt Φ s (Function.update x k z) g := by
    funext σ
    have h1 := tilt_update (Φ := Φ) s (Function.update x k y) k z g σ
    rw [Function.update_idem, Function.update_self] at h1
    exact h1.symm
  rw [e] at h
  exact h

lemma level_mono (hw : ∀ σ, 0 < w σ) {s : ℝ} (hs : 0 < s) (x : K → ℝ) (k : K)
    (g : ((k : K) × M k) → ℝ) :
    Monotone fun y => level w Φ s (Function.update x k y) k g := by
  intro y z hyz
  rcases hyz.eq_or_lt with h | h
  · subst h; rfl
  have h1 := secant_level (Φ := Φ) hw s x k y z g
  have h2 := secant_level (Φ := Φ) hw s x k z y g
  have h3 : (z - y) * s * level w Φ s (Function.update x k y) k g ≤
      (z - y) * s * level w Φ s (Function.update x k z) k g := by
    nlinarith
  exact le_of_mul_le_mul_left h3 (mul_pos (sub_pos.2 h) hs)

lemma level_deriv (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ)
    (y : ℝ) : HasDerivAt (fun y => level w Φ s (Function.update x k y) k g)
      (s * width w Φ s (Function.update x k y) k g) y := by
  set a : S → ℝ := tilt Φ s (Function.update x k 0) g with ha
  set b : S → ℝ := fun σ => s * lin Φ g k σ with hb
  have e : ∀ y, tilt Φ s (Function.update x k y) g = fun σ => a σ + y * b σ := fun y => by
    funext σ
    have h1 := tilt_update (Φ := Φ) s (Function.update x k 0) k y g σ
    rw [Function.update_idem, Function.update_self, sub_zero] at h1
    exact h1
  unfold width level
  simp only [e]
  have h : HasDerivAt (fun y => ∑ σ, pr w (fun τ => a τ + y * b τ) σ * lin Φ g k σ)
      (∑ σ, pr w (fun τ => a τ + y * b τ) σ * (b σ - ev w (fun τ => a τ + y * b τ) b) *
        lin Φ g k σ) y :=
    HasDerivAt.fun_sum fun σ _ => (pr_deriv a b hw y σ).mul_const _
  refine h.congr_deriv ?_
  set c : S → ℝ := fun τ => a τ + y * b τ with hc
  have eb : ev w c b = s * ev w c (lin Φ g k) := ev_const_mul _ _ _
  have h1 : ∑ σ, pr w c σ * (b σ - ev w c b) * lin Φ g k σ =
      s * ev w c (fun σ => (lin Φ g k σ - ev w c (lin Φ g k)) * lin Φ g k σ) := by
    rw [← ev_const_mul]
    exact Finset.sum_congr rfl fun σ _ => by rw [eb, hb]; ring
  have h2 : ev w c (fun σ => (lin Φ g k σ - ev w c (lin Φ g k)) ^ 2) =
      ev w c (fun σ => (lin Φ g k σ - ev w c (lin Φ g k)) * lin Φ g k σ) := by
    have z : ev w c (fun σ => (lin Φ g k σ - ev w c (lin Φ g k)) * ev w c (lin Φ g k)) = 0 := by
      have e1 : (fun σ => (lin Φ g k σ - ev w c (lin Φ g k)) * ev w c (lin Φ g k)) =
          fun σ => ev w c (lin Φ g k) * (lin Φ g k σ - ev w c (lin Φ g k)) := by
        funext σ; ring
      rw [e1, ev_const_mul, ev_sub, ev_const _ hw, sub_self, mul_zero]
    have e2 : (fun σ => (lin Φ g k σ - ev w c (lin Φ g k)) ^ 2) = fun σ =>
        (lin Φ g k σ - ev w c (lin Φ g k)) * lin Φ g k σ -
          (lin Φ g k σ - ev w c (lin Φ g k)) * ev w c (lin Φ g k) := by
      funext σ; ring
    rw [e2, ev_sub, z, sub_zero]
  rw [h1, h2]

omit [DecidableEq K] in
lemma free_lip (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 0 ≤ s)
    (x : K → ℝ) (g g' : ((k : K) × M k) → ℝ) :
    |free w Φ s x g - free w Φ s x g'| ≤ s * √(∑ k, x k ^ 2) * √(∑ p, (g p - g' p) ^ 2) := by
  set L := s * √(∑ k, x k ^ 2) * √(∑ p, (g p - g' p) ^ 2) with hL
  have bound : ∀ a b : ((k : K) × M k) → ℝ, √(∑ p, (a p - b p) ^ 2) = √(∑ p, (g p - g' p) ^ 2) →
      ∀ σ, tilt Φ s x a σ - tilt Φ s x b σ ≤ L := by
    intro a b hab σ
    set v : ((k : K) × M k) → ℝ := fun p => s * x p.1 * Φ p.1 σ p.2 with hv
    have e : tilt Φ s x a σ - tilt Φ s x b σ = ∑ p, (a p - b p) * v p := by
      unfold tilt lin
      rw [Fintype.sum_sigma, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hv]; ring
    have vv : ∑ p, v p ^ 2 = s ^ 2 * ∑ k, x k ^ 2 := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∀ i, v ⟨k, i⟩ ^ 2 = s ^ 2 * x k ^ 2 * Φ k σ i ^ 2 := fun i => by simp only [hv]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hΦ, mul_one]
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => a p - b p) v
    rw [vv, sqrt_mul (sq_nonneg _), sqrt_sq hs, hab] at cs
    rw [e, hL]
    exact cs.trans_eq (by ring)
  have one : ∀ a b : ((k : K) × M k) → ℝ, (∀ σ, tilt Φ s x a σ - tilt Φ s x b σ ≤ L) →
      free w Φ s x a - free w Φ s x b ≤ L := by
    intro a b h
    have t : total w (tilt Φ s x a) ≤ exp L * total w (tilt Φ s x b) := by
      unfold total
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [h σ])) (hw σ).le
    have := Real.log_le_log (total_pos _ hw) t
    rw [log_mul (exp_pos _).ne' (total_pos _ hw).ne', log_exp] at this
    unfold free
    linarith
  have sym : √(∑ p, (g' p - g p) ^ 2) = √(∑ p, (g p - g' p) ^ 2) := by
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  refine abs_le.2 ⟨?_, one g g' (bound g g' rfl)⟩
  have := one g' g (bound g' g sym)
  linarith

omit [Fintype S] [Nonempty S] [DecidableEq K] in
/-- The square of a field has a finite mean. -/
lemma lin_sq (k : K) (σ : S) :
    Integrable (fun g => lin Φ g k σ ^ 2) (gv ((k : K) × M k)) := by
  classical
  set v : ((k : K) × M k) → ℝ := fun p => if p.1 = k then Φ p.1 σ p.2 else 0 with hv
  have e : ∀ g : ((k : K) × M k) → ℝ, g ⬝ᵥ v = lin Φ g k σ := fun g => by
    unfold dotProduct lin
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp [hv]
    · intro j _ hj; simp [hv, hj]
    · exact fun h => absurd (Finset.mem_univ k) h
  refine (((integrable_exp_linear v).add (integrable_exp_linear (-v))).const_mul 2).mono'
    ((lin_cont k σ).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (lin Φ g k σ))]
  simp only [Pi.add_apply, dotProduct_neg, e]
  set t := lin Φ g k σ
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  have h2 : exp |t| ≤ exp t + exp (-t) := by
    rcases abs_choice t with h | h <;> rw [h]
    · linarith [exp_pos (-t)]
    · linarith [exp_pos t]
  rw [sq_abs] at h1
  linarith [abs_nonneg t]

omit [DecidableEq K] in
lemma level_abs (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ) :
    |level w Φ s x k g| ≤ ∑ σ, |lin Φ g k σ| :=
  abs_ev_le _ hw fun σ => Finset.single_le_sum (f := fun τ => |lin Φ g k τ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

omit [DecidableEq K] in
lemma width_bounds (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ) :
    0 ≤ width w Φ s x k g ∧ width w Φ s x k g ≤ ∑ σ, lin Φ g k σ ^ 2 := by
  refine ⟨ev_nonneg _ hw fun _ => sq_nonneg _, ?_⟩
  set c := tilt Φ s x g
  set m := ev w c (lin Φ g k) with hm
  have e : width w Φ s x k g = ev w c (fun σ => lin Φ g k σ ^ 2) - m ^ 2 := by
    have e1 : (fun σ => (lin Φ g k σ - level w Φ s x k g) ^ 2) =
        fun σ => (lin Φ g k σ ^ 2 - 2 * m * lin Φ g k σ) + m ^ 2 := by
      funext σ
      unfold level
      rw [← show c = tilt Φ s x g from rfl, ← hm]
      ring
    unfold width
    rw [e1, ev_add, ev_sub, ev_const_mul, ev_const _ hw, ← hm]
    ring
  rw [e]
  have h := ev_le_sum c hw fun σ => sq_nonneg (lin Φ g k σ)
  nlinarith [sq_nonneg m]

omit [DecidableEq K] in
lemma level_integrable (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) :
    Integrable (level w Φ s x k) (gv ((k : K) × M k)) := by
  classical
  refine (integrable_finsetSum Finset.univ fun σ _ => (lin_integrable (Φ := Φ) k σ).abs).mono'
    (ev_slice hw s x fun σ => lin_cont k σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  exact level_abs hw s x k g

lemma centre_mono (hw : ∀ σ, 0 < w σ) {s : ℝ} (hs : 0 < s) (x : K → ℝ) (k : K) :
    Monotone fun y => centre w Φ s (Function.update x k y) k := fun y z h =>
  integral_mono (level_integrable (Φ := Φ) hw s (Function.update x k y) k)
    (level_integrable (Φ := Φ) hw s (Function.update x k z) k) fun g => level_mono hw hs x k g h

lemma centre_range (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 0 ≤ s)
    (x : K → ℝ) (k : K) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ centre w Φ s (Function.update x k y) k ∧
      centre w Φ s (Function.update x k y) k ≤ 2 * s * y := by
  have e := centre_eq hw hΦ s (Function.update x k y) k
  have ic : |∫ g, ev w (tilt Φ s (Function.update x k y) g)
      (next w Φ s (Function.update x k y) g k) ∂(gv ((k : K) × M k))| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (Filter.Eventually.of_forall fun g => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact abs_ev_le _ hw fun τ => abs_next hw hΦ _ _ _ _ _
  have h1 := abs_le.1 ic
  rw [e, Function.update_self]
  refine ⟨mul_nonneg (mul_nonneg hs hy) (by linarith [h1.2]), ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) - ∫ g, ev w (tilt Φ s (Function.update x k y) g)
      (next w Φ s (Function.update x k y) g k) ∂(gv ((k : K) × M k)) ≤ 2 by
    linarith [h1.1]) (mul_nonneg hs hy)
  linarith

variable (w Φ) in
/-- The mean variance of one field. -/
noncomputable def girth (s : ℝ) (x : K → ℝ) (k : K) : ℝ :=
  ∫ g, width w Φ s x k g ∂(gv ((k : K) × M k))

lemma width_cont (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) :
    Continuous fun p : ℝ × (((k : K) × M k) → ℝ) =>
      width w Φ s (Function.update x k p.1) k p.2 := by
  have cX : Continuous fun p : ℝ × (((k : K) × M k) → ℝ) => (Function.update x k p.1, p.2) :=
    (((continuous_const (y := x)).update k continuous_fst).prodMk continuous_snd)
  have cl : ∀ σ, Continuous fun p : ℝ × (((k : K) × M k) → ℝ) => lin Φ p.2 k σ := fun σ =>
    (lin_cont k σ).comp continuous_snd
  have cp : ∀ σ, Continuous fun p : ℝ × (((k : K) × M k) → ℝ) =>
      pr w (tilt Φ s (Function.update x k p.1) p.2) σ := fun σ => by
    exact ((pr_cont (Φ := Φ) hw s σ).comp cX :)
  have cm : Continuous fun p : ℝ × (((k : K) × M k) → ℝ) =>
      level w Φ s (Function.update x k p.1) k p.2 :=
    continuous_finsetSum _ fun σ _ => (cp σ).mul (cl σ)
  exact continuous_finsetSum _ fun σ _ => (cp σ).mul (((cl σ).sub cm).pow 2)

omit [DecidableEq K] in
lemma width_norm (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ) :
    ‖width w Φ s x k g‖ ≤ ∑ σ, lin Φ g k σ ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (width_bounds hw s x k g).1]
  exact (width_bounds hw s x k g).2

lemma width_slice (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (g : ((k : K) × M k) → ℝ) :
    Continuous fun y => width w Φ s (Function.update x k y) k g := by
  have h := (width_cont (Φ := Φ) hw s x k).comp (Continuous.prodMk_left g)
  simpa only [Function.comp_def] using h

lemma width_integrable (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) :
    Integrable (width w Φ s x k) (gv ((k : K) × M k)) := by
  have c : Continuous (width w Φ s x k) := by
    have h := (width_cont (Φ := Φ) hw s x k).comp (Continuous.prodMk_right (x k))
    simpa only [Function.comp_def, Function.update_eq_self] using h
  exact (integrable_finsetSum Finset.univ fun σ _ => lin_sq (Φ := Φ) k σ).mono'
    c.aestronglyMeasurable (Filter.Eventually.of_forall (width_norm hw s x k))

lemma girth_cont (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) :
    Continuous fun y => girth w Φ s (Function.update x k y) k :=
  continuous_of_dominated
    (fun y => (width_integrable hw s (Function.update x k y) k).aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall (width_norm hw s (Function.update x k y) k))
    (integrable_finsetSum Finset.univ fun σ _ => lin_sq (Φ := Φ) k σ)
    (Filter.Eventually.of_forall fun g => width_slice hw s x k g)

/-- The variance of a field integrates over its strength to the change in its mean. -/
lemma girth_total (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 0 < s)
    (x : K → ℝ) (k : K) : ∫ y in (1 : ℝ)..2, girth w Φ s (Function.update x k y) k ≤ 4 := by
  have prod : Integrable (Function.uncurry fun (y : ℝ) g =>
      width w Φ s (Function.update x k y) k g)
      ((volume.restrict (Set.uIoc (1 : ℝ) 2)).prod (gv ((k : K) × M k))) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (1 : ℝ) 2)) := by
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      infer_instance
    have sq := integrable_finsetSum Finset.univ fun σ _ => lin_sq (Φ := Φ) k σ
    exact (sq.comp_snd _).mono' (width_cont hw s x k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => width_norm hw s _ k p.2)
  unfold girth
  rw [intervalIntegral_integral_swap prod]
  have inner : ∀ g : ((k : K) × M k) → ℝ,
      ∫ y in (1 : ℝ)..2, width w Φ s (Function.update x k y) k g =
      s⁻¹ * (level w Φ s (Function.update x k 2) k g -
        level w Φ s (Function.update x k 1) k g) := by
    intro g
    have c : Continuous fun y => s * width w Φ s (Function.update x k y) k g :=
      continuous_const.mul (width_slice hw s x k g)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := 2)
      (f := fun y => level w Φ s (Function.update x k y) k g)
      (f' := fun y => s * width w Φ s (Function.update x k y) k g)
      (fun y _ => level_deriv hw s x k g y) (c.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h
    rw [← h, inv_mul_cancel_left₀ hs.ne']
  simp only [inner]
  rw [integral_const_mul, integral_sub (level_integrable (Φ := Φ) hw s (Function.update x k 2) k)
    (level_integrable (Φ := Φ) hw s (Function.update x k 1) k), inv_mul_le_iff₀ hs]
  have h1 := (centre_range hw hΦ hs.le x k (y := 1) (by norm_num)).1
  have h2 := (centre_range hw hΦ hs.le x k (y := 2) (by norm_num)).2
  unfold centre at h1 h2
  unfold level
  linarith

omit [Fintype S] [Nonempty S] in
lemma update_norm {x : K → ℝ} (hx : ∀ j, x j ∈ Set.Icc (1 : ℝ) 2) (k : K) {z : ℝ}
    (hz : z ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    0 < √(∑ j, Function.update x k z j ^ 2) ∧
      √(∑ j, Function.update x k z j ^ 2) ≤ √(Fintype.card K) * (5 / 2) := by
  have sq : ∑ j, Function.update x k z j ^ 2 ≤ (Fintype.card K : ℝ) * (5 / 2) ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ => ((5 : ℝ) / 2) ^ 2) fun j _ => ?_).trans_eq (by simp)
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      exact pow_le_pow_left₀ (by linarith [hz.1]) hz.2 2
    · rw [Function.update_of_ne h]
      exact pow_le_pow_left₀ (by linarith [(hx j).1]) (by linarith [(hx j).2]) 2
  refine ⟨sqrt_pos.2 (lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun j => Function.update x k z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))), ?_⟩
  · rw [Function.update_self]
    exact pow_pos (by linarith [hz.1]) 2
  · refine (Real.sqrt_le_sqrt sq).trans_eq ?_
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]

/-- The normalizer stays close to its mean at strengths near the range used. -/
lemma free_close (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 0 < s)
    {x : K → ℝ} (hx : ∀ j, x j ∈ Set.Icc (1 : ℝ) 2) (k : K) {z : ℝ}
    (hz : z ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    Integrable (free w Φ s (Function.update x k z)) (gv ((k : K) × M k)) ∧
      ∫ g, |free w Φ s (Function.update x k z) g -
          ∫ g', free w Φ s (Function.update x k z) g' ∂(gv ((k : K) × M k))|
        ∂(gv ((k : K) × M k)) ≤ 10 * s * √(Fintype.card K) := by
  obtain ⟨pos, le⟩ := update_norm hx k hz
  have md := mean_deviation (F := free w Φ s (Function.update x k z)) (mul_pos hs pos)
    (free_lip hw hΦ hs.le (Function.update x k z))
  refine ⟨md.1, md.2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left le hs.le
  linarith

/-- The mean distance of a field from its mean, at one strength. -/
lemma scatter_le (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 0 < s)
    {x : K → ℝ} (hx : ∀ j, x j ∈ Set.Icc (1 : ℝ) 2) (k : K) {u y : ℝ} (u0 : 0 < u)
    (u1 : u ≤ 1 / 2) (hy : y ∈ Set.Icc (1 : ℝ) 2) :
    scatter w Φ s (Function.update x k y) k ≤
      girth w Φ s (Function.update x k y) k / 4 + 1 + 30 * √(Fintype.card K) / u +
        (centre w Φ s (Function.update x k (y + u)) k -
          centre w Φ s (Function.update x k (y - u)) k) := by
  set C : ℝ := √(Fintype.card K) with hC
  have r1 : y + u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have r2 : y ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have r3 : y - u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have su : 0 < s * u := mul_pos hs u0
  have il : ∀ z : ℝ, Integrable (level w Φ s (Function.update x k z) k) (gv ((k : K) × M k)) :=
    fun z => level_integrable hw s _ k
  have up : ∀ (z z' : ℝ) g, (z' - z) * (s * level w Φ s (Function.update x k z) k g) ≤
      free w Φ s (Function.update x k z') g - free w Φ s (Function.update x k z) g :=
    fun z z' g => secant_level hw s x k z z' g
  have mono : Monotone fun z => centre w Φ s (Function.update x k z) k := centre_mono hw hs x k
  have close := fun z (hz : z ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) =>
    free_close (Φ := Φ) hw hΦ hs hx k hz
  generalize hF : (fun (z : ℝ) g => free w Φ s (Function.update x k z) g) = F
  have hF' : ∀ z g, free w Φ s (Function.update x k z) g = F z g := fun z g => by rw [← hF]
  have hF'' : ∀ z, free w Φ s (Function.update x k z) = F z := fun z => by rw [← hF]
  simp only [hF', hF''] at up close
  generalize hm : (fun z => ∫ g, F z g ∂(gv ((k : K) × M k))) = m
  have hm' : ∀ z, ∫ g, F z g ∂(gv ((k : K) × M k)) = m z := fun z => by rw [← hm]
  simp only [hm'] at close
  generalize hD : (fun (z : ℝ) g => |F z g - m z|) = D
  have hD' : ∀ z g, |F z g - m z| = D z g := fun z g => by rw [← hD]
  simp only [hD'] at close
  have iF : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (5 / 2), Integrable (F z) (gv ((k : K) × M k)) :=
    fun z hz => (close z hz).1
  have iD : ∀ z ∈ Set.Icc (1 / 2 : ℝ) (5 / 2), Integrable (D z) (gv ((k : K) × M k)) :=
    fun z hz => by
      have h := ((iF z hz).sub (integrable_const (m z))).abs
      refine h.congr (Filter.Eventually.of_forall fun g => ?_)
      simp only [Pi.sub_apply, hD']
  generalize hc : (fun z => centre w Φ s (Function.update x k z) k) = c at mono
  have hc' : ∀ z, centre w Φ s (Function.update x k z) k = c z := fun z => by rw [← hc]
  have cl : ∀ z, ∫ g, level w Φ s (Function.update x k z) k g ∂(gv ((k : K) × M k)) = c z :=
    fun z => hc' z
  simp only [hc']
  have m_up : m (y + u) - m y ≤ u * s * c (y + u) := by
    have h := integral_mono (f := fun g => F (y + u) g - F y g)
      (g := fun g => u * s * level w Φ s (Function.update x k (y + u)) k g)
      ((iF _ r1).sub (iF _ r2)) ((il _).const_mul _) fun g => by
        have := up (y + u) y g
        nlinarith
    rwa [integral_sub (iF _ r1) (iF _ r2), integral_const_mul, hm', hm', cl] at h
  have m_down : u * s * c (y - u) ≤ m y - m (y - u) := by
    have h := integral_mono (f := fun g => u * s * level w Φ s (Function.update x k (y - u)) k g)
      (g := fun g => F y g - F (y - u) g) ((il _).const_mul _)
      ((iF _ r2).sub (iF _ r3)) fun g => by
        have := up (y - u) y g
        nlinarith
    rwa [integral_sub (iF _ r2) (iF _ r3), integral_const_mul, hm', hm', cl] at h
  have near : ∀ g, |level w Φ s (Function.update x k y) k g - c y| ≤
      (D (y + u) g + D y g + D (y - u) g) / (s * u) + (c (y + u) - c (y - u)) := by
    intro g
    have a1 := up y (y + u) g
    have a2 := up y (y - u) g
    have mono1 : c (y - u) ≤ c y := mono (by linarith)
    have mono2 : c y ≤ c (y + u) := mono (by linarith)
    have e : (D (y + u) g + D y g + D (y - u) g) / (s * u) + (c (y + u) - c (y - u)) =
        (D (y + u) g + D y g + D (y - u) g + s * u * (c (y + u) - c (y - u))) / (s * u) := by
      rw [eq_div_iff su.ne', add_mul, div_mul_cancel₀ _ su.ne']
      ring
    rw [e, le_div_iff₀ su]
    conv_lhs => rw [← abs_of_pos su]
    rw [← abs_mul, abs_le]
    have n1 : 0 ≤ D (y + u) g := by rw [← hD']; exact abs_nonneg _
    have n3 : 0 ≤ D (y - u) g := by rw [← hD']; exact abs_nonneg _
    have b1 : F (y + u) g - m (y + u) ≤ D (y + u) g := by rw [← hD']; exact le_abs_self _
    have b2 : -D y g ≤ F y g - m y := by rw [← hD']; exact neg_abs_le _
    have b3 : F y g - m y ≤ D y g := by rw [← hD']; exact le_abs_self _
    have b5 : F (y - u) g - m (y - u) ≤ D (y - u) g := by rw [← hD']; exact le_abs_self _
    have mm1 := mul_le_mul_of_nonneg_left mono1 su.le
    have mm2 := mul_le_mul_of_nonneg_left mono2 su.le
    constructor
    · nlinarith
    · nlinarith
  have pt : ∀ g, ev w (tilt Φ s (Function.update x k y) g) (fun σ => |lin Φ g k σ - c y|) ≤
      width w Φ s (Function.update x k y) k g / 4 + 1 +
        ((D (y + u) g + D y g + D (y - u) g) / (s * u) + (c (y + u) - c (y - u))) := by
    intro g
    have h2 : ev w (tilt Φ s (Function.update x k y) g) (fun σ => |lin Φ g k σ - c y|) ≤
        ev w (tilt Φ s (Function.update x k y) g) (fun σ =>
          (1 / 4) * (lin Φ g k σ - level w Φ s (Function.update x k y) k g) ^ 2 +
            (1 + |level w Φ s (Function.update x k y) k g - c y|)) := by
      refine ev_mono _ hw fun σ => ?_
      have t := abs_sub_le (lin Φ g k σ) (level w Φ s (Function.update x k y) k g) (c y)
      have q : |lin Φ g k σ - level w Φ s (Function.update x k y) k g| ≤
          (1 / 4) * (lin Φ g k σ - level w Φ s (Function.update x k y) k g) ^ 2 + 1 := by
        nlinarith [sq_nonneg (|lin Φ g k σ - level w Φ s (Function.update x k y) k g| - 2),
          sq_abs (lin Φ g k σ - level w Φ s (Function.update x k y) k g)]
      linarith
    rw [ev_add, ev_const_mul, ev_const _ hw] at h2
    have e : ev w (tilt Φ s (Function.update x k y) g)
        (fun σ => (lin Φ g k σ - level w Φ s (Function.update x k y) k g) ^ 2) =
        width w Φ s (Function.update x k y) k g := rfl
    rw [e] at h2
    have := near g
    linarith
  have iw := width_integrable (Φ := Φ) hw s (Function.update x k y) k
  have i1 : Integrable (fun g => width w Φ s (Function.update x k y) k g / 4 + 1)
      (gv ((k : K) × M k)) := (iw.div_const 4).add (integrable_const 1)
  have i2 : Integrable (fun g => D (y + u) g + D y g + D (y - u) g) (gv ((k : K) × M k)) :=
    ((iD _ r1).add (iD _ r2)).add (iD _ r3)
  have i3 : Integrable (fun g => (D (y + u) g + D y g + D (y - u) g) / (s * u) +
      (c (y + u) - c (y - u))) (gv ((k : K) × M k)) := (i2.div_const _).add (integrable_const _)
  have il' : Integrable (fun g => ev w (tilt Φ s (Function.update x k y) g)
      (fun σ => |lin Φ g k σ - c y|)) (gv ((k : K) × M k)) := by
    refine (i1.add i3).mono' (ev_slice hw s _ fun σ =>
      ((lin_cont k σ).sub continuous_const).abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ev_nonneg _ hw fun _ => abs_nonneg _)]
    exact pt g
  have h := integral_mono (g := fun g => (width w Φ s (Function.update x k y) k g / 4 + 1) +
    ((D (y + u) g + D y g + D (y - u) g) / (s * u) + (c (y + u) - c (y - u)))) il' (i1.add i3) pt
  rw [integral_add i1 i3, integral_add (iw.div_const 4) (integrable_const 1),
    integral_add (i2.div_const _) (integrable_const _), integral_div, integral_div,
    integral_const, integral_const, probReal_univ, one_smul, one_smul] at h
  have h3 : ∫ g, (D (y + u) g + D y g + D (y - u) g) ∂(gv ((k : K) × M k)) ≤ 30 * s * C := by
    have e1 := (close _ r1).2
    have e2 := (close _ r2).2
    have e3 := (close _ r3).2
    rw [integral_add (f := fun g => D (y + u) g + D y g) ((iD _ r1).add (iD _ r2)) (iD _ r3),
      integral_add (iD _ r1) (iD _ r2)]
    linarith
  have h4 : (∫ g, (D (y + u) g + D y g + D (y - u) g) ∂(gv ((k : K) × M k))) / (s * u) ≤
      30 * C / u := by
    rw [div_le_iff₀ su]
    refine h3.trans_eq ?_
    rw [div_mul_eq_mul_div, eq_div_iff u0.ne']
    ring
  have e : scatter w Φ s (Function.update x k y) k =
      ∫ g, ev w (tilt Φ s (Function.update x k y) g) (fun σ => |lin Φ g k σ - c y|)
        ∂(gv ((k : K) × M k)) := by
    unfold scatter
    rw [hc']
  have e2 : ∫ g, width w Φ s (Function.update x k y) k g ∂(gv ((k : K) × M k)) =
      girth w Φ s (Function.update x k y) k := rfl
  rw [e]
  rw [e2] at h
  linarith

/-- The averaging over one strength, as a statement about real functions. -/
lemma average_strength {s C : ℝ} (hs : 4 ≤ s) {c V G : ℝ → ℝ} (c_mono : Monotone c)
    (c_range : ∀ y, 0 ≤ y → 0 ≤ c y ∧ c y ≤ 2 * s * y) (cV : Continuous V)
    (V_total : ∫ y in (1 : ℝ)..2, V y ≤ 4) (cG : Continuous G)
    (at_point : ∀ y ∈ Set.Icc (1 : ℝ) 2,
      |G y| ≤ (V y / 4 + 1 + 30 * C / (√s)⁻¹ + (c (y + (√s)⁻¹) - c (y - (√s)⁻¹))) / s) :
    ∫ y in (1 : ℝ)..2, |G y| ≤ (30 * C + 12) / √s := by
  have s0 : 0 < s := by linarith
  have rs : 0 < √s := sqrt_pos.2 s0
  have rs2 : 2 ≤ √s := by
    have := Real.sqrt_le_sqrt hs
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
  have ss : √s * √s = s := mul_self_sqrt s0.le
  have hsu : s * (√s)⁻¹ = √s := by rw [← div_eq_mul_inv, div_sqrt]
  generalize hu : (√s)⁻¹ = u at at_point hsu
  have u0 : 0 < u := hu ▸ inv_pos.2 rs
  have u1 : u ≤ 1 / 2 := by
    rw [← hu, inv_le_comm₀ rs (by norm_num)]
    norm_num
    exact rs2
  have e1 : 30 * C / u = 30 * C * √s := by rw [← hu, div_inv_eq_mul]
  have c_int : ∀ d : ℝ, IntervalIntegrable (fun y => c (y + d)) volume 1 2 := fun d =>
    Monotone.intervalIntegrable fun y z h => c_mono (by linarith)
  have i2 : IntervalIntegrable (fun y => c (y - u)) volume 1 2 := by
    simpa only [sub_eq_add_neg] using c_int (-u)
  have shift : ∫ y in (1 : ℝ)..2, (c (y + u) - c (y - u)) ≤ 10 * √s := by
    have e1 : ∫ y in (1 : ℝ)..2, c (y + u) = ∫ y in (1 + u)..(2 + u), c y :=
      intervalIntegral.integral_comp_add_right c u
    have e2 : ∫ y in (1 : ℝ)..2, c (y - u) = ∫ y in (1 - u)..(2 - u), c y :=
      intervalIntegral.integral_comp_sub_right c u
    have ci : ∀ p q : ℝ, IntervalIntegrable c volume p q := fun p q => c_mono.intervalIntegrable
    rw [intervalIntegral.integral_sub (c_int u) i2, e1, e2,
      intervalIntegral.integral_interval_sub_interval_comm (ci _ _) (ci _ _) (ci _ _)]
    have h1 : ∫ y in (2 - u)..(2 + u), c y ≤ 10 * √s := by
      have h := intervalIntegral.integral_mono_on (a := 2 - u) (b := 2 + u) (f := c)
        (g := fun _ => 5 * s) (by linarith) (ci _ _) intervalIntegrable_const fun y hy => by
          have h := (c_range y (by linarith [hy.1])).2
          have := mul_le_mul_of_nonneg_left (show y ≤ 5 / 2 by linarith [hy.2])
            (show 0 ≤ 2 * s by linarith)
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      have e : (2 + u - (2 - u)) * (5 * s) = 10 * (s * u) := by ring
      rwa [e, hsu] at h
    have h2 : 0 ≤ ∫ y in (1 - u)..(1 + u), c y :=
      intervalIntegral.integral_nonneg (by linarith) fun y hy =>
        (c_range y (by linarith [hy.1])).1
    have e3 : (∫ y in (1 + u)..(1 - u), c y) = -∫ y in (1 - u)..(1 + u), c y :=
      intervalIntegral.integral_symm _ _
    have e4 : (∫ y in (2 + u)..(2 - u), c y) = -∫ y in (2 - u)..(2 + u), c y :=
      intervalIntegral.integral_symm _ _
    linarith
  have i1 : IntervalIntegrable (fun y => V y / 4 + 1 + 30 * C / u) volume 1 2 :=
    (((cV.div_const 4).add continuous_const).add continuous_const).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun y => c (y + u) - c (y - u)) volume 1 2 := (c_int u).sub i2
  have total : ∫ y in (1 : ℝ)..2, |G y| ≤
      ∫ y in (1 : ℝ)..2, (V y / 4 + 1 + 30 * C / u + (c (y + u) - c (y - u))) / s :=
    intervalIntegral.integral_mono_on (by norm_num) (cG.abs.intervalIntegrable _ _)
      ((i1.add i3).div_const _) at_point
  refine total.trans ?_
  have iv : IntervalIntegrable V volume 1 2 := cV.intervalIntegrable _ _
  have split : ∫ y in (1 : ℝ)..2, (V y / 4 + 1 + 30 * C / u) =
      (∫ y in (1 : ℝ)..2, V y) / 4 + 1 + 30 * C * √s := by
    rw [intervalIntegral.integral_add (f := fun y => V y / 4 + 1)
        (((cV.div_const 4).add continuous_const).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_add (iv.div_const 4) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const,
      intervalIntegral.integral_const, e1]
    norm_num
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i1 i3, split,
    div_le_div_iff₀ s0 rs]
  have key : (∫ y in (1 : ℝ)..2, V y) / 4 + 1 + 30 * C * √s +
      (∫ y in (1 : ℝ)..2, (c (y + u) - c (y - u))) ≤ 2 + (30 * C + 10) * √s := by
    linarith
  refine (mul_le_mul_of_nonneg_right key rs.le).trans ?_
  have e3 : (2 + (30 * C + 10) * √s) * √s = 2 * √s + (30 * C + 10) * s := by
    rw [add_mul, mul_assoc, ss]
  have h2 : √s ≤ s := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ √s by linarith) rs.le
    rwa [one_mul, ss] at this
  rw [e3]
  linarith

/-- **The strength of one field, averaged, controls the error in the identity.** -/
lemma gap_average (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 4 ≤ s)
    {x : K → ℝ} (hx : ∀ j, x j ∈ Set.Icc (1 : ℝ) 2) (k : K) {n : ℕ} (a : Fin n)
    {f : (Fin n → S) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (cg : Continuous fun y : ℝ => gap w Φ s (Function.update x k y) k a f) :
    ∫ y in (1 : ℝ)..2, |gap w Φ s (Function.update x k y) k a f| ≤
      (30 * √(Fintype.card K) + 12) / √s := by
  have s0 : 0 < s := by linarith
  have rs : 0 < √s := sqrt_pos.2 s0
  have u0 : 0 < (√s)⁻¹ := inv_pos.2 rs
  have u1 : (√s)⁻¹ ≤ 1 / 2 := by
    have rs2 : 2 ≤ √s := by
      have := Real.sqrt_le_sqrt hs
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
    rw [inv_le_comm₀ rs (by norm_num)]
    norm_num
    exact rs2
  refine average_strength (c := fun y => centre w Φ s (Function.update x k y) k)
    (V := fun y => girth w Φ s (Function.update x k y) k)
    (G := fun y => gap w Φ s (Function.update x k y) k a f) hs
    (centre_mono hw s0 x k) (fun y hy => centre_range hw hΦ s0.le x k hy)
    (girth_cont hw s x k) (girth_total hw hΦ s0 x k) cg fun y hy => ?_
  have h1 := gap_le hw hΦ s (Function.update x k y) k a hf
    (by rw [Function.update_self]; exact mul_nonneg s0.le (by linarith [hy.1]))
  rw [Function.update_self] at h1
  have h2 := scatter_le hw hΦ s0 hx k u0 u1 hy
  rw [le_div_iff₀ s0]
  have h3 : s * |gap w Φ s (Function.update x k y) k a f| ≤
      s * y * |gap w Φ s (Function.update x k y) k a f| :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right s0.le hy.1) (abs_nonneg _)
  linarith

omit [DecidableEq K] in
lemma gap_cont (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (s : ℝ) (k : K) {n : ℕ}
    (a : Fin n) {f : (Fin n → S) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    Continuous fun x => gap w Φ s x k a f := by
  have c1 : Continuous fun x => ∫ g, rep w (tilt Φ s x g)
      (fun σ => f σ * next w Φ s x g k (σ a)) ∂(gv ((k : K) × M k)) :=
    field_cont (rep_cont hw s fun σ => continuous_const.mul (next_cont hw s k (σ a))) (B := 1)
      fun x g => abs_rep_le _ hw fun σ => by
        rw [abs_mul]
        exact mul_le_one₀ (hf σ) (abs_nonneg _) (abs_next hw hΦ _ _ _ _ _)
  have c2 : Continuous fun x => avg w Φ s x f :=
    field_cont (rep_cont hw s fun _ => continuous_const) (B := 1) fun x g => abs_rep_le _ hw hf
  have c3 : Continuous fun x => ∫ g, ev w (tilt Φ s x g) (next w Φ s x g k)
      ∂(gv ((k : K) × M k)) :=
    field_cont (ev_cont hw s fun σ => next_cont hw s k σ) (B := 1)
      fun x g => abs_ev_le _ hw fun σ => abs_next hw hΦ _ _ _ _ _
  have c4 : ∀ l : Fin n, Continuous fun x => avg w Φ s x (fun σ => f σ * ovl Φ k (σ a) (σ l)) :=
    fun l => field_cont (rep_cont hw s fun _ => continuous_const) (B := 1)
      fun x g => abs_rep_le _ hw fun σ => by
        rw [abs_mul]
        exact mul_le_one₀ (hf σ) (abs_nonneg _) (abs_ovl hΦ _ _ _)
  unfold gap
  exact ((continuous_const.mul c1).sub (c2.mul c3)).sub (continuous_finsetSum _ fun l _ => c4 l)

omit [DecidableEq K] in
lemma gap_bound (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (s : ℝ) (x : K → ℝ)
    (k : K) {n : ℕ} (a : Fin n) {f : (Fin n → S) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    |gap w Φ s x k a f| ≤ n + 1 + n := by
  have one : ∀ {F : (((k : K) × M k) → ℝ) → ℝ}, (∀ g, |F g| ≤ 1) →
      |∫ g, F g ∂(gv ((k : K) × M k))| ≤ 1 := fun {F} h => by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]; exact h g)).trans (by simp)
  have b1 : |∫ g, rep w (tilt Φ s x g) (fun σ => f σ * next w Φ s x g k (σ a))
      ∂(gv ((k : K) × M k))| ≤ 1 := one fun g => abs_rep_le _ hw fun σ => by
    rw [abs_mul]
    exact mul_le_one₀ (hf σ) (abs_nonneg _) (abs_next hw hΦ _ _ _ _ _)
  have b2 : |avg w Φ s x f| ≤ 1 := one fun g => abs_rep_le _ hw hf
  have b3 : |∫ g, ev w (tilt Φ s x g) (next w Φ s x g k) ∂(gv ((k : K) × M k))| ≤ 1 :=
    one fun g => abs_ev_le _ hw fun σ => abs_next hw hΦ _ _ _ _ _
  have b4 : ∀ l : Fin n, |avg w Φ s x (fun σ => f σ * ovl Φ k (σ a) (σ l))| ≤ 1 := fun l =>
    one fun g => abs_rep_le _ hw fun σ => by
      rw [abs_mul]
      exact mul_le_one₀ (hf σ) (abs_nonneg _) (abs_ovl hΦ _ _ _)
  unfold gap
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) b1
  · rw [abs_mul]
    exact mul_le_one₀ b2 (abs_nonneg _) b3
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => b4 l).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- **The identity, averaged over all strengths.** -/
lemma gap_mean (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {s : ℝ} (hs : 4 ≤ s)
    (k : K) {n : ℕ} (a : Fin n) {f : (Fin n → S) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    ∫ x, |gap w Φ s x k a f| ∂(flat K) ≤ (30 * √(Fintype.card K) + 12) / √s := by
  set G : (K → ℝ) → ℝ := fun x => |gap w Φ s x k a f| with hG
  have cG : Continuous G := (gap_cont hw hΦ s k a hf).abs
  set μ : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2) with hμ
  have up := update_pi μ k
  have mu : Measurable fun p : (K → ℝ) × ℝ => Function.update p.1 k p.2 :=
    (continuous_fst.update k continuous_snd).measurable
  have iG : Integrable (fun p : (K → ℝ) × ℝ => G (Function.update p.1 k p.2))
      ((flat K).prod μ) :=
    Integrable.of_bound (cG.comp (continuous_fst.update k continuous_snd)).aestronglyMeasurable
      (n + 1 + n) (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        simp only [hG, abs_abs]
        exact gap_bound hw hΦ s _ k a hf)
  have e : ∫ x, G x ∂(flat K) = ∫ x, ∫ y, G (Function.update x k y) ∂μ ∂(flat K) := by
    conv_lhs => rw [flat, ← up]
    rw [integral_map mu.aemeasurable cG.aestronglyMeasurable]
    exact integral_prod _ iG
  rw [e]
  refine (integral_mono_ae iG.integral_prod_left (integrable_const
    ((30 * √(Fintype.card K) + 12) / √s)) ?_).trans_eq (by simp)
  filter_upwards [flat_range K] with x hx
  have h := gap_average hw hΦ hs hx k a hf
    ((gap_cont hw hΦ s k a hf).comp (continuous_const.update k continuous_id))
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
    at h
  exact h

end tilt

end Access.Gibbs
#print axioms Access.Gibbs.secant_level
#print axioms Access.Gibbs.level_deriv
#print axioms Access.Gibbs.free_lip
#print axioms Access.Gibbs.girth_total
#print axioms Access.Gibbs.scatter_le
#print axioms Access.Gibbs.gap_average
#print axioms Access.Gibbs.gap_mean
