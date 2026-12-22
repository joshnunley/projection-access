import Shadow
import Mathlib.Probability.Moments.Variance

/-! Conditional tails between neighbouring nodes of a path, and between two leaves. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Grove

variable {E : Type*} [MeasurableSpace E] {m d r : ℕ}

/-- Coordinates of a vector. -/
def turned (O : Fin d → Fin d → ℝ) (v : Fin d → ℝ) : Fin d → ℝ := (Matrix.of O)ᵀ *ᵥ v

/-- Remove the first `M` coordinates. -/
def cut (M : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun i => if i.1 < M then 0 else x i

/-- The part of a vector outside the first `M` directions. -/
def outer (O : Fin d → Fin d → ℝ) (M : ℕ) (v : Fin d → ℝ) : Fin d → ℝ :=
  Matrix.of O *ᵥ cut M (turned O v)

/-- A direction of the basis. -/
def axis (O : Fin d → Fin d → ℝ) (i : Fin d) : Fin d → ℝ := fun x => O x i

lemma dot_turned (O : Fin d → Fin d → ℝ) (x v : Fin d → ℝ) :
    (Matrix.of O *ᵥ x) ⬝ᵥ v = x ⬝ᵥ turned O v := by
  rw [turned, dotProduct_mulVec, vecMul_transpose]

lemma turned_len {O : Fin d → Fin d → ℝ} (h : Matrix.of O * (Matrix.of O)ᵀ = 1)
    (v : Fin d → ℝ) : turned O v ⬝ᵥ turned O v = v ⬝ᵥ v := by
  rw [← dot_turned, turned, mulVec_mulVec, h, one_mulVec]

lemma cut_len (M : ℕ) (x : Fin d → ℝ) : cut M x ⬝ᵥ cut M x ≤ x ⬝ᵥ x := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold cut
  split_ifs
  · simpa using mul_self_nonneg (x i)
  · exact le_rfl

lemma cut_zero (M : ℕ) (x : Fin d → ℝ) (i : Fin d) (h : i.1 < M) : cut M x i = 0 := if_pos h

lemma axis_len {O : Fin d → Fin d → ℝ} (h : (Matrix.of O)ᵀ * Matrix.of O = 1) (i : Fin d) :
    axis O i ⬝ᵥ axis O i = 1 := by
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.one_apply_eq] at h1
  rw [← h1]
  rfl

section laws
variable (ν : Measure E) [IsProbabilityMeasure ν]

lemma update_law (i : Fin m) :
    ((Measure.pi fun _ : Fin m => ν).prod ν).map (fun p => Function.update p.1 i p.2) =
      Measure.pi fun _ : Fin m => ν := by
  let f : Fin m → Option (Fin m) := fun k => if k = i then none else some k
  have hf : Function.Injective f := fun k k' h => by
    simp only [f] at h
    split_ifs at h with h1 h2
    · rw [h1, h2]
    · exact Option.some_injective _ h
  have mu : Measurable fun p : (Fin m → E) × E => Function.update p.1 i p.2 := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hk]; fun_prop
  rw [← Measure.prod_swap, ← option_law, Measure.map_map mu measurable_swap,
    Measure.map_map (mu.comp measurable_swap) (by fun_prop), ← pi_comp ν hf]
  congr 1
  funext z k
  simp only [Function.comp_apply, Prod.swap, f]
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

/-- An average over the inputs can be taken by first drawing the past. -/
lemma lintegral_mix (j : ℕ) {f : (Fin m → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂(Measure.pi fun _ : Fin m => ν) =
      ∫⁻ g, ∫⁻ s, f (mix j g s) ∂(Measure.pi fun _ : Fin m => ν)
        ∂(Measure.pi fun _ : Fin m => ν) := by
  conv_lhs => rw [← mix_law ν j]
  rw [lintegral_map hf (measurable_mix j)]
  exact lintegral_prod _ (hf.comp (measurable_mix j)).aemeasurable

end laws

lemma sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h1 := variance_nonneg f μ
  rw [variance_eq_sub hf] at h1
  simp only [Pi.pow_apply] at h1
  linarith

lemma frames_past {ν : Measure E} {q a : (Fin m → E) → Fin d → Fin r → ℝ} {τ : ℕ → ℝ}
    {O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ} (F : Frames ν q a τ O) {i j : ℕ} (hij : i ≤ j)
    (g s : Fin m → E) : O i (mix j g s) = O i g := by
  have h1 : mix i (mix j g s) g = mix i g g := by
    funext k
    simp only [mix]
    split_ifs with h2 h3 <;> first | rfl | omega
  rw [← F.past i (mix j g s) g, h1, F.past]

section tails
variable {ν : Measure E} [IsProbabilityMeasure ν] {q a : (Fin m → E) → Fin d → Fin r → ℝ}
  {τ : ℕ → ℝ} {O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ}

omit [IsProbabilityMeasure ν] in
/-- The part of a unit vector outside the first directions has a small mean square overlap. -/
lemma outer_fst (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (j M : ℕ) (g : Fin m → E)
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    ∫⁻ s, ENNReal.ofReal (∑ k, (outer (O j g) M v ⬝ᵥ col (q (mix j g s)) k) ^ 2)
      ∂(Measure.pi fun _ : Fin m => ν) ≤ ENNReal.ofReal (τ M) := by
  refine (F.tail_fst j g M _ (cut_zero M _)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_of_le_one_right (hτ M) ((cut_len M _).trans ?_)
  rwa [turned_len (F.right j g)]

omit [IsProbabilityMeasure ν] in
lemma outer_snd (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (j M : ℕ) (g : Fin m → E)
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    ∫⁻ s, ENNReal.ofReal (∑ k, (outer (O j g) M v ⬝ᵥ col (a (mix j g s)) k) ^ 2)
      ∂(Measure.pi fun _ : Fin m => ν) ≤ ENNReal.ofReal (τ M) := by
  refine (F.tail_snd j g M _ (cut_zero M _)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_of_le_one_right (hτ M) ((cut_len M _).trans ?_)
  rwa [turned_len (F.right j g)]

lemma measurable_col {p : (Fin m → E) → Fin d → Fin r → ℝ} (hp : Measurable p) (k : Fin r) :
    Measurable fun g => col (p g) k :=
  measurable_pi_iff.2 fun x => (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hp)

omit [IsProbabilityMeasure ν] in
lemma measurable_outer (F : Frames ν q a τ O) (j M : ℕ) {v : (Fin m → E) → Fin d → ℝ}
    (hv : Measurable v) : Measurable fun g => outer (O j g) M (v g) := by
  have h0 : ∀ x y, Measurable fun g => O j g x y := fun x y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (F.meas j))
  have h1 : ∀ i, Measurable fun g => cut M (turned (O j g) (v g)) i := fun i => by
    unfold cut
    split_ifs
    · exact measurable_const
    · have h2 : Measurable fun g => ∑ x, O j g x i * v g x := Finset.measurable_sum _ fun x _ =>
        (h0 x i).mul ((measurable_pi_apply x).comp hv)
      exact h2
  refine measurable_pi_iff.2 fun x => ?_
  have h3 : Measurable fun g => ∑ i, O j g x i * cut M (turned (O j g) (v g)) i :=
    Finset.measurable_sum _ fun i _ => (h0 x i).mul (h1 i)
  exact h3

omit [IsProbabilityMeasure ν] in
lemma measurable_axis (F : Frames ν q a τ O) (j : ℕ) (i : Fin d) :
    Measurable fun g => axis (O j g) i :=
  measurable_pi_iff.2 fun x =>
    (measurable_pi_apply i).comp ((measurable_pi_apply x).comp (F.meas j))

/-- Overlap of the directions at one node with the part of `p` outside the directions at another. -/
def leak (O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ) (i j L M : ℕ)
    (p : (Fin m → E) → Fin d → Fin r → ℝ) (g : Fin m → E) : ℝ :=
  ∑ x with x.1 < L, ∑ k, (outer (O j g) M (axis (O i g) x) ⬝ᵥ col (p g) k) ^ 2

omit [MeasurableSpace E] in
lemma leak_nonneg (i j L M : ℕ) (p : (Fin m → E) → Fin d → Fin r → ℝ) (g : Fin m → E) :
    0 ≤ leak O i j L M p g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [IsProbabilityMeasure ν] in
lemma measurable_leak (F : Frames ν q a τ O) (i j L M : ℕ) {p : (Fin m → E) → Fin d → Fin r → ℝ}
    (hp : Measurable p) : Measurable (leak O i j L M p) :=
  Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp
      (measurable_outer F j M (measurable_axis F i x))).mul
        ((measurable_pi_apply y).comp (measurable_col hp k))).pow_const 2

lemma few (L : ℕ) {c : ℝ≥0∞} {f : Fin d → ℝ≥0∞} (hf : ∀ x, f x ≤ c) :
    ∑ x with x.1 < L, f x ≤ L * c := by
  refine (Finset.sum_le_card_nsmul _ _ c fun x _ => hf x).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_left ?_ c
  have h1 : (Finset.univ.filter fun x : Fin d => x.1 < L).card ≤ L := by
    have h2 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun x : Fin d => x.1 < L)
      (t := Finset.range L) (fun x => x.1) (fun x hx => by simpa using hx)
      fun x _ y _ h => Fin.ext h
    simpa using h2
  exact_mod_cast h1

/-- Directions of an earlier node lose little when the function is seen from a later node. -/
theorem leak_past (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (hq : Measurable q) {i j : ℕ}
    (hij : i ≤ j) (L M : ℕ) :
    ∫⁻ g, ENNReal.ofReal (leak O i j L M q g) ∂(Measure.pi fun _ : Fin m => ν) ≤
      L * ENNReal.ofReal (τ M) := by
  rw [lintegral_mix ν j (measurable_leak F i j L M hq).ennreal_ofReal]
  refine (lintegral_mono fun g => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  unfold leak
  simp only [F.past j g, frames_past F hij g]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun x (_ : x ∈ Finset.univ.filter fun x : Fin d => x.1 < L)
    => Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ : Finset (Fin r))) => sq_nonneg _]
  rw [lintegral_finsetSum]
  · exact few L fun x => outer_fst F hτ j M g (axis_len (F.left i g) x).le
  · exact fun x _ => (Finset.measurable_sum _ fun k _ => ((Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((measurable_col hq k).comp (measurable_rest j g))).const_mul
        _).pow_const 2)).ennreal_ofReal

/-- Average over one input. -/
noncomputable def without (ν : Measure E) (a : (Fin m → E) → Fin d → Fin r → ℝ) (i : Fin m)
    (g : Fin m → E) (x : Fin d) (k : Fin r) : ℝ := ∫ t, a (Function.update g i t) x k ∂ν

lemma measurable_replace (i : Fin m) :
    Measurable fun p : (Fin m → E) × E => Function.update p.1 i p.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hk : k = i
  · subst hk; simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne hk]; fun_prop

lemma measurable_without (ha : Measurable a) (i : Fin m) : Measurable (without ν a i) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k => ?_
  have h1 : Measurable fun p : (Fin m → E) × E => a (Function.update p.1 i p.2) x k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp (ha.comp (measurable_replace i)))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

lemma without_sq (ha : Measurable a) {B : ℝ} (hB : ∀ g x k, |a g x k| ≤ B) (i : Fin m)
    (g : Fin m → E) (w : Fin d → ℝ) :
    ENNReal.ofReal (∑ k, (w ⬝ᵥ col (without ν a i g) k) ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (∑ k, (w ⬝ᵥ col (a (Function.update g i t)) k) ^ 2) ∂ν := by
  have m1 : ∀ x k, Measurable fun t => a (Function.update g i t) x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp
      (ha.comp ((measurable_replace i).comp measurable_prodMk_left)))
  have i1 : ∀ x k, Integrable (fun t => a (Function.update g i t) x k) ν := fun x k =>
    Integrable.of_bound (m1 x k).aestronglyMeasurable B (Filter.Eventually.of_forall fun t => hB _ x k)
  have m2 : ∀ k, Measurable fun t => w ⬝ᵥ col (a (Function.update g i t)) k := fun k =>
    Finset.measurable_sum _ fun x _ => (m1 x k).const_mul (w x)
  have b2 : ∀ k t, |w ⬝ᵥ col (a (Function.update g i t)) k| ≤ ∑ x, |w x| * B := fun k t => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ x k) (abs_nonneg _)
  have L2 : ∀ k, MemLp (fun t => w ⬝ᵥ col (a (Function.update g i t)) k) 2 ν := fun k =>
    MemLp.of_bound (m2 k).aestronglyMeasurable _ (Filter.Eventually.of_forall (b2 k))
  have e1 : ∀ k, w ⬝ᵥ col (without ν a i g) k =
      ∫ t, w ⬝ᵥ col (a (Function.update g i t)) k ∂ν := fun k => by
    have e2 : ∫ t, w ⬝ᵥ col (a (Function.update g i t)) k ∂ν =
        ∑ x, ∫ t, w x * a (Function.update g i t) x k ∂ν :=
      integral_finsetSum _ fun x _ => (i1 x k).const_mul _
    rw [e2]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul]
    rfl
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun k _ => (L2 k).integrable_sq)
    (Filter.Eventually.of_forall fun t => Finset.sum_nonneg fun k _ => sq_nonneg _),
    integral_finsetSum _ fun k _ => (L2 k).integrable_sq]
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => ?_)
  rw [e1]
  exact sq_integral_le (L2 k)

/-- Directions of a node lose little when the function ignores the input at that node and is seen
from the previous node. -/
theorem leak_next (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (ha : Measurable a) {B : ℝ}
    (hB : ∀ g x k, |a g x k| ≤ B) (i : Fin m) (L M : ℕ) :
    ∫⁻ g, ENNReal.ofReal (leak O (i.1 + 1) i.1 L M (without ν a i) g)
      ∂(Measure.pi fun _ : Fin m => ν) ≤ L * ENNReal.ofReal (τ M) := by
  have mw := measurable_without (ν := ν) ha i
  rw [lintegral_mix ν (i.1 + 1) (measurable_leak F _ _ L M mw).ennreal_ofReal]
  refine (lintegral_mono fun g => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  unfold leak
  simp only [F.past (i.1 + 1) g, frames_past F (Nat.le_succ i.1) g]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun x (_ : x ∈ Finset.univ.filter fun x : Fin d => x.1 < L)
    => Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ : Finset (Fin r))) => sq_nonneg _]
  rw [lintegral_finsetSum]
  · refine few L fun x => ?_
    set w := outer (O i.1 g) M (axis (O (i.1 + 1) g) x) with hw
    have m3 : Measurable fun s : Fin m → E =>
        ENNReal.ofReal (∑ k, (w ⬝ᵥ col (a (mix i.1 g s)) k) ^ 2) :=
      (Finset.measurable_sum _ fun k _ => ((Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp ((measurable_col ha k).comp
          (measurable_rest i.1 g))).const_mul _).pow_const 2)).ennreal_ofReal
    have e1 : ∀ s t, Function.update (mix (i.1 + 1) g s) i t =
        mix i.1 g (Function.update s i t) := fun s t => by
      funext k
      by_cases hk : k = i
      · subst hk; simp [mix]
      · have h1 : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
        simp only [mix, Function.update_of_ne hk]
        split_ifs <;> first | rfl | omega
    refine (lintegral_mono fun s => without_sq ha hB i (mix (i.1 + 1) g s) w).trans ?_
    simp_rw [e1]
    rw [← lintegral_prod (fun p : (Fin m → E) × E => ENNReal.ofReal
      (∑ k, (w ⬝ᵥ col (a (mix i.1 g (Function.update p.1 i p.2))) k) ^ 2))
      (m3.comp (measurable_replace i)).aemeasurable,
      ← lintegral_map m3 (measurable_replace i), update_law]
    exact outer_snd F hτ i.1 M g (axis_len (F.left _ g) x).le
  · exact fun x _ => (Finset.measurable_sum _ fun k _ => ((Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((measurable_col mw k).comp
        (measurable_rest _ g))).const_mul _).pow_const 2)).ennreal_ofReal

omit [IsProbabilityMeasure ν] in
/-- Overlap of two leaves outside the first directions at their last common node. -/
theorem leak_pair (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (hq : Measurable q)
    (h1 : ∀ g k, col (q g) k ⬝ᵥ col (q g) k ≤ 1) (j M : ℕ) (g : Fin m → E) :
    ∫⁻ s, ENNReal.ofReal (∑ k, ∑ l, (outer (O j g) M (col (q g) k) ⬝ᵥ
      col (q (mix j g s)) l) ^ 2) ∂(Measure.pi fun _ : Fin m => ν) ≤
      r * ENNReal.ofReal (τ M) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun k (_ : k ∈ (Finset.univ : Finset (Fin r))) =>
    Finset.sum_nonneg fun l (_ : l ∈ (Finset.univ : Finset (Fin r))) => sq_nonneg _]
  rw [lintegral_finsetSum]
  · refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => outer_fst F hτ j M g (h1 g k)).trans ?_
    simp
  · exact fun x _ => (Finset.measurable_sum _ fun k _ => ((Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((measurable_col hq k).comp (measurable_rest j g))).const_mul
        _).pow_const 2)).ennreal_ofReal

end tails

end Access.Grove

#print axioms Access.Grove.leak_past
#print axioms Access.Grove.leak_next
#print axioms Access.Grove.leak_pair
