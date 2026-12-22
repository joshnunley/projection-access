import Branching
import Influence
import Micro

/-! Lemma 5 for a noise stable frame rule. A rule maps a matrix to a frame. Writing the matrix as
the normalized sum of `m` independent Gaussian blocks, a rule which is stable under small
perturbations is close to its average over fresh noise, and that average changes little when one
block is redrawn. The branching lemma then gives one overlap path and one record cell shared by
all leaves of a tree, with probability bounded below independently of the dimensions. -/

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal

namespace Access.Grove

open Exposure

variable {n d r m : ℕ}

/-- A matrix from the list of its entries. -/
def mat (x : Fin n × Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j => x (i, j)

@[fun_prop] lemma measurable_mat : Measurable (mat : (Fin n × Fin d → ℝ) → _) :=
  measurable_matrix fun i j => by
    simp only [mat, Matrix.of_apply]
    exact measurable_pi_apply (i, j)

/-- The normalized sum of the blocks of a path. -/
noncomputable def blend (g : Fin m → Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  (√(m : ℝ))⁻¹ • ∑ l, g l

@[fun_prop] lemma measurable_blend :
    Measurable (blend : (Fin m → Fin n × Fin d → ℝ) → _) := by
  refine measurable_pi_iff.2 fun p => ?_
  simp only [blend, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact (Finset.measurable_sum _ fun l _ =>
    (measurable_pi_apply p).comp (measurable_pi_apply l)).const_mul _

lemma sum_mat (z : Fin n × Fin d → ℝ) (a : Fin n → Fin d → ℝ) :
    ∑ i, mat z i ⬝ᵥ a i = z ⬝ᵥ fun p => a p.1 p.2 := by
  simp only [dotProduct, mat, Matrix.of_apply, Fintype.sum_prod_type]

lemma len_flat (a : Fin n → Fin d → ℝ) :
    (fun p : Fin n × Fin d => a p.1 p.2) ⬝ᵥ (fun p => a p.1 p.2) = ∑ i, a i ⬝ᵥ a i := by
  simp only [dotProduct, Fintype.sum_prod_type]

lemma mat_law : (gv (Fin n × Fin d)).map mat = gmat (Fin n) (Fin d) := by
  have e : (gv (Fin n × Fin d)).map (fun z (i : Fin n) (j : Fin d) => z (i, j)) =
      gm (Fin n) (Fin d) := by
    have m1 : Measurable fun (z : Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) => z (i, j) := by
      fun_prop
    have : IsProbabilityMeasure
        ((gv (Fin n × Fin d)).map fun z (i : Fin n) (j : Fin d) => z (i, j)) :=
      Measure.isProbabilityMeasure_map m1.aemeasurable
    refine ext_char fun a => ?_
    rw [integral_map m1.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
    have h := char_gv (ι := Fin n × Fin d) fun p => a p.1 p.2
    rw [len_flat] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
      have h2 := sum_mat z a
      simp only [mat] at h2
      exact congrArg (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) h2)
  exact e

/-- The normalized sum of independent Gaussian blocks is a Gaussian matrix. -/
lemma blend_law (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => gv (Fin n × Fin d)).map (fun g => mat (blend g)) =
      gmat (Fin n) (Fin d) := by
  have e : (Measure.pi fun _ : Fin m => gv (Fin n × Fin d)).map
      (fun g (i : Fin n) (j : Fin d) => blend g (i, j)) = gm (Fin n) (Fin d) := by
    have mb : Measurable fun (g : Fin m → Fin n × Fin d → ℝ) (i : Fin n) (j : Fin d) =>
        blend g (i, j) := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      (measurable_pi_apply (i, j)).comp measurable_blend
    have : IsProbabilityMeasure ((Measure.pi fun _ : Fin m => gv (Fin n × Fin d)).map
        fun g (i : Fin n) (j : Fin d) => blend g (i, j)) :=
      Measure.isProbabilityMeasure_map mb.aemeasurable
    refine ext_char fun a => ?_
    rw [integral_map mb.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
    set a' : Fin n × Fin d → ℝ := (√(m : ℝ))⁻¹ • fun p => a p.1 p.2 with ha'
    have h1 : ∀ g : Fin m → Fin n × Fin d → ℝ,
        Complex.exp ((∑ i, (fun j : Fin d => blend g (i, j)) ⬝ᵥ a i : ℝ) * Complex.I) =
          ∏ l, Complex.exp ((g l ⬝ᵥ a' : ℝ) * Complex.I) := fun g => by
      have h2 : ∑ i, (fun j : Fin d => blend g (i, j)) ⬝ᵥ a i = ∑ l, g l ⬝ᵥ a' := by
        change ∑ i, mat (blend g) i ⬝ᵥ a i = _
        rw [sum_mat, blend, smul_dotProduct, sum_dotProduct, Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [ha', dotProduct_smul]
      rw [h2, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
    simp_rw [h1]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (f := fun _ (y : Fin n × Fin d → ℝ) => Complex.exp ((y ⬝ᵥ a' : ℝ) * Complex.I))]
    simp_rw [char_gv]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1
    have h3 : a' ⬝ᵥ a' = (m : ℝ)⁻¹ * ∑ i, a i ⬝ᵥ a i := by
      rw [ha', smul_dotProduct, dotProduct_smul, len_flat, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, mul_self_sqrt (Nat.cast_nonneg m)]
    have h4 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [h3]
    push_cast
    field_simp
  exact e

/-! ### The rule and its average over fresh noise -/

section rule
variable (Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ)

/-- The average of the rule over fresh noise of correlation `ρ`. -/
noncomputable def smooth (ρ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (x : Fin d) (k : Fin r) : ℝ :=
  ∫ Y, Q (ρ • X + √(1 - ρ ^ 2) • Y) x k ∂(gmat (Fin n) (Fin d))

/-- The mean square change of the rule under a perturbation of correlation `ρ`. -/
noncomputable def defect (ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (∑ x, ∑ k, (Q X x k - Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) ^ 2)
    ∂(gmat (Fin n) (Fin d)) ∂(gmat (Fin n) (Fin d))

variable {Q}

lemma column_one (hO : ∀ X, (Q X)ᵀ * Q X = 1) (X : Matrix (Fin n) (Fin d) ℝ) (k l : Fin r) :
    ∑ x, Q X x k * Q X x l = if k = l then 1 else 0 := by
  have h := congrFun (congrFun (hO X) k) l
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

lemma total_sq (hO : ∀ X, (Q X)ᵀ * Q X = 1) (X : Matrix (Fin n) (Fin d) ℝ) :
    ∑ x, ∑ k, Q X x k ^ 2 = r := by
  rw [Finset.sum_comm]
  have h : ∀ k, ∑ x, Q X x k ^ 2 = 1 := fun k => by
    have h1 := column_one hO X k k
    rw [if_pos rfl] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun x _ => sq _
  simp_rw [h]
  simp

lemma entry_bound (hO : ∀ X, (Q X)ᵀ * Q X = 1) (X : Matrix (Fin n) (Fin d) ℝ) (x : Fin d)
    (k : Fin r) : |Q X x k| ≤ 1 := by
  have h := column_one hO X k k
  rw [if_pos rfl] at h
  have h1 : Q X x k * Q X x k ≤ ∑ y, Q X y k * Q X y k :=
    Finset.single_le_sum (f := fun y => Q X y k * Q X y k) (fun y _ => mul_self_nonneg _)
      (Finset.mem_univ x)
  rw [h] at h1
  exact abs_le_one_iff_mul_self_le_one.2 h1

lemma measurable_rule (hQ : Measurable Q) (x : Fin d) (k : Fin r) {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin n) (Fin d) ℝ} (hf : Measurable f) : Measurable fun a => Q (f a) x k :=
  measurable_entry (hQ.comp hf) x k

lemma measurable_noisy (ρ : ℝ) {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin n) (Fin d) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => ρ • f a + √(1 - ρ ^ 2) • g a := by
  refine measurable_matrix fun i j => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((measurable_entry hf i j).const_mul ρ).add ((measurable_entry hg i j).const_mul _)

lemma measurable_smooth (hQ : Measurable Q) (ρ : ℝ) (x : Fin d) (k : Fin r) :
    Measurable fun X => smooth Q ρ X x k := by
  have h : Measurable fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ =>
      Q (ρ • p.1 + √(1 - ρ ^ 2) • p.2) x k :=
    measurable_rule hQ x k (measurable_noisy ρ measurable_fst measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gmat (Fin n) (Fin d))).measurable

lemma noisy_memLp (hQ : Measurable Q) (hO : ∀ X, (Q X)ᵀ * Q X = 1) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (x : Fin d) (k : Fin r) :
    MemLp (fun Y => Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) 2 (gmat (Fin n) (Fin d)) :=
  MemLp.of_bound (measurable_rule hQ x k
    (measurable_noisy ρ measurable_const measurable_id)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => entry_bound hO _ x k)

/-- The average has total square at most the rank. -/
lemma smooth_total (hQ : Measurable Q) (hO : ∀ X, (Q X)ᵀ * Q X = 1) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) : ∑ x, ∑ k, smooth Q ρ X x k ^ 2 ≤ r := by
  have h1 : ∀ x k, smooth Q ρ X x k ^ 2 ≤
      ∫ Y, Q (ρ • X + √(1 - ρ ^ 2) • Y) x k ^ 2 ∂(gmat (Fin n) (Fin d)) := fun x k =>
    sq_integral_le (noisy_memLp hQ hO ρ X x k)
  have i1 : ∀ x k, Integrable (fun Y => Q (ρ • X + √(1 - ρ ^ 2) • Y) x k ^ 2)
      (gmat (Fin n) (Fin d)) := fun x k => (noisy_memLp hQ hO ρ X x k).integrable_sq
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => h1 x k).trans (le_of_eq ?_)
  simp_rw [← integral_finsetSum _ fun k _ => i1 _ k]
  rw [← integral_finsetSum _ fun x _ => integrable_finsetSum _ fun k _ => i1 x k]
  simp_rw [total_sq hO]
  simp

/-- The rule is close to its average, on the whole, when it is stable. -/
lemma smooth_far (hQ : Measurable Q) (hO : ∀ X, (Q X)ᵀ * Q X = 1) (ρ : ℝ) :
    ∫⁻ X, ENNReal.ofReal (∑ x, ∑ k, (Q X x k - smooth Q ρ X x k) ^ 2)
      ∂(gmat (Fin n) (Fin d)) ≤ defect Q ρ := by
  refine lintegral_mono fun X => ?_
  have m1 : ∀ x k, MemLp (fun Y => Q X x k - Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) 2
      (gmat (Fin n) (Fin d)) := fun x k =>
    (memLp_const _).sub (noisy_memLp hQ hO ρ X x k)
  have h1 : ∀ x k, (Q X x k - smooth Q ρ X x k) ^ 2 ≤
      ∫ Y, (Q X x k - Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) ^ 2 ∂(gmat (Fin n) (Fin d)) := by
    intro x k
    have h2 : Q X x k - smooth Q ρ X x k =
        ∫ Y, (Q X x k - Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) ∂(gmat (Fin n) (Fin d)) := by
      rw [integral_sub (integrable_const _) ((noisy_memLp hQ hO ρ X x k).integrable one_le_two),
        integral_const, probReal_univ, one_smul]
      rfl
    rw [h2]
    exact sq_integral_le (m1 x k)
  have i1 : ∀ x k, Integrable (fun Y => (Q X x k - Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) ^ 2)
      (gmat (Fin n) (Fin d)) := fun x k => (m1 x k).integrable_sq
  have i2 : Integrable (fun Y => ∑ x, ∑ k, (Q X x k - Q (ρ • X + √(1 - ρ ^ 2) • Y) x k) ^ 2)
      (gmat (Fin n) (Fin d)) :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun k _ => i1 x k
  rw [← ofReal_integral_eq_lintegral_ofReal i2 (Filter.Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun k _ => i1 x k]
  simp_rw [integral_finsetSum _ fun k _ => i1 _ k]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => h1 x k

end rule

/-! ### Redrawing one block -/

section blocks
variable (Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ)

/-- The frame of a path. -/
noncomputable def fit (g : Fin m → Fin n × Fin d → ℝ) (x : Fin d) (k : Fin r) : ℝ :=
  Q (mat (blend g)) x k

/-- The averaged frame of a path. -/
noncomputable def soft (ρ : ℝ) (g : Fin m → Fin n × Fin d → ℝ) (x : Fin d) (k : Fin r) : ℝ :=
  smooth Q ρ (mat (blend g)) x k

variable {Q}

lemma measurable_fit (hQ : Measurable Q) :
    Measurable (fit Q : (Fin m → Fin n × Fin d → ℝ) → _) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k =>
    measurable_rule hQ x k (measurable_mat.comp measurable_blend)

lemma measurable_soft (hQ : Measurable Q) (ρ : ℝ) :
    Measurable (soft Q ρ : (Fin m → Fin n × Fin d → ℝ) → _) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun k =>
    (measurable_smooth hQ ρ x k).comp (measurable_mat.comp measurable_blend)

lemma soft_entry (hO : ∀ X, (Q X)ᵀ * Q X = 1) (ρ : ℝ)
    (g : Fin m → Fin n × Fin d → ℝ) (x : Fin d) (k : Fin r) : |soft Q ρ g x k| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := gmat (Fin n) (Fin d)) (C := 1)
    (f := fun Y => Q (ρ • mat (blend g) + √(1 - ρ ^ 2) • Y) x k)
    (Filter.Eventually.of_forall fun Y => entry_bound hO _ x k)
  simpa [soft, smooth] using h

/-- The constant of the influence bound. -/
noncomputable def bound (ρ : ℝ) (r : ℕ) : ℝ :=
  (π / 2) ^ 4 * ((ρ / √(1 - ρ ^ 2)) ^ 4 * (80 * (r : ℝ) ^ 2))

/-- Redrawing one of the `m` blocks changes the averaged frame by an amount whose fourth moment
is of order `1 / m ^ 2`. -/
lemma redraw (hQ : Measurable Q) (hO : ∀ X, (Q X)ᵀ * Q X = 1) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (i : Fin m) (g : Fin m → Fin n × Fin d → ℝ) :
    ∫⁻ q, ENNReal.ofReal ((∑ x, ∑ k, (soft Q ρ (Function.update g i q.1) x k -
        soft Q ρ (Function.update g i q.2) x k) ^ 2) ^ 2)
      ∂((gv (Fin n × Fin d)).prod (gv (Fin n × Fin d))) ≤
        ENNReal.ofReal (bound ρ r / (m : ℝ) ^ 2) := by
  have hm : (0 : ℝ) < m := by
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
    exact_mod_cast this
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set σ := √(1 - ρ ^ 2) with hσd
  set c : ℝ := ρ / σ * (√(m : ℝ))⁻¹ with hc
  set s : Fin n × Fin d → ℝ := c • ∑ l ∈ Finset.univ.erase i, g l with hs
  let F : (Fin n × Fin d → ℝ) → Fin d × Fin r → ℝ := fun y p => Q (σ • mat (y + s)) p.1 p.2
  have hF : Measurable F := measurable_pi_iff.2 fun p => by
    refine measurable_rule hQ p.1 p.2 (measurable_matrix fun a b => ?_)
    simp only [Matrix.smul_apply, mat, Matrix.of_apply, smul_eq_mul, Pi.add_apply]
    exact ((measurable_pi_apply (a, b)).add_const _).const_mul _
  have hB : ∀ y, ∑ p, F y p ^ 2 ≤ (r : ℝ) := fun y => by
    rw [Fintype.sum_prod_type]
    exact (total_sq hO _).le
  have key : ∀ (t : Fin n × Fin d → ℝ) (x : Fin d) (k : Fin r),
      soft Q ρ (Function.update g i t) x k = smear F (c • t) (x, k) := by
    intro t x k
    have e1 : blend (Function.update g i t) =
        (√(m : ℝ))⁻¹ • (t + ∑ l ∈ Finset.univ.erase i, g l) := by
      rw [blend, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 2
      exact Finset.sum_congr rfl fun l hl =>
        Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
    simp only [soft, smooth, smear, F]
    rw [← mat_law]
    refine (integral_map measurable_mat.aemeasurable (measurable_rule hQ x k
      (measurable_noisy ρ measurable_const measurable_id)).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    refine congrArg (fun X => Q X x k) ?_
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, mat, Matrix.of_apply, smul_eq_mul, e1, hs,
      Pi.add_apply, Pi.smul_apply, hc, ← hσd, id_eq]
    simp only [Finset.sum_apply]
    field_simp
    ring
  have h := influence (ι := Fin n × Fin d) (J := Fin d × Fin r) hF hB c
  have hc4 : (π / 2) ^ 4 * (c ^ 4 * (80 * (r : ℝ) ^ 2)) = bound ρ r / (m : ℝ) ^ 2 := by
    have h4 : (√(m : ℝ)) ^ 4 = (m : ℝ) ^ 2 := by
      rw [show (√(m : ℝ)) ^ 4 = ((√(m : ℝ)) ^ 2) ^ 2 by ring, sq_sqrt hm.le]
    rw [bound, ← hσd, hc, mul_pow, inv_pow, h4]
    ring
  rw [hc4] at h
  refine le_of_eq_of_le (lintegral_congr fun q => ?_) h
  congr 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  rw [key, key]
  ring

/-- The same against the average over the redrawn block. -/
lemma influence_block (hQ : Measurable Q) (hO : ∀ X, (Q X)ᵀ * Q X = 1) {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ < 1) (i : Fin m) :
    ∫⁻ g, ENNReal.ofReal ((∑ x, ∑ k, (soft Q ρ g x k -
        without (gv (Fin n × Fin d)) (soft Q ρ) i g x k) ^ 2) ^ 2)
      ∂(Measure.pi fun _ : Fin m => gv (Fin n × Fin d)) ≤
        ENNReal.ofReal (bound ρ r / (m : ℝ) ^ 2) := by
  set ν := gv (Fin n × Fin d) with hν
  set φ : (Fin m → Fin n × Fin d → ℝ) → (Fin n × Fin d → ℝ) → ℝ := fun g t =>
    ∑ x, ∑ k, (soft Q ρ g x k - soft Q ρ (Function.update g i t) x k) ^ 2 with hφ
  have ms : ∀ x k, Measurable fun g : Fin m → Fin n × Fin d → ℝ => soft Q ρ g x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp (measurable_soft hQ ρ))
  have mφ : Measurable (Function.uncurry φ) := by
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun k _ => ?_
    exact (((ms x k).comp measurable_fst).sub ((ms x k).comp (measurable_replace i))).pow_const 2
  have φ0 : ∀ g t, 0 ≤ φ g t := fun g t =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have φb : ∀ g t, φ g t ≤ ∑ _x : Fin d, ∑ _k : Fin r, (4 : ℝ) := fun g t => by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => ?_
    have a1 := abs_le.1 (soft_entry hO ρ g x k)
    have a2 := abs_le.1 (soft_entry hO ρ (Function.update g i t) x k)
    nlinarith [a1.1, a1.2, a2.1, a2.2]
  have mφg : ∀ g, MemLp (φ g) 2 ν := fun g =>
    MemLp.of_bound (mφ.comp measurable_prodMk_left).aestronglyMeasurable
      (∑ _x : Fin d, ∑ _k : Fin r, (4 : ℝ)) (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (φ0 g t)]; exact φb g t)
  have pt : ∀ g, ENNReal.ofReal ((∑ x, ∑ k, (soft Q ρ g x k -
      without ν (soft Q ρ) i g x k) ^ 2) ^ 2) ≤ ∫⁻ t, ENNReal.ofReal (φ g t ^ 2) ∂ν := by
    intro g
    have m2 : ∀ x k, MemLp (fun t => soft Q ρ g x k - soft Q ρ (Function.update g i t) x k) 2 ν :=
      fun x k => (memLp_const _).sub (MemLp.of_bound
        ((ms x k).comp ((measurable_replace i).comp measurable_prodMk_left)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => soft_entry hO ρ _ x k))
    have a1 : ∀ x k, (soft Q ρ g x k - without ν (soft Q ρ) i g x k) ^ 2 ≤
        ∫ t, (soft Q ρ g x k - soft Q ρ (Function.update g i t) x k) ^ 2 ∂ν := by
      intro x k
      have e : soft Q ρ g x k - without ν (soft Q ρ) i g x k =
          ∫ t, (soft Q ρ g x k - soft Q ρ (Function.update g i t) x k) ∂ν := by
        have i1 : Integrable (fun t => soft Q ρ (Function.update g i t) x k) ν :=
          (MemLp.of_bound ((ms x k).comp ((measurable_replace i).comp
            measurable_prodMk_left)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun t => soft_entry hO ρ _ x k)).integrable
              (le_refl (1 : ℝ≥0∞))
        rw [integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul]
        rfl
      rw [e]
      exact sq_integral_le (m2 x k)
    have i2 : ∀ x k, Integrable (fun t =>
        (soft Q ρ g x k - soft Q ρ (Function.update g i t) x k) ^ 2) ν := fun x k =>
      (m2 x k).integrable_sq
    have a2 : ∑ x, ∑ k, (soft Q ρ g x k - without ν (soft Q ρ) i g x k) ^ 2 ≤ ∫ t, φ g t ∂ν := by
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => a1 x k).trans (le_of_eq ?_)
      simp only [hφ]
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun k _ => i2 x k]
      exact Finset.sum_congr rfl fun x _ => (integral_finsetSum _ fun k _ => i2 x k).symm
    have a3 := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) a2 2
    rw [← ofReal_integral_eq_lintegral_ofReal (mφg g).integrable_sq
      (Filter.Eventually.of_forall fun t => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (a3.trans (sq_integral_le (mφg g)))
  refine (lintegral_mono pt).trans ?_
  have mH : Measurable fun g => ∫⁻ t, ENNReal.ofReal (φ g t ^ 2) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun p => ENNReal.ofReal (φ p.1 p.2 ^ 2))
      (mφ.pow_const 2).ennreal_ofReal
  have mu : Measurable fun p : (Fin m → Fin n × Fin d → ℝ) × (Fin n × Fin d → ℝ) =>
      Function.update p.1 i p.2 := measurable_replace i
  conv_lhs => rw [← update_law ν i, lintegral_map mH mu]
  refine le_of_eq_of_le (lintegral_prod _ (mH.comp mu).aemeasurable) ?_
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (bound ρ r / (m : ℝ) ^ 2))
    fun g => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have e : ∀ s t, φ (Function.update g i s) t =
      ∑ x, ∑ k, (soft Q ρ (Function.update g i s) x k -
        soft Q ρ (Function.update g i t) x k) ^ 2 := fun s t => by
    simp only [hφ, Function.update_idem]
  have mr : Measurable fun q : (Fin n × Fin d → ℝ) × (Fin n × Fin d → ℝ) =>
      ENNReal.ofReal (φ (Function.update g i q.1) q.2 ^ 2) :=
    ((mφ.comp ((mu.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)).pow_const 2).ennreal_ofReal
  rw [← lintegral_prod _ mr.aemeasurable]
  simp_rw [e]
  exact redraw hQ hO h0 h1 i g

end blocks

/-! ### The tree -/

/-- **Lemma 5 for a stable rule.** For blocks, branching number, tolerances and record cells
fixed, there is a positive constant, independent of the dimensions, with the following property.
Suppose the rule changes little under a perturbation of correlation `ρ`, the number of blocks is
large enough, and a set of matrices has probability at least `δ`. Then one record cell and one
overlap path are shared by all leaves with probability at least that constant, every leaf matrix
lying in the set. -/
theorem stable_tree (m r b : ℕ) (hm : 0 < m) {κ θ δ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hδ : 0 < δ)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ c : ℝ, 0 < c ∧ ∀ (n d : ℕ) (Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ),
      Measurable Q → (∀ X, (Q X)ᵀ * Q X = 1) → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      defect Q ρ ≤ ENNReal.ofReal (δ * κ ^ 2 / 4) → bound ρ r / (m * κ ^ 4) ≤ δ / 4 →
      ∀ V : Set (Matrix (Fin n) (Fin d) ℝ), MeasurableSet V →
      ENNReal.ofReal δ ≤ gmat (Fin n) (Fin d) V →
      ∀ cell : Matrix (Fin n) (Fin d) ℝ → C, (∀ v, MeasurableSet (cell ⁻¹' {v})) →
      ∃ v R, Track m r κ θ R ∧ c ≤ (Measure.pi fun _ : Site m b => gv (Fin n × Fin d)).real
        {ω | (∀ α : Leaf m b, mat (blend (path ω α)) ∈ V ∧ cell (mat (blend (path ω α))) = v) ∧
          ∀ j (α γ : Leaf m b), Splits α γ j → ∀ k l,
            |((Q (mat (blend (path ω α))))ᵀ * Q (mat (blend (path ω γ)))) k l - R j k l| ≤ θ} := by
  obtain ⟨c, hc, h⟩ := branching.{0} m r b hκ hθ (half_pos hδ) C
  refine ⟨c, hc, fun n d Q hQ hO ρ h0 h1 hdef hinf V hV hVδ cell hcell => ?_⟩
  set ν := gv (Fin n × Fin d) with hν
  set P := (Measure.pi fun _ : Fin m => ν) with hP
  have mX : Measurable fun g : Fin m → Fin n × Fin d → ℝ => mat (blend g) :=
    measurable_mat.comp measurable_blend
  have mq := measurable_fit (m := m) hQ
  have ma := measurable_soft (m := m) hQ ρ
  set A : Set (Fin m → Fin n × Fin d → ℝ) := (fun g => mat (blend g)) ⁻¹' V with hA
  set B : Set (Fin m → Fin n × Fin d → ℝ) :=
    {g | ∑ x, ∑ k, (fit Q g x k - soft Q ρ g x k) ^ 2 ≤ κ ^ 2} with hB
  set D : Fin m → Set (Fin m → Fin n × Fin d → ℝ) := fun i =>
    {g | ∑ x, ∑ k, (soft Q ρ g x k - without ν (soft Q ρ) i g x k) ^ 2 ≤ κ ^ 2} with hD
  have mB0 : Measurable fun g : Fin m → Fin n × Fin d → ℝ =>
      ∑ x, ∑ k, (fit Q g x k - soft Q ρ g x k) ^ 2 :=
    Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun k _ =>
      (((measurable_pi_apply k).comp ((measurable_pi_apply x).comp mq)).sub
        ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp ma))).pow_const 2
  have mD0 : ∀ i, Measurable fun g : Fin m → Fin n × Fin d → ℝ =>
      ∑ x, ∑ k, (soft Q ρ g x k - without ν (soft Q ρ) i g x k) ^ 2 := fun i =>
    Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun k _ =>
      (((measurable_pi_apply k).comp ((measurable_pi_apply x).comp ma)).sub
        ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp
          (measurable_without ma i)))).pow_const 2
  have mA : MeasurableSet A := mX hV
  have mB : MeasurableSet B := measurableSet_le mB0 measurable_const
  have mD : ∀ i, MeasurableSet (D i) := fun i => measurableSet_le (mD0 i) measurable_const
  set S := A ∩ B ∩ ⋂ i, D i with hS
  have mS : MeasurableSet S := (mA.inter mB).inter (MeasurableSet.iInter mD)
  -- probability of the good set
  have pA : δ ≤ P.real A := by
    have e : P A = gmat (Fin n) (Fin d) V := by
      rw [← blend_law (n := n) (d := d) hm, Measure.map_apply mX hV]
    rw [Measure.real, e]
    have := ENNReal.toReal_mono (measure_ne_top _ _) hVδ
    rwa [ENNReal.toReal_ofReal hδ.le] at this
  have pB : P.real Bᶜ ≤ δ / 4 := by
    have h2 : ∫⁻ g, ENNReal.ofReal (∑ x, ∑ k, (fit Q g x k - soft Q ρ g x k) ^ 2) ∂P ≤
        ENNReal.ofReal (δ * κ ^ 2 / 4) := by
      have mf : Measurable fun X : Matrix (Fin n) (Fin d) ℝ =>
          ENNReal.ofReal (∑ x, ∑ k, (Q X x k - smooth Q ρ X x k) ^ 2) :=
        (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun k _ =>
          ((measurable_rule hQ x k measurable_id).sub
            (measurable_smooth hQ ρ x k)).pow_const 2).ennreal_ofReal
      refine le_trans (le_of_eq ?_) ((smooth_far hQ hO ρ).trans hdef)
      rw [← blend_law (n := n) (d := d) hm, lintegral_map mf mX]
      rfl
    have h3 := markov P mB0 (A := δ * κ ^ 2 / 4) (t := κ ^ 2) (by positivity) (by positivity) h2
    have e : Bᶜ = {g | κ ^ 2 < ∑ x, ∑ k, (fit Q g x k - soft Q ρ g x k) ^ 2} := by
      ext g; simp [hB]
    rw [e]
    exact h3.trans (le_of_eq (by field_simp))
  have pD : ∀ i, P.real (D i)ᶜ ≤ bound ρ r / (m : ℝ) ^ 2 / κ ^ 4 := fun i => by
    have h3 : 0 ≤ bound ρ r := by unfold bound; positivity
    have h4 := markov P ((mD0 i).pow_const 2) (A := bound ρ r / (m : ℝ) ^ 2) (t := κ ^ 4)
      (by positivity) (by positivity) (influence_block hQ hO h0 h1 i)
    have e : (D i)ᶜ = {g | κ ^ 4 < (∑ x, ∑ k,
        (soft Q ρ g x k - without ν (soft Q ρ) i g x k) ^ 2) ^ 2} := by
      ext g
      have h6 : 0 ≤ ∑ x, ∑ k, (soft Q ρ g x k - without ν (soft Q ρ) i g x k) ^ 2 :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ => sq_nonneg _
      have h5 : κ ^ 4 = (κ ^ 2) ^ 2 := by ring
      simp only [hD, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, h5]
      exact (pow_lt_pow_iff_left₀ (by positivity) h6 two_ne_zero).symm
    rw [e]
    exact h4
  have pS : δ / 2 ≤ P.real S := by
    have h1 : P.real Sᶜ ≤ P.real Aᶜ + P.real Bᶜ + ∑ i, P.real (D i)ᶜ := by
      have e : Sᶜ = Aᶜ ∪ Bᶜ ∪ ⋃ i, (D i)ᶜ := by
        rw [hS, Set.compl_inter, Set.compl_inter, Set.compl_iInter]
      rw [e]
      refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) ?_)
      exact measureReal_iUnion_fintype_le _
    have h2 : ∑ i, P.real (D i)ᶜ ≤ δ / 4 := by
      refine (Finset.sum_le_sum fun i _ => pD i).trans (le_trans (le_of_eq ?_) hinf)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    have h3 := probReal_compl_eq_one_sub (μ := P) mS
    have h4 := probReal_compl_eq_one_sub (μ := P) mA
    linarith
  -- the branching lemma
  have hq1 : ∀ (g : Fin m → Fin n × Fin d → ℝ) k l,
      col (fit Q g) k ⬝ᵥ col (fit Q g) l = if k = l then 1 else 0 := fun g k l =>
    column_one hO _ k l
  obtain ⟨v, R, hR, hp⟩ := h ν (q := fit Q) (a := soft Q ρ) mq ma hq1
    (fun g => smooth_total hQ hO ρ _) mS pS (fun g hg => hg.1.2)
    (fun g hg i => Set.mem_iInter.1 hg.2 i) (cell := fun g => cell (mat (blend g)))
    (fun v => mX (hcell v))
  refine ⟨v, R, hR, hp.trans (measureReal_mono fun ω hω => ?_)⟩
  refine ⟨fun α => ⟨(hω.1 α).1.1.1, (hω.1 α).2⟩, fun j α γ hs k l => ?_⟩
  have h5 := hω.2 j α γ hs k l
  rwa [Matrix.mul_apply]

end Access.Grove

#print axioms Access.Grove.blend_law
#print axioms Access.Grove.stable_tree
