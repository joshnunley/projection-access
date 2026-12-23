import Slack
import Decompose
import Limit
import Gauge

-- Copied from the empty-bands companion, commit 454d7fe, lean/CoarseView.lean.
-- It imports Slack in place of NextStep, and `pi_update` is from lean/NextStep.lean.

/-! A delayed displacement on a fine grid, seen at few coarse times. The coarse times are chosen by
the trace of the schedule. Between the first fine step after a coarse time and the next coarse time
the trace grows by at most `e`, so the residual bounds hold on the coarse grid up to `e`, and the
number of coarse times depends only on `r` and `e`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed Rows probe outputs outputLaw)

variable {r J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}

/-! ### Independent blocks of increments -/

/-- The mean of a cosine shifted by a Gaussian vector. -/
lemma cos_shift {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (y : ℝ) (v : Fin r → ℝ) :
    ∫ x, Real.cos (y + x ⬝ᵥ v) ∂(Access.gauss A) =
      Real.exp (-(v ⬝ᵥ A *ᵥ v) / 2) * Real.cos y := by
  let F : (Fin r → ℝ) → ℂ := fun x =>
    Complex.exp (y * Complex.I) * Complex.exp ((x ⬝ᵥ v : ℝ) * Complex.I)
  have h1 : ∀ x : Fin r → ℝ, Real.cos (y + x ⬝ᵥ v) = Complex.reCLM (F x) := fun x => by
    change _ = (F x).re
    rw [← Complex.exp_ofReal_mul_I_re]
    simp only [F]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have hF : Continuous F := by unfold F dotProduct; fun_prop
  have hi : Integrable F (Access.gauss A) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    simp only [F]
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.norm_exp_ofReal_mul_I]
  simp_rw [h1]
  rw [Complex.reCLM.integral_comp_comm hi, integral_const_mul, Access.char_gauss hA v]
  have e : Complex.exp (-((v ⬝ᵥ A *ᵥ v : ℝ) : ℂ) / 2) =
      ((Real.exp (-(v ⬝ᵥ A *ᵥ v) / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  change (Complex.exp (y * Complex.I) * ((Real.exp (-(v ⬝ᵥ A *ᵥ v) / 2) : ℝ) : ℂ)).re = _
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]

/-- A number known before step `j` depends only on the seed and the earlier increments. -/
lemma same_before {j : ℕ} {Y : Input r J → ℝ} (hY : Measurable[before r J j] Y) {p q : Input r J}
    (h1 : p.1 = q.1) (h2 : ∀ i : Fin J, i.1 < j → p.2 i = q.2 i) : Y p = Y q := by
  obtain ⟨B, -, hB⟩ := hY (measurableSet_singleton (Y p))
  have h3 : p ∈ Y ⁻¹' {Y p} := rfl
  rw [← hB] at h3
  have e : ((q.1, fun i : {i : Fin J // i.1 < j} => q.2 i) :
      unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ)) =
      (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) := by
    rw [h1]; congr 1; funext i; exact (h2 i i.2).symm
  have h4 : q ∈ Y ⁻¹' {Y p} := by
    rw [← hB]
    change ((q.1, fun i : {i : Fin J // i.1 < j} => q.2 i) :
        unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ)) ∈ B
    rw [e]; exact h3
  exact h4.symm

/-- Replace the increment of step `j`. -/
def swapAt (j : Fin J) (z : Input r J × (Fin r → ℝ)) : Input r J :=
  (z.1.1, Function.update z.1.2 j z.2)

/-- Replacing one coordinate by an independent copy does not change a product law. -/
lemma pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, MeasurableSpace (V i)] (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : ι) : ((Measure.pi μ).prod (μ j)).map (fun z => Function.update z.1 j z.2) =
      Measure.pi μ := by
  have hm : Measurable fun z : (∀ i, V i) × V j => Function.update z.1 j z.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun z : (∀ i, V i) × V j => Function.update z.1 j z.2) ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s j univ)) ×ˢ (s j) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]; simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h'
      · have := h i
        rw [Function.update_of_ne hi] at this
        rwa [Function.update_of_ne hi]
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, measure_univ, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma measurable_put (j : Fin J) :
    Measurable fun z : (Fin J → Fin r → ℝ) × (Fin r → ℝ) => Function.update z.1 j z.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = j
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_swapAt (j : Fin J) : Measurable (swapAt j : Input r J × (Fin r → ℝ) → _) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_put j).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- An independent copy of one increment does not change the law of the inputs. -/
lemma swapAt_law (j : Fin J) :
    ((inputs J S).prod (Access.gauss (S (j + 1) - S j))).map (swapAt j) = inputs J S := by
  let γ : Fin J → Measure (Fin r → ℝ) := fun i => Access.gauss (S (i + 1) - S i)
  have a : (inputs J S).prod (γ j) = (((volume : Measure unitInterval).prod
      ((Measure.pi γ).prod (γ j))).map MeasurableEquiv.prodAssoc.symm) :=
    (measurePreserving_prodAssoc (volume : Measure unitInterval) (Measure.pi γ)
      (γ j)).symm.map_eq.symm
  change ((inputs J S).prod (γ j)).map (swapAt j) = _
  rw [a, Measure.map_map (measurable_swapAt j) (MeasurableEquiv.measurable _)]
  have b : swapAt j ∘ MeasurableEquiv.prodAssoc.symm = Prod.map id
      (fun z : (Fin J → Fin r → ℝ) × (Fin r → ℝ) => Function.update z.1 j z.2) := rfl
  rw [b, ← Measure.map_prod_map _ _ measurable_id (measurable_put j), Measure.map_id, pi_update]
  rfl

lemma measurable_dot (v : Fin r → ℝ) : Measurable fun x : Fin r → ℝ => x ⬝ᵥ v := by
  unfold dotProduct; fun_prop

/-- The next increment is independent of what is known before it. -/
lemma cos_next (hS : Schedule J S) (j : Fin J) {Y : Input r J → ℝ}
    (hY : Measurable[before r J j] Y) (v : Fin r → ℝ) :
    ∫ p, Real.cos (Y p + p.2 j ⬝ᵥ v) ∂(inputs J S) =
      Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2) * ∫ p, Real.cos (Y p) ∂(inputs J S) := by
  have hYm : Measurable Y := hY.mono (Access.before_le r J j) le_rfl
  have hc : Measurable fun p : Input r J => p.2 j := by fun_prop
  have h1 : Measurable fun p : Input r J => Real.cos (Y p + p.2 j ⬝ᵥ v) :=
    Real.measurable_cos.comp (hYm.add ((measurable_dot v).comp hc))
  have h2 : Measurable fun z : Input r J × (Fin r → ℝ) => Real.cos (Y z.1 + z.2 ⬝ᵥ v) :=
    Real.measurable_cos.comp ((hYm.comp measurable_fst).add ((measurable_dot v).comp measurable_snd))
  have h3 : ∀ z, Y (swapAt j z) = Y z.1 := fun z => same_before hY rfl fun i hi =>
    Function.update_of_ne (fun h => by rw [h] at hi; exact lt_irrefl _ hi) _ _
  have h4 : ∀ z : Input r J × (Fin r → ℝ), (swapAt j z).2 j = z.2 := fun z => by simp [swapAt]
  have h5 : ∫ p, Real.cos (Y p + p.2 j ⬝ᵥ v) ∂(inputs J S) =
      ∫ z, Real.cos (Y z.1 + z.2 ⬝ᵥ v)
        ∂((inputs J S).prod (Access.gauss (S (j + 1) - S j))) := by
    conv_lhs => rw [← swapAt_law (S := S) j]
    rw [integral_map (measurable_swapAt j).aemeasurable h1.aestronglyMeasurable]
    simp_rw [h3, h4]
  have h6 : Integrable (fun z : Input r J × (Fin r → ℝ) => Real.cos (Y z.1 + z.2 ⬝ᵥ v))
      ((inputs J S).prod (Access.gauss (S (j + 1) - S j))) :=
    Integrable.of_bound h2.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by simpa using Real.abs_cos_le_one _)
  rw [h5, integral_prod _ h6, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => cos_shift (hS.mono j j.2) (Y p) v)

/-- The increment of step `i`, zero after the last step. -/
def jumpAt (i : ℕ) (p : Input r J) : Fin r → ℝ := if h : i < J then p.2 ⟨i, h⟩ else 0

lemma jumpAt_before (i : ℕ) :
    Measurable[before r J (i + 1)] (jumpAt i : Input r J → Fin r → ℝ) := by
  have h : (jumpAt i : Input r J → Fin r → ℝ) = (fun p : Input r J => jumpAt i p) ∘
      fun p => ((p.1, Access.cut (i + 1) p.2) : Input r J) := by
    funext p
    by_cases h1 : i < J <;> simp [jumpAt, Access.cut, h1]
  have h2 : Measurable (jumpAt i : Input r J → Fin r → ℝ) := by
    unfold jumpAt; split_ifs <;> fun_prop
  rw [h]
  exact h2.comp (Access.measurable_before r J (i + 1))

/-- A block of increments is independent of what is known before it. -/
lemma cos_run (hS : Schedule J S) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ J) {Z : Input r J → ℝ}
    (hZ : Measurable[before r J i] Z) (v : Fin r → ℝ) :
    ∫ p, Real.cos (Z p + (∑ l ∈ Finset.Ico i k, jumpAt l p) ⬝ᵥ v) ∂(inputs J S) =
      Real.exp (-(v ⬝ᵥ (S k - S i) *ᵥ v) / 2) * ∫ p, Real.cos (Z p) ∂(inputs J S) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hkJ : k < J := by omega
    have hm : Measurable[before r J k]
        fun p => Z p + (∑ l ∈ Finset.Ico i k, jumpAt l p) ⬝ᵥ v := by
      refine (hZ.mono (Access.before_mono r J hik) le_rfl).add ((measurable_dot v).comp ?_)
      refine Finset.measurable_fun_sum _ fun l hl => ?_
      exact (jumpAt_before l).mono (Access.before_mono r J (Finset.mem_Ico.1 hl).2) le_rfl
    have h1 := cos_next hS ⟨k, hkJ⟩ hm v
    rw [ih (by omega), ← mul_assoc, ← Real.exp_add] at h1
    rw [show (-(v ⬝ᵥ (S (k + 1) - S i) *ᵥ v) / 2) = -(v ⬝ᵥ (S (k + 1) - S k) *ᵥ v) / 2 +
      -(v ⬝ᵥ (S k - S i) *ᵥ v) / 2 by simp only [sub_mulVec, dotProduct_sub]; ring, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [Finset.sum_Ico_succ_top hik, add_dotProduct, ← add_assoc]
    simp [jumpAt, hkJ]

/-! ### Matrices of a schedule -/

lemma sched_diff (hS : Schedule J S) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ J) :
    (S k - S j).PosSemidef := by
  induction k, hjk using Nat.le_induction with
  | base => rw [sub_self]; exact PosSemidef.zero
  | succ k hjk ih =>
    rw [← sub_add_sub_cancel (S (k + 1)) (S k) (S j)]
    exact (hS.mono k (by omega)).add (ih (by omega))

lemma sched_psd (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) : (S j).PosSemidef := by
  have h := sched_diff hS (Nat.zero_le j) hj
  rwa [hS.zero, sub_zero] at h

lemma sched_rest (hS : Schedule J S) {j : ℕ} (hj : j ≤ J) : (1 - S j).PosSemidef := by
  have h := sched_diff hS hj le_rfl
  rwa [hS.one] at h

lemma form_nonneg {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (a : Fin r → ℝ) :
    0 ≤ a ⬝ᵥ A *ᵥ a := by simpa using hA.dotProduct_mulVec_nonneg a

lemma form_sub (A B : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ (A - B) *ᵥ a = a ⬝ᵥ A *ᵥ a - a ⬝ᵥ B *ᵥ a := by rw [sub_mulVec, dotProduct_sub]

lemma form_rest (A : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ (1 - A) *ᵥ a = a ⬝ᵥ a - a ⬝ᵥ A *ᵥ a := by rw [form_sub, one_mulVec]

/-! ### Coarse times -/

open Classical in
/-- The coarse times: zero, and then the last times at which `f` is at most `0, e, 2 e, …`. -/
def levels (f : ℕ → ℝ) (e : ℝ) (J : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.findGreatest (fun t => f t ≤ i * e) J

section levels
variable {f : ℕ → ℝ} {e : ℝ}

lemma levels_le (i : ℕ) : levels f e J i ≤ J := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact Nat.findGreatest_le _

lemma levels_mono (he : 0 ≤ e) : Monotone (levels f e J) := by
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    refine Nat.findGreatest_mono_left (fun t ht => le_trans ht ?_) J
    push_cast; nlinarith

lemma levels_end {i : ℕ} (h : f J ≤ i * e) : levels f e J (i + 1) = J := by
  classical
  exact le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl h)

/-- Little happens between the first step after a coarse time and the next coarse time. -/
lemma levels_gap (he : 0 ≤ e) (h0 : f 0 = 0) (h1 : 0 < J → 0 ≤ f 1) {i : ℕ}
    (hi : levels f e J i < J) : f (levels f e J (i + 1)) ≤ f (levels f e J i + 1) + e := by
  classical
  have h2 : f (levels f e J (i + 1)) ≤ i * e :=
    Nat.findGreatest_spec (P := fun t => f t ≤ i * e) (Nat.zero_le J)
      (by rw [h0]; positivity)
  cases i with
  | zero =>
    have := h1 (Nat.zero_lt_of_lt hi)
    simp only [levels, Nat.cast_zero, zero_mul] at h2 ⊢
    linarith
  | succ i =>
    have h3 : ¬ f (levels f e J (i + 1) + 1) ≤ i * e :=
      Nat.findGreatest_is_greatest (P := fun t => f t ≤ i * e) (Nat.lt_succ_self _) hi
    push_cast at h2
    linarith [not_le.1 h3]
end levels

/-! ### Predictions -/

/-- The prediction of the displacement before step `j`. -/
def guess (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (D : Input r J → Fin r → ℝ) (j : ℕ) :
    Input r J → Fin r → ℝ := (inputs J S)[D | before r J j]

variable {D : Input r J → Fin r → ℝ}

lemma guess_before (j : ℕ) : Measurable[before r J j] (guess S D j) :=
  stronglyMeasurable_condExp.measurable

lemma guess_memLp (hD : MemLp D 2 (inputs J S)) (j : ℕ) : MemLp (guess S D j) 2 (inputs J S) :=
  hD.condExp (by norm_num)

lemma before_full : before r J J = (inferInstance : MeasurableSpace (Input r J)) := by
  refine le_antisymm (Access.before_le r J J) ?_
  have h := Access.measurable_before r J J
  simp only [Access.cut_all] at h
  intro s hs
  exact h hs

lemma guess_full (hD : Measurable D) (h2 : MemLp D 2 (inputs J S)) : guess S D J = D := by
  refine condExp_of_stronglyMeasurable (Access.before_le r J J) ?_
    (h2.integrable (by norm_num))
  rw [before_full]
  exact hD.stronglyMeasurable

/-- Every prediction error is at most the identity. -/
lemma resid_sq (hS : Schedule J S) (hD : Delayed J S 1 D) {j : ℕ} (hj : j ≤ J) (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ (D p - guess S D j p)) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ a := by
  rcases hj.lt_or_eq with h | rfl
  · refine (hD.delay j h a).trans ?_
    rw [form_rest]
    linarith [form_nonneg (sched_psd hS (Nat.succ_le_of_lt h)) a]
  · rw [guess_full hD.meas hD.sq]
    simpa using Access.Exposure.dot_self_nonneg a

end Band

#print axioms Band.resid_sq
