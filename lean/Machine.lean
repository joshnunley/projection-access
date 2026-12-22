import Micro
import Mathlib.Probability.Independence.InfinitePi

/-! An arbitrary adaptive sequence of products with a Gaussian matrix, and a simulation
of its transcript from independent Gaussian vectors. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix

namespace Access.Exposure

section fiber
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Laws which agree in almost every fiber agree after mixing the fibers. -/
lemma map_prod_congr {Q : Measure α} [SFinite Q] {μ : Measure β} [SFinite μ] {ν : Measure γ}
    [SFinite ν] {f : α × β → δ} {g : α × γ → δ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a, μ.map (fun b => f (a, b)) = ν.map (fun c => g (a, c))) :
    (Q.prod μ).map f = (Q.prod ν).map g := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs, Measure.prod_apply (hf hs),
    Measure.prod_apply (hg hs)]
  refine lintegral_congr fun a => ?_
  have hf' : Measurable fun b => f (a, b) := hf.comp measurable_prodMk_left
  have hg' : Measurable fun c => g (a, c) := hg.comp measurable_prodMk_left
  have h1 := congrArg (fun m => m s) (h a)
  rw [Measure.map_apply hf' hs, Measure.map_apply hg' hs] at h1
  exact h1

end fiber

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Normalize a vector, sending zero to zero. -/
noncomputable def nrm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ι → ℝ := (√(x ⬝ᵥ x))⁻¹ • x

lemma dot_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma nrm_unit {ι : Type*} [Fintype ι] (x : ι → ℝ) : Unit0 (nrm x) := by
  by_cases h : x ⬝ᵥ x = 0
  · left; simp [nrm, h]
  · right
    have h0 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm h)
    simp only [nrm, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h]

lemma nrm_scale {ι : Type*} [Fintype ι] (x : ι → ℝ) : √(x ⬝ᵥ x) • nrm x = x := by
  by_cases h : x ⬝ᵥ x = 0
  · have : x = 0 := dotProduct_self_eq_zero.1 h
    simp [this, nrm]
  · have h0 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm h)
    rw [nrm, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_smul]

@[fun_prop] lemma measurable_nrm {ι : Type*} [Fintype ι] : Measurable (nrm : (ι → ℝ) → ι → ℝ) := by
  unfold nrm; fun_prop

/-- One request. A backward request `y` is followed by the forward request at its answer.
A forward request is given by `x`. Both may depend on the known part of the matrix. -/
structure Query (ι κ : Type*) [Fintype ι] [Fintype κ] where
  back : Bool
  y : State ι κ → ι → ℝ
  x : State ι κ → κ → ℝ
  my : Measurable y
  mx : Measurable x

/-- The new unit direction on the left. -/
noncomputable def Query.left (q : Query ι κ) (s : State ι κ) : ι → ℝ :=
  if q.back then nrm ((1 - s.1) *ᵥ q.y s) else 0

/-- The new unit direction on the right, after the answer `z` to the left request. -/
noncomputable def Query.right (q : Query ι κ) (s : State ι κ) (z : κ → ℝ) : κ → ℝ :=
  nrm ((1 - s.2.1) *ᵥ (if q.back then z else q.x s))

/-- Update with the answers of an actual matrix. -/
noncomputable def Query.ask (q : Query ι κ) (s : State ι κ) (X : Matrix ι κ ℝ) : State ι κ :=
  let z := Xᵀ *ᵥ q.left s
  let v := q.right s z
  putR (putL s (q.left s) z) v (X *ᵥ v)

/-- Update with simulated answers from fresh Gaussian vectors. -/
noncomputable def Query.draw (q : Query ι κ) (s : State ι κ) (ξ : (κ → ℝ) × (ι → ℝ)) : State ι κ :=
  let z := ansL s (q.left s) ξ.1
  let v := q.right s z
  putR (putL s (q.left s) z) v (ansR (putL s (q.left s) z) v ξ.2)

section measurability
variable {α : Type*} [MeasurableSpace α] {s : α → State ι κ} {a : α → ι → ℝ} {c : α → κ → ℝ}
  {X : α → Matrix ι κ ℝ}

@[fun_prop] lemma measurable_putR (hs : Measurable s) (hc : Measurable c) (ha : Measurable a) :
    Measurable fun p => putR (s p) (c p) (a p) := by unfold putR; fun_prop

@[fun_prop] lemma measurable_putL (hs : Measurable s) (ha : Measurable a) (hc : Measurable c) :
    Measurable fun p => putL (s p) (a p) (c p) := by unfold putL; fun_prop

@[fun_prop] lemma measurable_ansR (hs : Measurable s) (hc : Measurable c) (ha : Measurable a) :
    Measurable fun p => ansR (s p) (c p) (a p) := by unfold ansR; fun_prop

@[fun_prop] lemma measurable_ansL (hs : Measurable s) (ha : Measurable a) (hc : Measurable c) :
    Measurable fun p => ansL (s p) (a p) (c p) := by unfold ansL; fun_prop

@[fun_prop] lemma measurable_fill' (hs : Measurable s) (hX : Measurable X) :
    Measurable fun p => fill (s p) (X p) := by unfold fill; fun_prop

@[fun_prop] lemma Query.measurable_left (q : Query ι κ) (hs : Measurable s) :
    Measurable fun p => q.left (s p) := by
  have := q.my.comp hs
  unfold Query.left
  split_ifs
  · exact measurable_nrm.comp (measurable_mvec (by fun_prop) this)
  · exact measurable_const

@[fun_prop] lemma Query.measurable_right (q : Query ι κ) (hs : Measurable s) (hc : Measurable c) :
    Measurable fun p => q.right (s p) (c p) := by
  have := q.mx.comp hs
  unfold Query.right
  split_ifs
  · exact measurable_nrm.comp (measurable_mvec (by fun_prop) hc)
  · exact measurable_nrm.comp (measurable_mvec (by fun_prop) this)

@[fun_prop] lemma Query.measurable_ask (q : Query ι κ) (hs : Measurable s) (hX : Measurable X) :
    Measurable fun p => q.ask (s p) (X p) := by
  unfold Query.ask; fun_prop

@[fun_prop] lemma Query.measurable_draw (q : Query ι κ) (hs : Measurable s)
    {ξ : α → (κ → ℝ) × (ι → ℝ)} (hξ : Measurable ξ) :
    Measurable fun p => q.draw (s p) (ξ p) := by
  unfold Query.draw; fun_prop

end measurability

lemma proj_nrm {A : Matrix ι ι ℝ} (h : A * A = A) (x : ι → ℝ) :
    A *ᵥ nrm ((1 - A) *ᵥ x) = 0 := by
  rw [nrm, mulVec_smul, mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec, smul_zero]

lemma Query.left_unit (q : Query ι κ) (s : State ι κ) : Unit0 (q.left s) := by
  unfold Query.left
  split_ifs
  · exact nrm_unit _
  · exact Or.inl rfl

lemma Query.left_new (q : Query ι κ) {s : State ι κ} (hs : Valid s) : s.1 *ᵥ q.left s = 0 := by
  unfold Query.left
  split_ifs
  · exact proj_nrm hs.idemA _
  · exact mulVec_zero _

lemma Query.right_unit (q : Query ι κ) (s : State ι κ) (z : κ → ℝ) : Unit0 (q.right s z) :=
  nrm_unit _

lemma Query.right_new (q : Query ι κ) {s : State ι κ} (hs : Valid s) (z : κ → ℝ) :
    s.2.1 *ᵥ q.right s z = 0 := proj_nrm hs.idemC _

lemma Query.valid_draw (q : Query ι κ) {s : State ι κ} (hs : Valid s)
    (ξ : (κ → ℝ) × (ι → ℝ)) : Valid (q.draw s ξ) :=
  valid_putR (valid_putL hs (q.left_unit s) (q.left_new hs) _) (q.right_unit s _)
    (q.right_new hs _) _

/-- One adaptive request to a partially known Gaussian matrix has the simulated law. -/
theorem Query.law (q : Query ι κ) {s : State ι κ} (hs : Valid s) :
    (gmat ι κ).map (fun X => (q.ask s (fill s X), fill s X)) =
      (((gv κ).prod (gv ι)).prod (gmat ι κ)).map
        (fun p => (q.draw s p.1, fill (q.draw s p.1) p.2)) := by
  set b := q.left s with hb
  let F : (κ → ℝ) × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ := fun p =>
    (putR (putL s b p.1) (q.right s p.1) (p.2 *ᵥ q.right s p.1), p.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hL := congrArg (Measure.map F) (law_left hs (q.left_unit s) (q.left_new hs))
  rw [Measure.map_map hF (by fun_prop), Measure.map_map hF (by fun_prop)] at hL
  refine hL.trans ?_
  -- condition on the answer to the left request
  have hassoc : ((gv κ).prod (gv ι)).prod (gmat ι κ) =
      ((gv κ).prod ((gv ι).prod (gmat ι κ))).map MeasurableEquiv.prodAssoc.symm := by
    rw [← (measurePreserving_prodAssoc (gv κ) (gv ι) (gmat ι κ)).map_eq,
      Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
    simp
  have hdraw : Measurable fun p : ((κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
      (q.draw s p.1, fill (q.draw s p.1) p.2) := by fun_prop
  rw [hassoc, Measure.map_map hdraw (MeasurableEquiv.measurable _)]
  refine map_prod_congr (hF.comp (by fun_prop))
    (hdraw.comp (MeasurableEquiv.measurable _)) fun c => ?_
  set s1 := putL s b (ansL s b c) with hs1
  have v1 : Valid s1 := valid_putL hs (q.left_unit s) (q.left_new hs) _
  set v := q.right s (ansL s b c) with hv
  let H : (ι → ℝ) × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ := fun p => (putR s1 v p.1, p.2)
  have hH : Measurable H := by unfold H; fun_prop
  have hvn : s1.2.1 *ᵥ v = 0 := q.right_new hs (ansL s b c)
  have hR := congrArg (Measure.map H) (law_right v1 (q.right_unit s _) hvn)
  rw [Measure.map_map hH (by fun_prop), Measure.map_map hH (by fun_prop)] at hR
  exact hR

end Access.Exposure

#print axioms Access.Exposure.Query.law
