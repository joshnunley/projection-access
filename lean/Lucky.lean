import Joint
import Mixture

/-! One signed choice of rows. Its fitted direction is the normalized combination of rows. Given the
length of that combination, the fit is a fresh Gaussian array with one shifted column. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

open Exposure

variable {κ : Type*} [Fintype κ] {n r : ℕ}

/-- A vector scaled to unit length. -/
noncomputable def unitize (c : κ → ℝ) : κ → ℝ := (√(c ⬝ᵥ c))⁻¹ • c

lemma unitize_unit {c : κ → ℝ} (h : 0 < c ⬝ᵥ c) : unitize c ⬝ᵥ unitize c = 1 := by
  rw [unitize, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

lemma dot_unitize {c : κ → ℝ} (h : 0 < c ⬝ᵥ c) : c ⬝ᵥ unitize c = √(c ⬝ᵥ c) := by
  rw [unitize, dotProduct_smul, smul_eq_mul]
  have h1 := (Real.sqrt_pos.2 h).ne'
  nth_rw 2 [← Real.mul_self_sqrt h.le]
  field_simp

@[fun_prop] lemma measurable_unitize : Measurable (unitize : (κ → ℝ) → κ → ℝ) := by
  unfold unitize dotProduct; fun_prop

/-- The fitted rows: the scalar fit in the direction of a combination of rows, followed by
untouched columns. -/
noncomputable def fitRows (w : Fin n → ℝ) (X : Fin n → κ → ℝ) (H : Fin n → Fin r → ℝ) :
    Fin n → Fin (r + 1) → ℝ := fun i => vecCons (X i ⬝ᵥ unitize (comb w X)) (H i)

/-- A Gaussian array whose first column has prescribed component `l` along `w`. -/
noncomputable def push (w : Fin n → ℝ) (l : ℝ) (G : Fin n → Fin (r + 1) → ℝ) :
    Fin n → Fin (r + 1) → ℝ := fun i =>
  G i + (w i * (l - ∑ j, w j * G j 0)) • (Pi.single 0 1 : Fin (r + 1) → ℝ)

lemma measurable_cons {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → Fin r → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (vecCons (f x) (g x) : Fin (r + 1) → ℝ) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hf
    · simpa using (measurable_pi_iff.1 hg) j

lemma measurable_fitRows (w : Fin n → ℝ) : Measurable
    fun x : (Fin n → κ → ℝ) × (Fin n → Fin r → ℝ) => fitRows w x.1 x.2 := by
  refine measurable_pi_iff.2 fun i => measurable_cons ?_ (by fun_prop)
  unfold dotProduct
  fun_prop

lemma measurable_push (w : Fin n → ℝ) (l : ℝ) :
    Measurable (push w l : (Fin n → Fin (r + 1) → ℝ) → _) := by
  unfold push; fun_prop

omit [Fintype κ] in
/-- The resampled matrix has the new combination of rows. -/
lemma comb_resample {w : Fin n → ℝ} (hw : w ⬝ᵥ w = 1) (z : κ → ℝ) (X : Fin n → κ → ℝ) :
    comb w (fun i => X i - w i • comb w X + w i • z) = z := by
  have h1 : ∑ i, w i * w i = 1 := hw
  have h2 : comb w (fun i => X i - w i • comb w X + w i • z) =
      comb w X - (∑ i, w i * w i) • comb w X + (∑ i, w i * w i) • z := by
    conv_lhs => unfold comb
    simp only [smul_add, smul_sub, smul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    rfl
  rw [h2, h1, one_smul, one_smul, sub_self, zero_add]

/-- The fit of a resampled matrix is a pushed array. -/
lemma fit_resample {w : Fin n → ℝ} (hw : w ⬝ᵥ w = 1) {z : κ → ℝ} (hz : 0 < z ⬝ᵥ z)
    (X : Fin n → κ → ℝ) (H : Fin n → Fin r → ℝ) :
    fitRows w (fun i => X i - w i • comb w X + w i • z) H =
      push w √(z ⬝ᵥ z) (fun i => vecCons (X i ⬝ᵥ unitize z) (H i)) := by
  funext i
  unfold fitRows push
  rw [comb_resample hw]
  have h1 : comb w X ⬝ᵥ unitize z = ∑ j, w j * (X j ⬝ᵥ unitize z) := by
    unfold comb
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, smul_eq_mul]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [cons_val_zero, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, dot_unitize hz, h1,
      smul_eq_mul, smul_eq_mul]
    ring
  · simp only [cons_val_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, add_zero]

/-- A column along a unit vector, followed by independent columns, is a Gaussian array. -/
lemma cons_law {q : κ → ℝ} (hq : q ⬝ᵥ q = 1) :
    ((gm (Fin n) κ).prod (gm (Fin n) (Fin r))).map
      (fun x i => (vecCons (x.1 i ⬝ᵥ q) (x.2 i) : Fin (r + 1) → ℝ)) = gm (Fin n) (Fin (r + 1)) := by
  have mm : Measurable fun (x : (Fin n → κ → ℝ) × (Fin n → Fin r → ℝ)) i =>
      (vecCons (x.1 i ⬝ᵥ q) (x.2 i) : Fin (r + 1) → ℝ) :=
    measurable_pi_iff.2 fun i => measurable_cons (by unfold dotProduct; fun_prop) (by fun_prop)
  have : IsProbabilityMeasure (((gm (Fin n) κ).prod (gm (Fin n) (Fin r))).map
      (fun x i => (vecCons (x.1 i ⬝ᵥ q) (x.2 i) : Fin (r + 1) → ℝ))) :=
    Measure.isProbabilityMeasure_map mm.aemeasurable
  refine ext_char fun a => ?_
  rw [integral_map mm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  have h1 : ∀ x : (Fin n → κ → ℝ) × (Fin n → Fin r → ℝ),
      Complex.exp ((∑ i, (vecCons (x.1 i ⬝ᵥ q) (x.2 i) : Fin (r + 1) → ℝ) ⬝ᵥ a i : ℝ) * Complex.I) =
      Complex.exp ((∑ i, x.1 i ⬝ᵥ (a i 0 • q) : ℝ) * Complex.I) *
        Complex.exp ((∑ i, x.2 i ⬝ᵥ (fun j => a i (Fin.succ j)) : ℝ) * Complex.I) := by
    intro x
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    have h2 : ∀ i, (vecCons (x.1 i ⬝ᵥ q) (x.2 i) : Fin (r + 1) → ℝ) ⬝ᵥ a i =
        x.1 i ⬝ᵥ (a i 0 • q) + x.2 i ⬝ᵥ (fun j => a i (Fin.succ j)) := fun i => by
      rw [dotProduct, Fin.sum_univ_succ, dotProduct_smul, smul_eq_mul]
      simp only [cons_val_zero, cons_val_succ]
      rw [mul_comm]
      rfl
    simp only [h2]
  simp_rw [h1]
  rw [integral_prod_mul (fun X : Fin n → κ → ℝ =>
      Complex.exp ((∑ i, X i ⬝ᵥ (a i 0 • q) : ℝ) * Complex.I))
    (fun H : Fin n → Fin r → ℝ =>
      Complex.exp ((∑ i, H i ⬝ᵥ (fun j => a i (Fin.succ j)) : ℝ) * Complex.I)),
    char_gm, char_gm, ← Complex.exp_add]
  congr 1
  have h2 : ∑ i, a i ⬝ᵥ a i = ∑ i, (a i 0 • q) ⬝ᵥ (a i 0 • q) +
      ∑ i, (fun j => a i (Fin.succ j)) ⬝ᵥ (fun j => a i (Fin.succ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct, Fin.sum_univ_succ, smul_dotProduct, dotProduct_smul, hq, smul_eq_mul,
      smul_eq_mul, mul_one]
    rfl
  rw [h2]
  push_cast
  ring

/-- A long combination of rows gives a good fit at least as often as the pushed array does. -/
theorem lucky {w : Fin n → ℝ} (hn : 0 < n) (hw : w ⬝ᵥ w = 1) {L U : ℝ} (hL : 0 < L)
    {ν : Measure (Fin (r + 1) → ℝ)} {e δ : ℝ≥0∞}
    (h : ∀ l : ℝ, 0 ≤ l → L ≤ l ^ 2 → l ^ 2 ≤ U →
      δ ≤ gm (Fin n) (Fin (r + 1)) {G | W2 (rowLaw (push w l G)) ν < e}) :
    gv κ {z | L ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ U} * δ ≤ ((gm (Fin n) κ).prod (gm (Fin n) (Fin r)))
      {x | L ≤ comb w x.1 ⬝ᵥ comb w x.1 ∧ W2 (rowLaw (fitRows w x.1 x.2)) ν < e} := by
  set A : Set ((Fin n → κ → ℝ) × (Fin n → Fin r → ℝ)) :=
    {x | L ≤ comb w x.1 ⬝ᵥ comb w x.1 ∧ W2 (rowLaw (fitRows w x.1 x.2)) ν < e} with hA
  have mr : MeasurableSet {G : Fin n → Fin (r + 1) → ℝ | W2 (rowLaw G) ν < e} := by
    have h1 := (measurableSet_rows hn ν e).compl
    refine (congrArg MeasurableSet ?_).mp h1
    ext G; simp
  have mA : MeasurableSet A := by
    have h1 : Measurable fun x : (Fin n → κ → ℝ) × (Fin n → Fin r → ℝ) =>
        comb w x.1 ⬝ᵥ comb w x.1 := by unfold dotProduct; fun_prop
    exact (measurableSet_le measurable_const h1).inter (measurable_fitRows w mr)
  let Ψ : (κ → ℝ) × (Fin n → κ → ℝ) → Fin n → κ → ℝ :=
    fun p i => p.2 i - w i • comb w p.2 + w i • p.1
  have mΨ : Measurable Ψ := by unfold Ψ; fun_prop
  have h1 : ((gv κ).prod (gm (Fin n) κ)).map Ψ = gm (Fin n) κ := resample_left w hw
  have h2 : (gm (Fin n) κ).prod (gm (Fin n) (Fin r)) =
      ((gv κ).prod ((gm (Fin n) κ).prod (gm (Fin n) (Fin r)))).map
        (fun p => (Ψ (p.1, p.2.1), p.2.2)) := by
    conv_lhs => rw [← h1, ← Measure.map_id (μ := gm (Fin n) (Fin r))]
    rw [Measure.map_prod_map _ _ mΨ measurable_id, ← Measure.prodAssoc_prod,
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl
  have mP : Measurable fun p : (κ → ℝ) × ((Fin n → κ → ℝ) × (Fin n → Fin r → ℝ)) =>
      (Ψ (p.1, p.2.1), p.2.2) := by fun_prop
  rw [h2, Measure.map_apply mP mA, Measure.prod_apply (mP mA)]
  have mW : MeasurableSet {z : κ → ℝ | L ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ U} := by
    have h3 : Measurable fun z : κ → ℝ => z ⬝ᵥ z := by unfold dotProduct; fun_prop
    exact (measurableSet_le measurable_const h3).inter (measurableSet_le h3 measurable_const)
  rw [mul_comm, ← lintegral_indicator_const mW]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ {z : κ → ℝ | L ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ U}
  · rw [Set.indicator_of_mem hz]
    have hz0 : 0 < z ⬝ᵥ z := hL.trans_le hz.1
    have hs : √(z ⬝ᵥ z) ^ 2 = z ⬝ᵥ z := Real.sq_sqrt hz0.le
    refine (h √(z ⬝ᵥ z) (Real.sqrt_nonneg _) (by rw [hs]; exact hz.1)
      (by rw [hs]; exact hz.2)).trans ?_
    have mc : Measurable fun (x : (Fin n → κ → ℝ) × (Fin n → Fin r → ℝ)) i =>
        (vecCons (x.1 i ⬝ᵥ unitize z) (x.2 i) : Fin (r + 1) → ℝ) :=
      measurable_pi_iff.2 fun i => measurable_cons (by unfold dotProduct; fun_prop) (by fun_prop)
    have h3 := Measure.map_apply (μ := (gm (Fin n) κ).prod (gm (Fin n) (Fin r))) mc
      (measurable_push w √(z ⬝ᵥ z) mr)
    rw [cons_law (r := r) (unitize_unit hz0)] at h3
    refine (le_of_eq h3).trans ?_
    · refine measure_mono fun x hx => ?_
      refine ⟨?_, ?_⟩
      · change L ≤ comb w (Ψ (z, x.1)) ⬝ᵥ comb w (Ψ (z, x.1))
        rw [show comb w (Ψ (z, x.1)) = z from comb_resample hw z x.1]
        exact hz.1
      · change W2 (rowLaw (fitRows w (Ψ (z, x.1)) x.2)) ν < e
        rw [show fitRows w (Ψ (z, x.1)) x.2 = _ from fit_resample hw hz0 x.1 x.2]
        exact hx
  · rw [Set.indicator_of_notMem hz]; exact zero_le

end Access

#print axioms Access.lucky
