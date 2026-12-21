import Average

/-! Deterministic part of the product converse. All matrices are tested
in an arbitrary unit direction. a i is the mass of that direction at
product block i. h i is the corresponding shift divided by √n. -/

noncomputable section
namespace Access.Product
open Finset
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Charges (h : ι → E) (a : ι → ℝ) : Prop where
  orth : ∀ i j, i ≠ j → inner ℝ (h i) (h j) = 0
  bound : ∀ i, ‖h i‖^2 ≤ a i
  mass : ∑ i, a i = 1

variable {h : ι → E} {a : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem energy_sum (x : ι → E) (orth : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = 0)
    (s : Finset ι) : ‖∑ i ∈ s, x i‖^2 = ∑ i ∈ s, ‖x i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_sum, sum_eq_single_of_mem i hi (fun j _ hj => orth i j hj.symm),
    real_inner_self_eq_norm_sq]

theorem Charges.after (H : Charges h a) (s : Finset ι) :
    ‖(∑ i, h i) - ∑ i ∈ s, h i‖^2 ≤ 1 - ∑ i ∈ s, a i := by
  rw [← eq_sub_of_add_eq (sum_compl_add_sum s h), energy_sum h H.orth,
    ← H.mass, ← eq_sub_of_add_eq (sum_compl_add_sum s a)]
  exact sum_le_sum fun i _ => H.bound i

theorem Charges.total (H : Charges h a) (first : ι) (empty : h first = 0) :
    ‖∑ i, h i‖^2 ≤ 1 - a first := by
  simpa [empty] using H.after {first}

/-- The extra information condition is a choice of *which* sum to use.
An isolated large block is included, and a small group can be excluded. -/
theorem Charges.delay (H : Charges h a) (before through : Finset ι)
    (sub : before ⊆ through) (known : Bool) {η : ℝ} (nonneg : 0 ≤ η)
    (small : known = false → (∑ i ∈ through \ before, a i) ≤ η) :
    let seen := if known then through else before
    ‖(∑ i, h i) - ∑ i ∈ seen, h i‖^2 ≤ 1 - (∑ i ∈ through, a i) + η := by
  cases known
  · change ‖(∑ i, h i) - ∑ i ∈ before, h i‖^2 ≤ _
    linarith [H.after before, small rfl, sum_sdiff (f := a) sub]
  · exact (H.after through).trans (le_add_of_nonneg_right nonneg)

variable {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]

omit [DecidableEq ι] in
theorem actual (L : ι → X) (U : ι → X →ₗ[ℝ] B) (D : ι → B →ₗᵢ[ℝ] E)
    (hl : ∑ i, ‖L i‖^2 = 1)
    (hu : ∀ i x, ‖U i x‖ ≤ ‖x‖)
    (hd : ∀ i j, i ≠ j → ∀ x y, inner ℝ (D i x) (D j y) = 0) :
    Charges (fun i => D i (U i (L i))) (fun i => ‖L i‖^2) := by
  refine ⟨fun i j hij => hd i j hij _ _, ?_, hl⟩
  intro i
  rw [LinearIsometry.norm_map]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu i _) 2

theorem grouped (L : ι → X) (U : ι → X →ₗ[ℝ] B) (D : ι → B →ₗᵢ[ℝ] E)
    (hl : ∑ i, ‖L i‖^2 = 1)
    (hu : ∀ i x, ‖U i x‖ ≤ ‖x‖)
    (hd : ∀ i j, i ≠ j → ∀ x y, inner ℝ (D i x) (D j y) = 0)
    (first : ι) (empty : U first = 0)
    (before through : Finset ι) (sub : before ⊆ through)
    (known : Bool) {η : ℝ} (nonneg : 0 ≤ η)
    (small : known = false → (∑ i ∈ through \ before, ‖L i‖^2) ≤ η) :
    let h := fun i => D i (U i (L i))
    let seen := if known then through else before
    ‖∑ i, h i‖^2 ≤ 1 - ‖L first‖^2 ∧
    ‖(∑ i, h i) - ∑ i ∈ seen, h i‖^2 ≤ 1 - (∑ i ∈ through, ‖L i‖^2) + η := by
  have H := actual L U D hl hu hd
  exact ⟨H.total first (by simp [empty]), H.delay before through sub known nonneg small⟩

end Access.Product
#print axioms Access.Product.energy_sum
#print axioms Access.Product.Charges.after
#print axioms Access.Product.Charges.total
#print axioms Access.Product.Charges.delay
#print axioms Access.Product.actual
#print axioms Access.Product.grouped
