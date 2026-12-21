import Average

/-! Estimate at a node. The first leaf coordinate is the immediate child,
the second indexes leaves inside each child. The suffix estimate uses only
its support on a child and a sum-of-squares bound on those supports. -/

noncomputable section
namespace Access.Tree
open Real Finset
variable {ι E F : Type} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup F] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
theorem minkowski {v w : ι → F} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : energy v ≤ a^2) (hw : energy w ≤ b^2) :
    energy (fun i => v i + w i) ≤ (a+b)^2 := by
  have hc := size ι
  rw [energy, div_le_iff₀ hc] at hv hw ⊢
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖) (fun i => ‖w i‖)
  have h : (∑ i, ‖v i‖ * ‖w i‖) ≤ a*b*(Fintype.card ι:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine cs.trans ?_
    exact (mul_le_mul hv hw (by positivity) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ i, (‖v i‖+‖w i‖)^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ = (∑ i, ‖v i‖^2) + 2*(∑ i, ‖v i‖ * ‖w i‖) + (∑ i, ‖w i‖^2) := by
      simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
    _ ≤ _ := by linarith

variable {C L : Type} [Fintype C] [Nonempty C] [Fintype L] [Nonempty L]

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ E] in
theorem suffix (w : C × L → F) (v : E) (budget : C → ℝ)
    (h : ∀ i, ‖w i‖^2 ≤ budget i.1)
    (total : ∑ c, budget c ≤ ‖v‖^2) :
    energy w ≤ ‖v‖^2 / Fintype.card C := by
  have hc := size C
  have hl := size L
  rw [energy, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_le_div_iff₀ (by positivity) hc]
  calc
    _ ≤ (∑ i, ∑ _ : L, budget i)*(Fintype.card C:ℝ) :=
      mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        h (i,j)) hc.le
    _ = (Fintype.card L:ℝ)*(∑ i, budget i)*Fintype.card C := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    _ ≤ _ := by
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left total hl.le)
        hc.le) (le_of_eq (by ring))

theorem node (v : C × L → E) (T : C × L → E →ₗ[ℝ] F) (P : E →ₗ[ℝ] F)
    (budget : C → E → ℝ) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (cap : ∀ i, ‖v i‖^2 ≤ c)
    (diff : ∀ i j, ‖v i - v j‖^2 ≤ 2*(c*a))
    (contract : ∀ i x, ‖T i x‖ ≤ ‖x‖)
    (disjoint : ∀ x, ∑ j, budget j x ≤ ‖x‖^2)
    (support : ∀ i x, ‖T i x - P x‖^2 ≤ budget i.1 x) :
    energy (fun i => T i (v i) - P (avg v)) ≤
      c * (√a + 1 / √(Fintype.card C : ℝ))^2 := by
  have hn := size C
  let w := fun i => T i (v i - avg v)
  let r := fun i => T i (avg v) - P (avg v)
  have h₁ : energy w ≤ (√c * √a)^2 := by
    rw [mul_pow, sq_sqrt hc, sq_sqrt ha]
    refine le_trans ?_ (variance_le diff)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (contract _ _) _
  have h₂ : energy r ≤ (√c / √(Fintype.card C : ℝ))^2 := by
    rw [div_pow, sq_sqrt hc, sq_sqrt hn.le]
    refine (suffix r (avg v) (fun j => budget j (avg v))
      (fun i => support i _) (disjoint _)).trans ?_
    exact div_le_div_of_nonneg_right ((avg_le v).trans (energy_le cap)) hn.le
  have h := minkowski (by positivity) (by positivity) h₁ h₂
  have he : (fun i => T i (v i) - P (avg v)) = fun i => w i + r i := by
    funext i
    dsimp [w,r]
    rw [map_sub]
    abel
  rw [he]
  refine h.trans_eq ?_
  rw [show √c * √a + √c / √(Fintype.card C : ℝ) =
    √c * (√a + 1 / √(Fintype.card C : ℝ)) by ring, mul_pow, sq_sqrt hc]

end Access.Tree
#print axioms Access.Tree.minkowski
#print axioms Access.Tree.suffix
#print axioms Access.Tree.node
