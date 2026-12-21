import Child
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A uniform child is selected only after constructing the joint array.
The parent record may be any measurable function of the sample space,
including the entire array of increments. -/

noncomputable section
namespace Access.Tree
open MeasureTheory ProbabilityTheory Filter Finset
open scoped BoundedContinuousFunction Topology
variable {E F : Type} [MetricSpace E] [MetricSpace F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Characterization by integration against bounded continuous functions
of the law of (record, uniformly chosen child). -/
inductive Draw (b : ℕ) (ν : ProbabilityMeasure F) (π : ProbabilityMeasure (E × F)) : Prop
| sample {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pos : 0 < b) (P : Ω → E) (X : Fin b → Ω → F)
    (hp : Measurable P) (hx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = (ν : Measure F))
    (uniform : ∀ f : E × F →ᵇ ℝ, (∫ z, f z ∂(π : Measure (E × F))) =
      ∫ w, average (fun i u => f (P u, X i u)) w ∂μ)

def discrepancy (f : E →ᵇ ℝ) (g : F →ᵇ ℝ) (m : ℝ) : E × F →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst, continuous_fst⟩ *
    (g.compContinuous ⟨Prod.snd, continuous_snd⟩ - BoundedContinuousFunction.const _ m)

theorem draw_estimate {b : ℕ} {ν : ProbabilityMeasure F} {π : ProbabilityMeasure (E × F)}
    (h : Draw b ν π) (f : E →ᵇ ℝ) (g : F →ᵇ ℝ) :
    (∫ z, discrepancy f g (∫ y, g y ∂(ν : Measure F)) z ∂(π : Measure (E × F)))^2 ≤
      ‖f‖^2 * ‖g‖^2 / b := by
  cases h with
  | @sample Ω _ μ _ pos P X hp hx ind law uniform =>
    let _ : NeZero b := ⟨pos.ne'⟩
    let m := ∫ y, g y ∂(ν : Measure F)
    have hX (i) : AEStronglyMeasurable (fun u => g (X i u)) μ :=
      (g.continuous.measurable.comp (hx i)).aestronglyMeasurable
    have he (i) : ∫ u, g (X i u) ∂μ = m := by
      unfold m
      rw [← law i, integral_map (hx i).aemeasurable g.continuous.measurable.aestronglyMeasurable]
    have h1 := common_test hX (fun _ => Eventually.of_forall fun _ =>
      g.norm_coe_le_norm _) he (ind.comp (fun _ => ⇑g) (fun _ => g.continuous.measurable))
      (f.continuous.measurable.comp hp).aestronglyMeasurable
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    rw [uniform]
    rw [Fintype.card_fin] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    change ((Fintype.card (Fin b) : ℝ)⁻¹ * ∑ i, f (P w) * (g (X i w) - m)) =
       f (P w) * ((Fintype.card (Fin b) : ℝ)⁻¹ * ∑ i, g (X i w) - m)
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have pb : 0 < (b : ℝ) := by exact_mod_cast pos
    field_simp

end Access.Tree
#print axioms Access.Tree.draw_estimate
