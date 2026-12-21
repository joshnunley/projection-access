import Branch

/-! Conditional freshness in the iterated weak limit. The sample spaces
and the posterior records in Draw may vary with both indices. -/

noncomputable section
namespace Access.Tree
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction Topology
variable {E F : Type} [MetricSpace E] [MetricSpace F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {ν : ProbabilityMeasure F} {π : ProbabilityMeasure (E × F)}
    {k : ℕ → ℕ} {panels : ℕ → ℕ → ProbabilityMeasure (E × F)}
    {middle : ℕ → ProbabilityMeasure (E × F)}

theorem vanishing
    (draw : ∀ i j, Draw (k i) ν (panels i j))
    (hin : ∀ i, Tendsto (panels i) atTop (𝓝 (middle i)))
    (hout : Tendsto middle atTop (𝓝 π)) (hk : Tendsto k atTop atTop)
    (f : E →ᵇ ℝ) (g : F →ᵇ ℝ) :
    (∫ z, discrepancy f g (∫ y, g y ∂(ν : Measure F)) z ∂(π : Measure (E × F))) = 0 := by
  let test := discrepancy f g (∫ y, g y ∂(ν : Measure F))
  have aux (i) : (∫ z, test z ∂(middle i : Measure (E × F)))^2 ≤
      ‖f‖^2 * ‖g‖^2 / k i := by
    apply le_of_tendsto
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hin i) test).pow 2)
    exact Eventually.of_forall fun j => draw_estimate (draw i j) f g
  have h : (∫ z, test z ∂(π : Measure (E × F)))^2 ≤ 0 :=
    le_of_tendsto_of_tendsto
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hout test).pow 2)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk))
      (Eventually.of_forall aux)
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

theorem factor
    (draw : ∀ i j, Draw (k i) ν (panels i j))
    (hin : ∀ i, Tendsto (panels i) atTop (𝓝 (middle i)))
    (hout : Tendsto middle atTop (𝓝 π)) (hk : Tendsto k atTop atTop)
    (f : E →ᵇ ℝ) (g : F →ᵇ ℝ) :
    (∫ z, f z.1 * g z.2 ∂(π : Measure (E × F))) =
      (∫ z, f z.1 ∂(π : Measure (E × F))) * ∫ y, g y ∂(ν : Measure F) := by
  have h := vanishing draw hin hout hk f g
  let p := (π : Measure (E × F))
  let m := ∫ y, g y ∂(ν : Measure F)
  let u : E × F →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
  let v : E × F →ᵇ ℝ := g.compContinuous ⟨Prod.snd, continuous_snd⟩
  change (∫ z, u z * (v z - m) ∂p) = 0 at h
  simp only [mul_sub] at h
  rw [integral_sub (show Integrable (fun z => u z * v z) p from (u*v).integrable p)
    ((u.integrable p).mul_const m), integral_mul_const, sub_eq_zero] at h
  exact h

theorem fresh
    (draw : ∀ i j, Draw (k i) ν (panels i j))
    (hin : ∀ i, Tendsto (panels i) atTop (𝓝 (middle i)))
    (hout : Tendsto middle atTop (𝓝 π)) (hk : Tendsto k atTop atTop) :
    let p := (π : Measure (E × F))
    p.map Prod.snd = (ν : Measure F) ∧ IndepFun Prod.fst Prod.snd p := by
  let p := (π : Measure (E × F))
  have h (g : F →ᵇ ℝ) : (∫ z, g z.2 ∂p) = ∫ y, g y ∂(ν : Measure F) := by
    simpa [p] using factor draw hin hout hk (BoundedContinuousFunction.const E 1) g
  constructor
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map measurable_snd.aemeasurable
        g.continuous.measurable.aestronglyMeasurable]
    exact h g
  · apply indepFun_of_bcf measurable_fst.aemeasurable measurable_snd.aemeasurable
    intro f g
    exact (factor draw hin hout hk f g).trans (congrArg _ (h g).symm)

end Access.Tree
#print axioms Access.Tree.vanishing
#print axioms Access.Tree.factor
#print axioms Access.Tree.fresh
