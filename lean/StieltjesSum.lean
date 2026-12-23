import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

-- Copied from the empty-bands companion, commit 454d7fe, lean/StieltjesSum.lean.

/-! Stieltjes integrals over `(0,1]` against a continuous function are limits of sums over uniform
grids. The integrand is bounded and may jump at countably many points. The value in each cell can be
taken at the left or at the right end. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Band

/-- The end of the cell of `t` in the grid with `N + 1` cells, left for `θ = 0`, right for `θ = 1`. -/
def tagOf (θ : ℝ) (N : ℕ) (t : ℝ) : ℝ := ((⌈((N : ℝ) + 1) * t⌉ : ℝ) - 1 + θ) / ((N : ℝ) + 1)

lemma tagOf_near {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (N : ℕ) (t : ℝ) :
    |tagOf θ N t - t| ≤ 1 / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 := Int.le_ceil (((N : ℝ) + 1) * t)
  have h3 := Int.ceil_lt_add_one (((N : ℝ) + 1) * t)
  have e : tagOf θ N t - t = ((⌈((N : ℝ) + 1) * t⌉ : ℝ) - 1 + θ - ((N : ℝ) + 1) * t) /
      ((N : ℝ) + 1) := by rw [tagOf]; field_simp
  rw [e, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hN.le

lemma tagOf_tendsto {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (t : ℝ) :
    Tendsto (fun N : ℕ => tagOf θ N t) atTop (𝓝 t) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [Real.dist_eq]; exact tagOf_near h0 h1 N t

lemma tagOf_cell (θ : ℝ) (N l : ℕ) {t : ℝ}
    (ht : t ∈ Ioc ((l : ℝ) / ((N : ℝ) + 1)) (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1))) :
    tagOf θ N t = ((l : ℝ) + θ) / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 := (div_lt_iff₀ hN).1 ht.1
  have h2 := (le_div_iff₀ hN).1 ht.2
  have h3 : ⌈((N : ℝ) + 1) * t⌉ = (l : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast at h2 ⊢
    constructor <;> linarith
  rw [tagOf, h3]
  push_cast
  congr 1; ring

lemma tagOf_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (N : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    tagOf θ N t ∈ Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (1 : ℤ) ≤ ⌈((N : ℝ) + 1) * t⌉ := Int.one_le_ceil_iff.2 (mul_pos hN ht.1)
  have h3 : ⌈((N : ℝ) + 1) * t⌉ ≤ (N : ℤ) + 1 := by
    refine Int.ceil_le.2 ?_
    push_cast
    nlinarith [ht.2]
  have h2' : (1 : ℝ) ≤ (⌈((N : ℝ) + 1) * t⌉ : ℝ) := by exact_mod_cast h2
  have h3' : (⌈((N : ℝ) + 1) * t⌉ : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h3
  exact ⟨div_nonneg (by linarith) hN.le, (div_le_one hN).2 (by linarith)⟩

/-- **Sums over uniform grids converge to the Stieltjes integral.** -/
theorem stieltjes_lim {f : StieltjesFunction ℝ} (hf : Continuous f) {g : ℝ → ℝ} {C : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C) (hc : {t | ¬ ContinuousAt g t}.Countable) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun N : ℕ => ∑ l ∈ Finset.range (N + 1), g (((l : ℝ) + θ) / ((N : ℝ) + 1)) *
      (f (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - f ((l : ℝ) / ((N : ℝ) + 1)))) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, g t ∂f.measure)) := by
  have hatom : NullSingletonClass f.measure := ⟨fun a => by
    have h2 : Function.leftLim f a = f a :=
      leftLim_eq_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [StieltjesFunction.measure_singleton, h2, sub_self, ENNReal.ofReal_zero]⟩
  have hfin : IsFiniteMeasure (f.measure.restrict (Ioc 0 1)) := ⟨by
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hmeas : ∀ N, Measurable fun t => g (tagOf θ N t) := fun N => by
    have h2 : Measurable fun t : ℝ => ⌈((N : ℝ) + 1) * t⌉ :=
      Int.measurable_ceil.comp (measurable_const_mul _)
    exact (measurable_from_top (f := fun z : ℤ => g (((z : ℝ) - 1 + θ) / ((N : ℝ) + 1)))).comp h2
  -- the sums are the integrals of step functions
  have hstep : ∀ N : ℕ, ∫ t in Ioc (0 : ℝ) 1, g (tagOf θ N t) ∂f.measure =
      ∑ l ∈ Finset.range (N + 1), g (((l : ℝ) + θ) / ((N : ℝ) + 1)) *
        (f (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - f ((l : ℝ) / ((N : ℝ) + 1))) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let a : ℕ → ℝ := fun l => (l : ℝ) / ((N : ℝ) + 1)
    have ha : ∀ l : ℕ, a l ≤ a (l + 1) := fun l =>
      div_le_div_of_nonneg_right (by push_cast; linarith) hN.le
    have hcell : ∀ l : ℕ, EqOn (fun t => g (tagOf θ N t)) (fun _ => g (((l : ℝ) + θ) / ((N : ℝ) + 1)))
        (Ioc (a l) (a (l + 1))) := fun l t ht => congrArg g (tagOf_cell θ N l ht)
    have hfin' : ∀ l : ℕ, f.measure (Ioc (a l) (a (l + 1))) ≠ ⊤ := fun l => by
      rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
    have h2 : ∀ l < N + 1, IntervalIntegrable (fun t => g (tagOf θ N t)) f.measure (a l)
        (a (l + 1)) := fun l _ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha l)]
      exact (integrableOn_const (hfin' l)).congr_fun (hcell l).symm measurableSet_Ioc
    have h3 := intervalIntegral.sum_integral_adjacent_intervals h2
    have e0 : a 0 = 0 := by simp [a]
    have e1 : a (N + 1) = 1 := by simp only [a]; push_cast; exact div_self hN.ne'
    rw [e0, e1, intervalIntegral.integral_of_le zero_le_one] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_of_le (ha l), setIntegral_congr_fun measurableSet_Ioc (hcell l),
      setIntegral_const, Measure.real, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono (ha l))), smul_eq_mul, mul_comm]
  simp_rw [← hstep]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun N => (hmeas N).aestronglyMeasurable) (integrable_const _) (fun N => ?_) ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    rw [Real.norm_eq_abs]; exact hb _ (tagOf_mem h0 h1 N ht)
  · have h2 : ∀ᵐ t ∂f.measure, ContinuousAt g t := by
      have h3 : f.measure {t | ¬ ContinuousAt g t} = 0 := hc.measure_zero _
      exact h3
    refine (ae_restrict_of_ae h2).mono fun t ht => ?_
    exact ht.tendsto.comp (tagOf_tendsto h0 h1 t)

end Band

#print axioms Band.stieltjes_lim
