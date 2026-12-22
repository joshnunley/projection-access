import Tail
import Run

/-! Independence of earlier and later noise, and Gaussian sums with predictable coefficients. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Exposure

section glue
variable {α : Type*} [MeasurableSpace α]

/-- Use the first sequence before time `p` and the second one from then on. -/
def glue (p : ℕ) (z : (ℕ → α) × (ℕ → α)) : ℕ → α := fun l => if l < p then z.1 l else z.2 l

@[fun_prop] lemma measurable_glue (p : ℕ) : Measurable (glue p : (ℕ → α) × (ℕ → α) → ℕ → α) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold glue
  split_ifs <;> fun_prop

lemma glue_lt {p l : ℕ} (h : l < p) (z : (ℕ → α) × (ℕ → α)) : glue p z l = z.1 l := if_pos h
lemma glue_ge {p l : ℕ} (h : p ≤ l) (z : (ℕ → α) × (ℕ → α)) : glue p z l = z.2 l :=
  if_neg (not_lt.2 h)

/-- An independent sequence can be renewed from any fixed time on. -/
lemma glue_law (μ : Measure α) [IsProbabilityMeasure μ] (p : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)).map (glue p) =
      Measure.infinitePi fun _ : ℕ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_glue p) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have h : glue p ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.filter (· < p) : Finset ℕ) : Set ℕ) t ×ˢ
        Set.pi ((s.filter (¬ · < p) : Finset ℕ) : Set ℕ) t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [glue, hi.2] using h i hi.1,
        fun i hi => by simpa [glue, hi.2] using h i hi.1⟩
    · intro h i hi
      by_cases hp : i < p
      · simpa [glue, hp] using h.1 i ⟨hi, hp⟩
      · simpa [glue, hp] using h.2 i ⟨hi, hp⟩
  rw [h, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i,
    Measure.infinitePi_pi _ fun i _ => ht i, Finset.prod_filter_mul_prod_filter_not]

/-- The one-step form with an arbitrary nonnegative integrand. -/
lemma lintegral_glue (μ : Measure α) [IsProbabilityMeasure μ] (p : ℕ) {f : (ℕ → α) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ξ, f ξ ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫⁻ ξ, ∫⁻ ζ, f (glue p (ξ, ζ)) ∂(Measure.infinitePi fun _ : ℕ => μ)
        ∂(Measure.infinitePi fun _ : ℕ => μ) := by
  conv_lhs => rw [← glue_law μ p]
  rw [lintegral_map hf (measurable_glue p), lintegral_prod _ (by fun_prop)]

/-- Bound the probability of an event uniformly in the past. -/
lemma measure_glue_le (μ : Measure α) [IsProbabilityMeasure μ] (p : ℕ) {s : Set (ℕ → α)}
    (hs : MeasurableSet s) {c : ℝ≥0∞}
    (h : ∀ ξ, (Measure.infinitePi fun _ : ℕ => μ) {ζ | glue p (ξ, ζ) ∈ s} ≤ c) :
    (Measure.infinitePi fun _ : ℕ => μ) s ≤ c := by
  conv_lhs => rw [← glue_law μ p]
  rw [Measure.map_apply (measurable_glue p) hs, Measure.prod_apply (measurable_glue p hs)]
  refine (lintegral_mono fun ξ => h ξ).trans ?_
  simp

end glue

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma lintegral_exp_linear (a : ι → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (z ⬝ᵥ a)) ∂(gv ι) = ENNReal.ofReal (Real.exp (a ⬝ᵥ a / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_linear a)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_linear]

lemma lintegral_exp_dot {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * (z ⬝ᵥ z))) ∂(gv ι) =
      ENNReal.ofReal (√(1 / (1 - 2 * t)) ^ Fintype.card ι) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_dot ht)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_dot ht]

lemma noise_snd (k : ℕ) : (noise ι κ).map (fun ξ => (ξ k).2) = gv ι := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => (gv κ).prod (gv ι)) k
  have h2 : (fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) => (ξ k).2) = Prod.snd ∘ fun ξ => ξ k := rfl
  rw [h2, ← Measure.map_map measurable_snd (measurable_pi_apply k), noise, h]
  exact (measurePreserving_snd (μ := gv κ) (ν := gv ι)).map_eq

lemma noise_fst (k : ℕ) : (noise ι κ).map (fun ξ => (ξ k).1) = gv κ := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => (gv κ).prod (gv ι)) k
  have h2 : (fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) => (ξ k).1) = Prod.fst ∘ fun ξ => ξ k := rfl
  rw [h2, ← Measure.map_map measurable_fst (measurable_pi_apply k), noise, h]
  exact (measurePreserving_fst (μ := gv κ) (ν := gv ι)).map_eq

/-- Exponential moment of a Gaussian sum with predictable coefficients. -/
lemma lintegral_exp_predictable (v : ℕ → (ℕ → (κ → ℝ) × (ι → ℝ)) → ι → ℝ)
    (hv : ∀ k, Measurable (v k))
    (had : ∀ k ξ ζ, (∀ l < k, ξ l = ζ l) → v k ξ = v k ζ)
    {ρ : ℕ → ℝ} (hρ : ∀ k ξ, v k ξ ⬝ᵥ v k ξ ≤ ρ k) (N : ℕ) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (ξ k).2 ⬝ᵥ v k ξ)) ∂(noise ι κ) ≤
      ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, ρ k / 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm : Measurable fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) =>
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (N + 1), (ξ k).2 ⬝ᵥ v k ξ)) := by
      have := hv
      unfold dotProduct
      fun_prop
    rw [noise, lintegral_glue _ N hm, ← noise]
    have hin : ∀ ξ : ℕ → (κ → ℝ) × (ι → ℝ), ∫⁻ ζ, ENNReal.ofReal (Real.exp
        (∑ k ∈ Finset.range (N + 1), (glue N (ξ, ζ) k).2 ⬝ᵥ v k (glue N (ξ, ζ)))) ∂(noise ι κ) ≤
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (ξ k).2 ⬝ᵥ v k ξ)) *
          ENNReal.ofReal (Real.exp (ρ N / 2)) := by
      intro ξ
      have e : ∀ ζ : ℕ → (κ → ℝ) × (ι → ℝ), ENNReal.ofReal (Real.exp
          (∑ k ∈ Finset.range (N + 1), (glue N (ξ, ζ) k).2 ⬝ᵥ v k (glue N (ξ, ζ)))) =
          ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (ξ k).2 ⬝ᵥ v k ξ)) *
            ENNReal.ofReal (Real.exp ((ζ N).2 ⬝ᵥ v N ξ)) := by
        intro ζ
        have a1 : ∀ k ≤ N, v k (glue N (ξ, ζ)) = v k ξ := fun k hk =>
          had k _ _ fun l hl => glue_lt (hl.trans_le hk) _
        rw [Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          a1 N le_rfl, glue_ge le_rfl]
        congr 3
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_range.1 hk
        rw [a1 k hk.le, glue_lt hk]
      simp_rw [e]
      rw [lintegral_const_mul _ (by unfold dotProduct; fun_prop)]
      gcongr
      have h1 : ∫⁻ ζ, ENNReal.ofReal (Real.exp ((ζ N).2 ⬝ᵥ v N ξ)) ∂(noise ι κ) =
          ∫⁻ z, ENNReal.ofReal (Real.exp (z ⬝ᵥ v N ξ)) ∂(gv ι) := by
        rw [← noise_snd (κ := κ) N, lintegral_map (by unfold dotProduct; fun_prop) (by fun_prop)]
      rw [h1, lintegral_exp_linear]
      gcongr
      exact hρ N ξ
    refine (lintegral_mono hin).trans ?_
    have hm2 : Measurable fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) =>
        ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range N, (ξ k).2 ⬝ᵥ v k ξ)) := by
      have := hv
      unfold dotProduct
      fun_prop
    rw [lintegral_mul_const _ hm2, Finset.sum_range_succ, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr

/-- Quadratic exponential moments from linear ones, by an auxiliary Gaussian vector. -/
lemma linearize {t : ℝ} (ht : 0 ≤ t) (s : ι → ℝ) :
    ENNReal.ofReal (Real.exp (t * (s ⬝ᵥ s))) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (√(2 * t) * (g ⬝ᵥ s))) ∂(gv ι) := by
  have h := lintegral_exp_linear (√(2 * t) • s)
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  rw [h, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  congr 2
  ring

end Access.Exposure

#print axioms Access.Exposure.glue_law
#print axioms Access.Exposure.lintegral_exp_predictable
#print axioms Access.Exposure.linearize
