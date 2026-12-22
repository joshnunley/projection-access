import Sums
import Path

/-! Exponential bounds for the pieces of the transcript: lengths of the shifts, sums of
Gaussian columns, and the projections removed from them. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma real_to_enn {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {s : Set α}
    {c : ℝ} (h : μ.real s ≤ c) : μ s ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]
  exact ENNReal.ofReal_le_ofReal h

/-- Exponential Markov bound without integrability assumptions. -/
lemma markov_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : Measurable f)
    {C s : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ ≤ ENNReal.ofReal C) :
    μ {x | s ≤ f x} ≤ ENNReal.ofReal (C * Real.exp (-s)) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (f := fun x => ENNReal.ofReal (Real.exp (f x)))
    (by fun_prop) (ENNReal.ofReal (Real.exp s))
  have h2 : {x | s ≤ f x} ⊆ {x | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (f x))} :=
    fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx)
  have h3 : ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (Real.exp s) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc μ {x | s ≤ f x} ≤ μ {x | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (f x))} :=
        measure_mono h2
    _ = ENNReal.ofReal (Real.exp (-s)) * (ENNReal.ofReal (Real.exp s) *
          μ {x | ENNReal.ofReal (Real.exp s) ≤ ENNReal.ofReal (Real.exp (f x))}) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal C := by gcongr; exact h1.trans h
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- Orthogonal directions, each a unit vector or zero. -/
structure Frame0 {ι : Type*} [Fintype ι] (b : ℕ → ι → ℝ) : Prop where
  unit : ∀ k, Unit0 (b k)
  orth : ∀ k l, l ≠ k → b l ⬝ᵥ b k = 0

lemma Unit0.le_one {v : ι → ℝ} (h : Unit0 v) : v ⬝ᵥ v ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact h.le

lemma Frame0.sq_sum {b : ℕ → ι → ℝ} (h : Frame0 b) (K : Finset ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ K, g l • b l) ⬝ᵥ (∑ l ∈ K, g l • b l) = ∑ l ∈ K, g l ^ 2 * (b l ⬝ᵥ b l) := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [dotProduct_sum, Finset.sum_eq_single l]
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  · intro m _ hm
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h.orth m l hm.symm, mul_zero]
  · exact fun h => absurd hl h

lemma Frame0.sq_sum_le {b : ℕ → ι → ℝ} (h : Frame0 b) (K : Finset ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ K, g l • b l) ⬝ᵥ (∑ l ∈ K, g l • b l) ≤ ∑ l ∈ K, g l ^ 2 := by
  rw [h.sq_sum]
  exact Finset.sum_le_sum fun l _ =>
    mul_le_of_le_one_right (sq_nonneg _) (h.unit l).le_one

/-- The projections removed from the Gaussian columns, combined with coefficients `a`. -/
noncomputable def stair (b : ℕ → ι → ℝ) (G : ℕ → ι → ℝ) (N : ℕ) (a : ℕ → ℝ) : ι → ℝ :=
  ∑ k ∈ Finset.range N, a k • ∑ l ∈ Finset.range (k + 1), (b l ⬝ᵥ G k) • b l

/-- Coordinates of the staircase along the left directions. -/
noncomputable def stairCoord (b : ℕ → ι → ℝ) (G : ℕ → ι → ℝ) (N : ℕ) (a : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, if l ≤ k then a k * (b l ⬝ᵥ G k) else 0

lemma range_ite {M : Type*} [AddCommMonoid M] {N k : ℕ} (hk : k < N) (f : ℕ → M) :
    ∑ l ∈ Finset.range (k + 1), f l = ∑ l ∈ Finset.range N, if l ≤ k then f l else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l; simp only [Finset.mem_range, Finset.mem_filter]; omega

lemma stair_eq (b G : ℕ → ι → ℝ) (N : ℕ) (a : ℕ → ℝ) :
    stair b G N a = ∑ l ∈ Finset.range N, stairCoord b G N a l • b l := by
  unfold stair stairCoord
  have h : ∀ k ∈ Finset.range N, a k • ∑ l ∈ Finset.range (k + 1), (b l ⬝ᵥ G k) • b l =
      ∑ l ∈ Finset.range N, (if l ≤ k then a k * (b l ⬝ᵥ G k) else 0) • b l := by
    intro k hk
    rw [range_ite (Finset.mem_range.1 hk), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [smul_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_smul]

lemma stair_linear (b G : ℕ → ι → ℝ) (N : ℕ) (a g : ℕ → ℝ) :
    ∑ l ∈ Finset.range N, g l * stairCoord b G N a l =
      ∑ k ∈ Finset.range N, G k ⬝ᵥ (a k • ∑ l ∈ Finset.range (k + 1), g l • b l) := by
  unfold stairCoord
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [range_ite (Finset.mem_range.1 hk), dotProduct_smul, dotProduct_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (G k)]; ring
  · simp

/-- Extend a finite vector by zero. -/
noncomputable def ext0 {N : ℕ} (g : Fin N → ℝ) (l : ℕ) : ℝ := if h : l < N then g ⟨l, h⟩ else 0

lemma sum_ext0 {N : ℕ} (g : Fin N → ℝ) (f : ℕ → ℝ → ℝ) :
    ∑ l ∈ Finset.range N, f l (ext0 g l) = ∑ l : Fin N, f l (g l) := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun l _ => by simp [ext0]

@[fun_prop] lemma measurable_ext0 {N : ℕ} (l : ℕ) :
    Measurable fun g : Fin N → ℝ => ext0 g l := by
  unfold ext0; split_ifs <;> fun_prop

/-- Exponential moment of the squared length of a vector of linear statistics. -/
lemma moment_of_linear {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {N : ℕ}
    (s : α → Fin N → ℝ) (hs : Measurable s)
    (h : ∀ g : Fin N → ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (√(2 * (1 / 4)) * (g ⬝ᵥ s x))) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 / 4 * (g ⬝ᵥ g)))) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (1 / 4 * (s x ⬝ᵥ s x))) ∂μ ≤ ENNReal.ofReal (√2 ^ N) := by
  simp_rw [linearize (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [lintegral_lintegral_swap]
  · refine (lintegral_mono h).trans ?_
    rw [lintegral_exp_dot (by norm_num)]
    norm_num
  · have : Measurable fun p : α × (Fin N → ℝ) => s p.1 := hs.comp measurable_fst
    apply Measurable.aemeasurable
    simp only [Function.uncurry_def, dotProduct]
    have h2 : ∀ i, Measurable fun p : α × (Fin N → ℝ) => s p.1 i := fun i =>
      (measurable_pi_apply i).comp this
    fun_prop

/-- Tail of the staircase for fixed coefficients. -/
lemma stair_tail (b : ℕ → (ℕ → (κ → ℝ) × (ι → ℝ)) → ι → ℝ) (hb : ∀ k, Measurable (b k))
    (had : ∀ k ξ ζ, (∀ l < k, ξ l = ζ l) → b k ξ = b k ζ) (hf : ∀ ξ, Frame0 fun k => b k ξ)
    (N : ℕ) (a : ℕ → ℝ) (ha : ∑ k ∈ Finset.range N, a k ^ 2 ≤ 1) (s : ℝ) :
    (noise ι κ) {ξ | s ≤ stair (fun k => b k ξ) (fun k => (ξ k).2) N a ⬝ᵥ
      stair (fun k => b k ξ) (fun k => (ξ k).2) N a} ≤
      ENNReal.ofReal (√2 ^ N * Real.exp (-(s / 4))) := by
  let S : (ℕ → (κ → ℝ) × (ι → ℝ)) → Fin N → ℝ := fun ξ l =>
    stairCoord (fun k => b k ξ) (fun k => (ξ k).2) N a l
  have hbi : ∀ k i, Measurable fun ξ => b k ξ i := fun k i => (measurable_pi_apply i).comp (hb k)
  have hS : Measurable S := by
    refine measurable_pi_iff.2 fun l => ?_
    simp only [S, stairCoord, dotProduct]
    refine Finset.measurable_sum _ fun k _ => ?_
    split_ifs <;> fun_prop
  have h1 := moment_of_linear (μ := noise ι κ) S hS fun g => by
    let v : ℕ → (ℕ → (κ → ℝ) × (ι → ℝ)) → ι → ℝ := fun k ξ =>
      √(2 * (1 / 4)) • a k • ∑ l ∈ Finset.range (k + 1), ext0 g l • b l ξ
    have hv : ∀ k, Measurable (v k) := fun k => by unfold v; fun_prop
    have hva : ∀ k ξ ζ, (∀ l < k, ξ l = ζ l) → v k ξ = v k ζ := by
      intro k ξ ζ h
      simp only [v]
      congr 2
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [had l ξ ζ fun m hm => h m (hm.trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))]
    have hg : ∀ k, ∑ l ∈ Finset.range (k + 1), ext0 g l ^ 2 ≤ g ⬝ᵥ g := by
      intro k
      have e : g ⬝ᵥ g = ∑ l ∈ Finset.range (max N (k + 1)), ext0 g l ^ 2 := by
        have h0 : ∑ l ∈ Finset.range (max N (k + 1)), ext0 g l ^ 2 =
            ∑ l ∈ Finset.range N, ext0 g l ^ 2 := by
          refine (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun l _ hl => ?_).symm
          have : ¬ l < N := fun h => hl (Finset.mem_range.2 h)
          simp [ext0, this]
        rw [h0, sum_ext0 g fun _ x => x ^ 2, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
        fun _ _ _ => sq_nonneg _
    have hρ : ∀ k ξ, v k ξ ⬝ᵥ v k ξ ≤ 1 / 2 * (a k ^ 2 * (g ⬝ᵥ g)) := by
      intro k ξ
      simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have h2 := ((hf ξ).sq_sum_le (Finset.range (k + 1)) (ext0 g)).trans (hg k)
      have h4 : √(2 * (1 / 4)) * √(2 * (1 / 4)) = 1 / 2 := by
        rw [Real.mul_self_sqrt (by norm_num)]; norm_num
      have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (a k))
      calc _ = √(2 * (1 / 4)) * √(2 * (1 / 4)) * (a k ^ 2 *
            ((∑ l ∈ Finset.range (k + 1), ext0 g l • b l ξ) ⬝ᵥ
              ∑ l ∈ Finset.range (k + 1), ext0 g l • b l ξ)) := by ring
        _ ≤ _ := by rw [h4]; linarith
    have h3 := lintegral_exp_predictable v hv hva hρ N
    have e : ∀ ξ, √(2 * (1 / 4)) * (g ⬝ᵥ S ξ) = ∑ k ∈ Finset.range N, (ξ k).2 ⬝ᵥ v k ξ := by
      intro ξ
      have h4 := stair_linear (fun k => b k ξ) (fun k => (ξ k).2) N a (ext0 g)
      rw [sum_ext0 g fun l x => x * stairCoord (fun k => b k ξ) (fun k => (ξ k).2) N a l] at h4
      rw [dotProduct, h4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v]
      rw [dotProduct_smul (√(2 * (1 / 4))), smul_eq_mul]
    simp_rw [e]
    refine h3.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h5 : ∑ k ∈ Finset.range N, 1 / 2 * (a k ^ 2 * (g ⬝ᵥ g)) / 2 =
        1 / 4 * ((∑ k ∈ Finset.range N, a k ^ 2) * (g ⬝ᵥ g)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h5]
    have := mul_le_mul_of_nonneg_right ha (dot_self_nonneg g)
    linarith
  have hm : Measurable fun ξ => 1 / 4 * (S ξ ⬝ᵥ S ξ) := by
    have h2 : ∀ i, Measurable fun ξ => S ξ i := fun i => (measurable_pi_apply i).comp hS
    simp only [dotProduct]; fun_prop
  refine (measure_mono fun ξ hξ => ?_).trans
    (markov_exp (s := s / 4) hm h1)
  rw [Set.mem_ofPred_eq] at hξ ⊢
  have h6 : stair (fun k => b k ξ) (fun k => (ξ k).2) N a ⬝ᵥ
      stair (fun k => b k ξ) (fun k => (ξ k).2) N a ≤ S ξ ⬝ᵥ S ξ := by
    rw [stair_eq]
    refine ((hf ξ).sq_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_range, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [sq]
  linarith

/-- Tail of the part of a new Gaussian row inside earlier directions. -/
lemma inside_tail (v : ℕ → (ℕ → (κ → ℝ) × (ι → ℝ)) → κ → ℝ) (hv : ∀ k, Measurable (v k))
    (k : ℕ) (had : ∀ l < k, ∀ ξ ζ, (∀ m < k, ξ m = ζ m) → v l ξ = v l ζ)
    (hf : ∀ ξ, Frame0 fun k => v k ξ) (s : ℝ) :
    (noise ι κ) {ξ | s ≤ ∑ l ∈ Finset.range k, (v l ξ ⬝ᵥ (ξ k).1) ^ 2} ≤
      ENNReal.ofReal (√2 ^ k * Real.exp (-(s / 4))) := by
  let S : (ℕ → (κ → ℝ) × (ι → ℝ)) → Fin k → ℝ := fun ξ l => v l ξ ⬝ᵥ (ξ k).1
  have hvi : ∀ k i, Measurable fun ξ => v k ξ i := fun k i => (measurable_pi_apply i).comp (hv k)
  have hS : Measurable S := by
    refine measurable_pi_iff.2 fun l => ?_
    simp only [S, dotProduct]
    fun_prop
  have hS2 : ∀ i, Measurable fun ξ => S ξ i := fun i => (measurable_pi_apply i).comp hS
  have h1 := moment_of_linear (μ := noise ι κ) S hS fun g => by
    rw [noise, lintegral_glue _ k (by simp only [dotProduct]; fun_prop), ← noise]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (1 / 4 * (g ⬝ᵥ g))))
      fun ξ => ?_).trans (by simp)
    let w : κ → ℝ := √(2 * (1 / 4)) • ∑ l ∈ Finset.range k, ext0 g l • v l ξ
    have e : ∀ ζ : ℕ → (κ → ℝ) × (ι → ℝ), √(2 * (1 / 4)) * (g ⬝ᵥ S (glue k (ξ, ζ))) =
        (ζ k).1 ⬝ᵥ w := by
      intro ζ
      have h2 : ∀ l : Fin k, v l (glue k (ξ, ζ)) = v l ξ := fun l =>
        had l l.2 _ _ fun m hm => glue_lt hm _
      simp only [w, S, dotProduct_smul, smul_eq_mul, dotProduct_sum, h2, glue_ge le_rfl]
      rw [sum_ext0 g fun l x => x * ((ζ k).1 ⬝ᵥ v l ξ), dotProduct]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by rw [dotProduct_comm (v l ξ)]
    simp_rw [e]
    have h3 : ∫⁻ ζ, ENNReal.ofReal (Real.exp ((ζ k).1 ⬝ᵥ w)) ∂(noise ι κ) =
        ∫⁻ z, ENNReal.ofReal (Real.exp (z ⬝ᵥ w)) ∂(gv κ) := by
      rw [← noise_fst (ι := ι) k, lintegral_map (by unfold dotProduct; fun_prop) (by fun_prop)]
    rw [h3, lintegral_exp_linear]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h4 := (hf ξ).sq_sum_le (Finset.range k) (ext0 g)
    rw [sum_ext0 g fun _ x => x ^ 2] at h4
    have h5 : g ⬝ᵥ g = ∑ l, g l ^ 2 := by
      rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num), h5]
    linarith
  have hm : Measurable fun ξ => 1 / 4 * (S ξ ⬝ᵥ S ξ) := by
    simp only [dotProduct]; fun_prop
  refine (measure_mono fun ξ hξ => ?_).trans
    (markov_exp (s := s / 4) hm h1)
  rw [Set.mem_ofPred_eq] at hξ ⊢
  have h6 : ∑ l ∈ Finset.range k, (v l ξ ⬝ᵥ (ξ k).1) ^ 2 = S ξ ⬝ᵥ S ξ := by
    rw [Finset.sum_range, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [sq]
  rw [h6] at hξ
  linarith

/-- Tail of a combination of Gaussian columns for fixed coefficients. -/
lemma column_tail (K : Finset ℕ) (a : ℕ → ℝ) (ha : ∑ k ∈ K, a k ^ 2 ≤ 1) {s : ℝ} (hs : 1 < s) :
    (noise ι κ) {ξ | s * Fintype.card ι ≤ (∑ k ∈ K, a k • (ξ k).2) ⬝ᵥ ∑ k ∈ K, a k • (ξ k).2} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι * rate s))) := by
  have hm : MeasurableSet {z : ι → ℝ | s * Fintype.card ι ≤ z ⬝ᵥ z} :=
    measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
  have h1 : (noise ι κ) {ξ | s * Fintype.card ι ≤
      (∑ k ∈ K, a k • (ξ k).2) ⬝ᵥ ∑ k ∈ K, a k • (ξ k).2} =
      ((noise ι κ).map fun ξ => ∑ k ∈ K, a k • (ξ k).2) {z | s * Fintype.card ι ≤ z ⬝ᵥ z} := by
    rw [Measure.map_apply (by fun_prop) hm]; rfl
  rw [h1, law_sum, Measure.map_apply (by fun_prop) hm]
  refine (measure_mono fun z hz => ?_).trans (real_to_enn (chi_upper hs))
  have hz' : s * Fintype.card ι ≤ (√(∑ k ∈ K, a k ^ 2) • z) ⬝ᵥ (√(∑ k ∈ K, a k ^ 2) • z) := hz
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hz'
  exact hz'.trans (mul_le_of_le_one_left (dot_self_nonneg z) ha)

lemma row_tail_upper (k : ℕ) {s : ℝ} (hs : 1 < s) :
    (noise ι κ) {ξ | s * Fintype.card κ ≤ (ξ k).1 ⬝ᵥ (ξ k).1} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card κ * rate s))) := by
  have hm : MeasurableSet {z : κ → ℝ | s * Fintype.card κ ≤ z ⬝ᵥ z} :=
    measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
  refine le_trans (le_of_eq ?_) (real_to_enn (chi_upper (ι := κ) hs))
  rw [← noise_fst (ι := ι) k, Measure.map_apply (by fun_prop) hm]; rfl

lemma row_tail_lower (k : ℕ) {s : ℝ} (h0 : 0 < s) (hs : s < 1) :
    (noise ι κ) {ξ | (ξ k).1 ⬝ᵥ (ξ k).1 ≤ s * Fintype.card κ} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card κ * rate s))) := by
  have hm : MeasurableSet {z : κ → ℝ | z ⬝ᵥ z ≤ s * Fintype.card κ} :=
    measurableSet_le (by unfold dotProduct; fun_prop) measurable_const
  refine le_trans (le_of_eq ?_) (real_to_enn (chi_lower (ι := κ) h0 hs))
  rw [← noise_fst (ι := ι) k, Measure.map_apply (by fun_prop) hm]; rfl

end Access.Exposure

#print axioms Access.Exposure.stair_tail
#print axioms Access.Exposure.inside_tail
#print axioms Access.Exposure.column_tail
