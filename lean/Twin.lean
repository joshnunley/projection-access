import Cells

/-! A law that shares its tests and its second moments with a family of row laws passing all the
tests is near the region. This is the form in which second moment that escapes in a weak limit
enters the argument for stable rules: the row laws average over all leaves of a tree, and the law
compared with them is that of a single violating fit. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

variable {r : ℕ}

/-! ### Gluing -/

section glue
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z]

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- Attach to a point `x` a second point drawn from the kernel at `f x`. -/
lemma glue_map (ρ : Measure X) [SFinite ρ] (κ : Kernel Y Z) [IsMarkovKernel κ] {f : X → Y}
    (hf : Measurable f) :
    (ρ.compProd (κ.comap f hf)).map (fun p => (f p.1, p.2)) = (ρ.map f).compProd κ := by
  have hm : Measurable fun p : X × Z => (f p.1, p.2) := (hf.comp measurable_fst).prodMk
    measurable_snd
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

end glue

@[fun_prop] lemma continuous_incr {J : ℕ} : Continuous (incr : Rows r J → Fin r → ℝ) := by
  unfold incr; fun_prop

@[fun_prop] lemma continuous_disp {J : ℕ} : Continuous (disp : Rows r J → Fin r → ℝ) := by
  unfold disp; fun_prop

@[fun_prop] lemma continuous_out {J : ℕ} (u : ℝ) : Continuous (out u : Rows r J → Fin r → ℝ) := by
  unfold out; fun_prop

/-! ### Truncation -/

/-- The value of `s` cut off at `L`. -/
def clip (L s : ℝ) : ℝ := max (-L) (min s L)

lemma continuous_clip (L : ℝ) : Continuous (clip L) := by unfold clip; fun_prop

lemma abs_clip_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) : |clip L s| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clip_cases {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    |s| ≤ L ∧ clip L s = s ∨ L < s ∧ clip L s = L ∨ s < -L ∧ clip L s = -L := by
  unfold clip
  rcases le_or_gt |s| L with h | h
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    exact Or.inl ⟨h, by rw [min_eq_left h2, max_eq_right h1]⟩
  · rcases lt_abs.1 h with h' | h'
    · exact Or.inr (Or.inl ⟨h', by rw [min_eq_right h'.le, max_eq_right (by linarith)]⟩)
    · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]

lemma abs_clip_le_abs {L : ℝ} (hL : 0 ≤ L) (s : ℝ) : |clip L s| ≤ |s| := by
  rcases clip_cases hL s with ⟨-, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h]
  · rw [abs_of_nonneg hL]; exact h1.le.trans (le_abs_self s)
  · rw [abs_neg, abs_of_nonneg hL]; exact le_trans (by linarith) (neg_le_abs s)

lemma sq_sub_clip_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    (s - clip L s) ^ 2 ≤ s ^ 2 - clip L s ^ 2 := by
  rcases clip_cases hL s with ⟨-, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h]
  · simp
  · nlinarith
  · nlinarith

lemma abs_sub_clip_le {M : ℝ} (hM : 0 < M) (s : ℝ) : |s - clip M s| ≤ s ^ 2 / (4 * M) := by
  rw [le_div_iff₀ (by positivity)]
  rcases clip_cases hM.le s with ⟨-, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h]
  · simp [sq_nonneg]
  · rw [abs_of_pos (by linarith)]; nlinarith [sq_nonneg (s - 2 * M)]
  · rw [abs_of_neg (by linarith)]; nlinarith [sq_nonneg (s + 2 * M)]

section cauchy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Cauchy–Schwarz inequality for integrals. -/
lemma integral_abs_prod_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have e : ∀ h : Ω → ℝ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = √(∫ x, h x ^ 2 ∂μ) := by
    intro h
    rw [Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by
      show ‖h x‖ ^ (2 : ℝ) = h x ^ 2
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  rw [e, e] at h
  simpa only [Real.norm_eq_abs, abs_mul] using h

/-- A product differs little from the product of the cut off factors. -/
lemma product_clip [IsProbabilityMeasure μ] {q z : Ω → ℝ} (hq : MemLp q 2 μ) (hz : MemLp z 2 μ)
    {C L M : ℝ} (hC : ∫ x, q x ^ 2 ∂μ ≤ C) (hL : 0 ≤ L) (hM : 0 < M) :
    |∫ x, q x * z x ∂μ - ∫ x, clip M (q x) * clip L (z x) ∂μ| ≤
      √C * √(∫ x, z x ^ 2 ∂μ - ∫ x, clip L (z x) ^ 2 ∂μ) + L * C / (4 * M) := by
  have hcz : MemLp (fun x => clip L (z x)) 2 μ :=
    MemLp.of_bound ((continuous_clip L).comp_aestronglyMeasurable hz.1) L
      (Eventually.of_forall fun x => by simpa using abs_clip_le hL _)
  have hcq : MemLp (fun x => clip M (q x)) 2 μ :=
    MemLp.of_bound ((continuous_clip M).comp_aestronglyMeasurable hq.1) M
      (Eventually.of_forall fun x => by simpa using abs_clip_le hM.le _)
  have hd : MemLp (fun x => z x - clip L (z x)) 2 μ := hz.sub hcz
  have i1 : Integrable (fun x => q x * z x) μ := hq.integrable_mul hz
  have i2 : Integrable (fun x => clip M (q x) * clip L (z x)) μ := hcq.integrable_mul hcz
  have i3 : Integrable (fun x => |q x * (z x - clip L (z x))|) μ := (hq.integrable_mul hd).abs
  have i4 : Integrable (fun x => L * (q x ^ 2 / (4 * M))) μ :=
    (hq.integrable_sq.div_const _).const_mul _
  have h1 : ∀ x, |q x * z x - clip M (q x) * clip L (z x)| ≤
      |q x * (z x - clip L (z x))| + L * (q x ^ 2 / (4 * M)) := by
    intro x
    have e : q x * z x - clip M (q x) * clip L (z x) =
        q x * (z x - clip L (z x)) + (q x - clip M (q x)) * clip L (z x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (abs_clip_le hL _) (abs_sub_clip_le hM _) (abs_nonneg _) hL
  rw [← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (i1.sub i2).abs (i3.add i4) h1).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i3 i4, integral_const_mul, integral_div]
  refine add_le_add ?_ ?_
  · refine (integral_abs_prod_le hq hd).trans (mul_le_mul (Real.sqrt_le_sqrt hC)
      (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← integral_sub hz.integrable_sq hcz.integrable_sq]
    exact integral_mono hd.integrable_sq (hz.integrable_sq.sub hcz.integrable_sq)
      fun x => sq_sub_clip_le hL _
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC (by positivity)) hL

end cauchy

/-- Cross moments converge when one factor has convergent second moment and the other a bounded
one. -/
lemma cross_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {α : Type*} {l : Filter α} {κ : α → ProbabilityMeasure E} {ρ : ProbabilityMeasure E}
    (h : Tendsto κ l (𝓝 ρ)) {q z : E → ℝ} (hq : Continuous q) (hz : Continuous z)
    (hqk : ∀ k, MemLp q 2 (κ k : Measure E)) (hzk : ∀ k, MemLp z 2 (κ k : Measure E))
    (hqρ : MemLp q 2 (ρ : Measure E)) (hzρ : MemLp z 2 (ρ : Measure E)) {C : ℝ}
    (hCk : ∀ k, ∫ x, q x ^ 2 ∂(κ k : Measure E) ≤ C) (hCρ : ∫ x, q x ^ 2 ∂(ρ : Measure E) ≤ C)
    (hz2 : Tendsto (fun k => ∫ x, z x ^ 2 ∂(κ k : Measure E)) l
      (𝓝 (∫ x, z x ^ 2 ∂(ρ : Measure E)))) :
    Tendsto (fun k => ∫ x, q x * z x ∂(κ k : Measure E)) l
      (𝓝 (∫ x, q x * z x ∂(ρ : Measure E))) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans hCρ
  have hbc : ∀ {f : E → ℝ}, Continuous f → ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      Tendsto (fun k => ∫ x, f x ∂(κ k : Measure E)) l (𝓝 (∫ x, f x ∂(ρ : Measure E))) := by
    intro f hf B hB
    let F : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf B
      fun x => by simpa using hB x
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h F
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  -- the level for the second factor
  set δ₁ := (δ / (8 * (√C + 1))) ^ 2 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hdom : Tendsto (fun N : ℕ => ∫ x, clip N (z x) ^ 2 ∂(ρ : Measure E)) atTop
      (𝓝 (∫ x, z x ^ 2 ∂(ρ : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => z x ^ 2)
      (fun N => (((continuous_clip _).comp hz).pow 2).aestronglyMeasurable) hzρ.integrable_sq
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (z x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_abs (Nat.cast_nonneg N) _) 2
    · obtain ⟨N0, hN0⟩ := exists_nat_ge |z x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N0] with N hN
      have h1 : |z x| ≤ (N : ℝ) := hN0.trans (by exact_mod_cast hN)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      rw [clip, min_eq_left h3, max_eq_right h2]
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 hdom δ₁ hδ₁0).exists
  rw [Real.dist_eq] at hN
  obtain ⟨L, hLdef⟩ : ∃ z : ℝ, z = (N : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at hN
  have hL : 0 ≤ L := hLdef ▸ Nat.cast_nonneg N
  have hρtail : ∫ x, z x ^ 2 ∂(ρ : Measure E) - ∫ x, clip L (z x) ^ 2 ∂(ρ : Measure E) < δ₁ := by
    have := (abs_lt.1 hN).1; linarith
  set M := L * C / δ + L * C + 1 with hMdef
  have hM : 0 < M := by positivity
  have hMsmall : L * C / (4 * M) ≤ δ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : L * C / δ ≤ M := by rw [hMdef]; linarith [mul_nonneg hL hC0]
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hb1 : ∀ x, |clip M (q x) * clip L (z x)| ≤ M * L := fun x => by
    rw [abs_mul]
    exact mul_le_mul (abs_clip_le hM.le _) (abs_clip_le hL _) (abs_nonneg _) hM.le
  have c1 : Continuous fun x => clip M (q x) * clip L (z x) :=
    ((continuous_clip M).comp hq).mul ((continuous_clip L).comp hz)
  have c2 : Continuous fun x => clip L (z x) ^ 2 := ((continuous_clip L).comp hz).pow 2
  have t1 := hbc c1 (M * L) hb1
  have t2 := hbc c2 (L ^ 2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le hL _) 2
  have htail : ∀ᶠ k in l, ∫ x, z x ^ 2 ∂(κ k : Measure E) -
      ∫ x, clip L (z x) ^ 2 ∂(κ k : Measure E) < δ₁ :=
    (hz2.sub t2).eventually_lt_const hρtail
  have hsmall : ∀ a : ℝ, a < δ₁ → √C * √a ≤ δ / 8 := by
    intro a ha
    have h1 : √a ≤ δ / (8 * (√C + 1)) := by
      rw [Real.sqrt_le_left (by positivity)]; exact ha.le
    refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg C]
  filter_upwards [htail, Metric.tendsto_nhds.1 t1 (δ / 4) (by positivity)] with k k1 k2
  rw [Real.dist_eq] at k2 ⊢
  have e1 := (product_clip (hqk k) (hzk k) (hCk k) hL hM).trans
    (add_le_add (hsmall _ k1) hMsmall)
  have e2 := (product_clip hqρ hzρ hCρ hL hM).trans (add_le_add (hsmall _ hρtail) hMsmall)
  have k2' : |∫ x, clip M (q x) * clip L (z x) ∂(κ k : Measure E) -
      ∫ x, clip M (q x) * clip L (z x) ∂(ρ : Measure E)| < δ / 4 := k2
  rw [abs_lt] at k2' ⊢
  rw [abs_le] at e1 e2
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, k2'.1, k2'.2]

/-! ### Quadratic forms -/

/-- The matrix of a pair of coordinates tends to zero if all the forms it makes do. -/
lemma entries_small {α : Type*} {l : Filter α} (E : α → Fin r → Fin r → ℝ)
    (h : ∀ i j, Tendsto (fun k => E k i j) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in l, ∀ a : Fin r → ℝ, ∑ i, ∑ j, a i * a j * E k i j ≤ δ * (a ⬝ᵥ a) := by
  have h1 : ∀ᶠ k in l, ∀ i j, |Matrix.of (E k) i j - (0 : Matrix (Fin r) (Fin r) ℝ) i j| ≤
      δ / (r + 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    filter_upwards [Metric.tendsto_nhds.1 (h i j) (δ / (r + 1)) (by positivity)] with k hk
    rw [Real.dist_eq, sub_zero] at hk
    simpa using hk.le
  filter_upwards [h1] with k hk a
  have h2 := quad_close hk a
  rw [zero_mulVec, dotProduct_zero, sub_zero] at h2
  have e : a ⬝ᵥ Matrix.of (E k) *ᵥ a = ∑ i, ∑ j, a i * a j * E k i j := by
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← e]
  refine (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (dot_nonneg' a)))
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The second moment of a form, entry by entry. -/
lemma integral_form {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → Fin r → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ X x) * (a ⬝ᵥ Y x) ∂μ = ∑ i, ∑ j, a i * a j * ∫ x, X x i * Y x j ∂μ := by
  have hi : ∀ i j, Integrable (fun x => X x i * Y x j) μ := fun i j =>
    (memLp_pi_iff.1 hX i).integrable_mul (memLp_pi_iff.1 hY j)
  have e : ∀ x, (a ⬝ᵥ X x) * (a ⬝ᵥ Y x) = ∑ i, ∑ j, a i * a j * (X x i * Y x j) := by
    intro x
    simp only [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma memLp_form {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin r → ℝ}
    (hX : MemLp X 2 μ) (a : Fin r → ℝ) : MemLp (fun x => a ⬝ᵥ X x) 2 μ := by
  unfold dotProduct
  exact memLp_finsetSum _ fun i _ => (memLp_pi_iff.1 hX i).const_mul (a i)

/-- A product of coordinates through squares of forms. -/
lemma pair_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin r → ℝ}
    (hX : MemLp X 2 μ) (i j : Fin r) : ∫ x, X x i * X x j ∂μ =
      (∫ x, ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ X x) ^ 2 ∂μ -
        ∫ x, (Pi.single i 1 ⬝ᵥ X x) ^ 2 ∂μ - ∫ x, (Pi.single j 1 ⬝ᵥ X x) ^ 2 ∂μ) / 2 := by
  have i1 := (memLp_form hX (Pi.single i 1 + Pi.single j 1)).integrable_sq
  have i2 := (memLp_form hX (Pi.single i 1)).integrable_sq
  have i3 := (memLp_form hX (Pi.single j 1)).integrable_sq
  have e : ∀ x, X x i * X x j = (((Pi.single i 1 + Pi.single j 1) ⬝ᵥ X x) ^ 2 -
      (Pi.single i 1 ⬝ᵥ X x) ^ 2 - (Pi.single j 1 ⬝ᵥ X x) ^ 2) / 2 := by
    intro x
    simp only [add_dotProduct, single_one_dotProduct]
    ring
  have i4 : Integrable (fun x => ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ X x) ^ 2 -
      (Pi.single i 1 ⬝ᵥ X x) ^ 2) μ := i1.sub i2
  rw [integral_congr_ae (Eventually.of_forall e), integral_div, integral_sub i4 i3,
    integral_sub i1 i2]

/-- Moments of pairs of coordinates from moments of squares of forms. -/
lemma pair_of_forms {α : Type*} {l : Filter α} {Ω : α → Type*} [∀ k, MeasurableSpace (Ω k)]
    {Ω' : α → Type*} [∀ k, MeasurableSpace (Ω' k)] (μ : ∀ k, Measure (Ω k))
    (μ' : ∀ k, Measure (Ω' k)) (X : ∀ k, Ω k → Fin r → ℝ) (Y : ∀ k, Ω' k → Fin r → ℝ)
    (hX : ∀ k, MemLp (X k) 2 (μ k)) (hY : ∀ k, MemLp (Y k) 2 (μ' k))
    (h : ∀ a : Fin r → ℝ, Tendsto (fun k => ∫ x, (a ⬝ᵥ X k x) ^ 2 ∂(μ k) -
      ∫ y, (a ⬝ᵥ Y k y) ^ 2 ∂(μ' k)) l (𝓝 0)) (i j : Fin r) :
    Tendsto (fun k => ∫ x, X k x i * X k x j ∂(μ k) - ∫ y, Y k y i * Y k y j ∂(μ' k)) l
      (𝓝 0) := by
  have h1 := (((h (Pi.single i 1 + Pi.single j 1)).sub (h (Pi.single i 1))).sub
    (h (Pi.single j 1))).div_const 2
  simp only [sub_zero, zero_div] at h1
  refine h1.congr fun k => ?_
  rw [pair_eq (hX k), pair_eq (hY k)]
  ring

lemma memLp_out {m : ℕ} {κ : Measure (Rows r (m + 1))} (h : MemLp (fun x => x) 2 κ) (u : ℝ) :
    MemLp (out u) 2 κ := (memLp_incr h).add ((memLp_disp h).const_smul u)

lemma norm_out_le {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (x : Rows r (m + 1)) :
    ‖out u x‖ ≤ (m + 1) * (1 + u) * ‖x‖ := by
  have h1 : ‖incr x‖ ≤ (m + 1) * ‖x‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      (norm_le_pi_norm x.1 j).trans (norm_fst_le x)).trans_eq ?_)
    simp
  have h2 : ‖disp x‖ ≤ (m + 1) * ‖x‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      (norm_le_pi_norm x.2 j).trans (norm_snd_le x)).trans_eq ?_)
    simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hu]
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hu)).trans_eq (by ring)

/-- The adjustment of the last mark which makes the output equal to `y`. -/
noncomputable def adjust (m : ℕ) (u : ℝ) (p : Rows r (m + 1) × (Fin r → ℝ)) : Rows r (m + 1) :=
  (p.1.1, p.1.2 + Pi.single (Fin.last m) (u⁻¹ • (p.2 - out u p.1)))

section adjust
variable {m : ℕ} {u : ℝ}

@[fun_prop] lemma measurable_adjust : Measurable (adjust (r := r) m u) := by
  unfold adjust out
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => ?_)
  simp only [Pi.add_apply]
  refine ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).add ?_
  by_cases hj : j = Fin.last m
  · subst hj
    simp only [Pi.single_eq_same]
    unfold incr disp
    fun_prop
  · simp only [Pi.single_eq_of_ne hj]
    exact measurable_const

lemma incr_adjust (p : Rows r (m + 1) × (Fin r → ℝ)) : incr (adjust m u p) = incr p.1 := rfl

lemma disp_adjust (p : Rows r (m + 1) × (Fin r → ℝ)) :
    disp (adjust m u p) = disp p.1 + u⁻¹ • (p.2 - out u p.1) := by
  simp only [disp, adjust, Pi.add_apply, Finset.sum_add_distrib]
  rw [Finset.sum_pi_single']
  simp

lemma out_adjust (hu : u ≠ 0) (p : Rows r (m + 1) × (Fin r → ℝ)) : out u (adjust m u p) = p.2 := by
  change incr (adjust m u p) + u • disp (adjust m u p) = p.2
  rw [incr_adjust, disp_adjust, smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul, out]
  abel

lemma dist_adjust (hu : 0 < u) (p : Rows r (m + 1) × (Fin r → ℝ)) :
    dist (adjust m u p) p.1 = u⁻¹ * dist p.2 (out u p.1) := by
  have h1 : adjust m u p - p.1 = (0, Pi.single (Fin.last m) (u⁻¹ • (p.2 - out u p.1))) := by
    refine Prod.ext (sub_self _) ?_
    exact add_sub_cancel_left _ _
  rw [dist_eq_norm, h1, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Pi.norm_single,
    norm_smul, norm_inv, Real.norm_of_nonneg hu.le, dist_eq_norm]

end adjust

/-- **Comparison with a single law.** Suppose a law `ν` has nearly the same trigonometric tests
and second moments as the output of a row law which passes all the finite tests. Then `ν` is near
the region, although its second moment may sit on rare rows. -/
theorem cells_near_two (r : ℕ) {u : ℝ} (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∀ (m : ℕ) (K : ℝ), ∃ τ₀ > 0, ∀ τ, 0 < τ → τ ≤ τ₀ →
      ∀ (κ : Measure (Rows r (m + 1))) (ν : Measure (Fin r → ℝ)) S,
      Cell r m 0 e u K τ κ (κ.map (out u)) S → IsProbabilityMeasure ν → MemLp (fun y => y) 2 ν →
      (∀ a : Fin r → ℝ, |∫ y, (a ⬝ᵥ y) ^ 2 ∂ν - ∫ x, (a ⬝ᵥ out u x) ^ 2 ∂κ| ≤ τ * (a ⬝ᵥ a)) →
      (∀ (v : Fin r → ℝ) (θ : ℝ), θ = 0 ∨ θ = -(Real.pi / 2) → v ⬝ᵥ v ≤ τ⁻¹ →
        |∫ y, Real.cos (θ + v ⬝ᵥ y) ∂ν - ∫ x, Real.cos (θ + v ⬝ᵥ out u x) ∂κ| ≤ τ) →
      ∃ S' D, Schedule (m + 1) S' ∧ Delayed (m + 1) S' 1 D ∧
        W2 ν (outputLaw (m + 1) S' u D) ≤ ENNReal.ofReal ε := by
  classical
  set P : ℝ := r * (6 + 8 * u ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨η, h0, h1, h2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ √(η * P) ≤ ε / 2 := by
    refine ⟨min (1 / 2) ((ε / 2) ^ 2 / (P + 1)), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    rw [Real.sqrt_le_left (by positivity)]
    calc min (1 / 2) ((ε / 2) ^ 2 / (P + 1)) * P ≤ (ε / 2) ^ 2 / (P + 1) * (P + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = (ε / 2) ^ 2 := by field_simp
  refine ⟨η / 2, by positivity, fun m K => ?_⟩
  by_contra hcon
  push Not at hcon
  have hτ : ∀ t : ℕ, (0 : ℝ) < 1 / ((t : ℝ) + 1) := fun t => by positivity
  choose τ hτ0 hτ1 κ ν T hT hνp hν2 hsec hchar hbad using
    fun t : ℕ => hcon (1 / ((t : ℝ) + 1)) (hτ t)
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hτl : Tendsto τ l (𝓝 0) :=
    (squeeze_zero (fun t => (hτ0 t).le) hτ1 tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hl
  have hτi : Tendsto (fun t => (τ t)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hτl, Eventually.of_forall fun t => hτ0 t⟩)
  have hτ11 : ∀ t, τ t ≤ 1 := fun t => (hτ1 t).trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  obtain ⟨S, hS, hTS⟩ := schedule_limit l fun t => (hT t).sched
  have hκP : ∀ t, IsProbabilityMeasure (κ t) := fun t => (hT t).prob
  have hquad : ∀ j ≤ m + 1, ∀ δ > 0, ∀ᶠ t in l, ∀ a : Fin r → ℝ,
      |a ⬝ᵥ T t j *ᵥ a - a ⬝ᵥ S j *ᵥ a| ≤ δ * (a ⬝ᵥ a) := by
    intro j hj δ hδ
    have h3 : ∀ᶠ t in l, ∀ i k, |T t j i k - S j i k| ≤ δ / (r + 1) := by
      refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
      have h4 := Metric.tendsto_nhds.1 (hTS j hj i k) (δ / (r + 1)) (by positivity)
      filter_upwards [h4] with t ht
      rw [Real.dist_eq] at ht
      exact ht.le
    filter_upwards [h3] with t ht a
    refine (quad_close ht a).trans ?_
    have h5 : (r : ℝ) * (δ / (r + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h5 (dot_nonneg' a)
  have hsub : ∀ (A : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ),
      a ⬝ᵥ (1 - A) *ᵥ a = a ⬝ᵥ a - a ⬝ᵥ A *ᵥ a := fun A a => by
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
  -- the limit of the row laws
  let κ' : ℕ → ProbabilityMeasure (Rows r (m + 1)) := fun t => ⟨κ t, hκP t⟩
  have hi : ∀ t, Integrable (fun x : Rows r (m + 1) => ‖x‖ ^ 2) (κ' t : Measure _) := fun t =>
    (hT t).sq.integrable_norm_pow two_ne_zero
  obtain ⟨ρ', hρ⟩ := limit_exists l hi fun t => (hT t).bound
  set ρ : Measure (Rows r (m + 1)) := (ρ' : Measure (Rows r (m + 1))) with hρdef
  have hρ2 : MemLp (fun x => x) 2 ρ := by
    have h := (weak_le hρ (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => sq_nonneg _) hi
      (Eventually.of_forall fun t => (hT t).bound)).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hcos : ∀ {f : Rows r (m + 1) → ℝ}, Continuous f →
      Tendsto (fun k => ∫ x, Real.cos (f x) ∂(κ k)) l (𝓝 (∫ x, Real.cos (f x) ∂ρ)) := by
    intro f hf
    let F : BoundedContinuousFunction (Rows r (m + 1)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (f x))
        (Real.continuous_cos.comp hf) 1 fun x => by simpa using Real.abs_cos_le_one _
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F
  have htest : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ),
      θ = 0 ∨ θ = -(Real.pi / 2) →
      Tendsto (fun k => ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂(κ k) -
        Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2) *
          ∫ x, Real.cos (θ + probe j s t x) ∂(κ k)) l (𝓝 0) := by
    intro j s t v θ hθ
    have b1 : Tendsto (fun k => τ k + |Real.exp (-(v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) / 2) -
        Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)|) l (𝓝 0) := by
      have c1 : Tendsto (fun k => v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) l
          (𝓝 (v ⬝ᵥ (S (j + 1) - S j) *ᵥ v)) := by
        simp only [dotProduct, mulVec, Matrix.sub_apply]
        exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun k _ =>
          ((hTS (j + 1) (by omega) i k).sub (hTS j (by omega) i k)).mul_const _).const_mul _
      have c2 : Tendsto (fun k => |Real.exp (-(v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) / 2) -
          Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)|) l (𝓝 0) := by
        have c3 := ((((Real.continuous_exp.tendsto _).comp (c1.neg.div_const 2)).sub_const
          (Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2))).abs)
        simpa using c3
      simpa using hτl.add c2
    refine squeeze_zero_norm' ?_ b1
    filter_upwards [hτi.eventually_ge_atTop (∑ i, s i ⬝ᵥ s i + v ⬝ᵥ v),
      hτi.eventually_ge_atTop (∑ i, t i ⬝ᵥ t i)] with k k1 k2
    have k3 := (hT k).test j s t v θ hθ k1 k2
    set I0 := ∫ x, Real.cos (θ + probe j s t x) ∂(κ k) with hI0
    have k4 : |I0| ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := κ k) (C := 1)
        (f := fun x => Real.cos (θ + probe j s t x))
        (Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one _)
      simpa using h
    set E1 := Real.exp (-(v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) / 2)
    set E2 := Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)
    set I1 := ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂(κ k)
    have k5 : I1 - E2 * I0 = (I1 - E1 * I0) + (E1 - E2) * I0 := by ring
    rw [Real.norm_eq_abs, k5]
    refine (abs_add_le _ _).trans (add_le_add k3 ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) k4
  have hind : ∀ j : Fin (m + 1), ρ.map (fun x => ((cut j x.1, cut (j + 1) x.2), x.1 j)) =
      (ρ.map fun x => (cut j x.1, cut (j + 1) x.2)).prod (gauss (S (j + 1) - S j)) := by
    intro j
    refine indep_of_tests (hS.mono j j.2) j fun s t v θ hθ => ?_
    have c1 : Continuous fun x : Rows r (m + 1) => θ + (probe j s t x + x.1 j ⬝ᵥ v) := by
      unfold dotProduct; fun_prop
    have c2 : Continuous fun x : Rows r (m + 1) => θ + probe j s t x := by fun_prop
    have h3 := (hcos c1).sub ((hcos c2).const_mul
      (Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)))
    exact sub_eq_zero.1 (tendsto_nhds_unique h3 (htest j s t v θ hθ))
  have hres : ∀ i < m, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ ≤
        a ⬝ᵥ (1 - S (i + 1)) *ᵥ a + η * (a ⬝ᵥ a) := by
    intro i hi' a
    have hc : Continuous fun x : Rows r (m + 1) =>
        ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0 := by
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    have hc2 : Continuous fun x : Rows r (m + 1) =>
        (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 := by
      unfold dotProduct; fun_prop
    refine (weak_le hρ hc2 (fun x => sq_nonneg _) (fun k => ?_) ?_).2
    · have m1 : MemLp (fun x : Rows r (m + 1) =>
          ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) 2 (κ k) := by
        refine memLp_finsetSum _ fun j _ => ?_
        split_ifs
        · exact memLp_mark (hT k).sq j
        · exact MemLp.zero
      exact (memLp_form m1 a).integrable_sq
    · filter_upwards [hquad (i + 1) (by omega) (η / 2) (by positivity)] with t ht
      refine ((hT t).late i hi' a).trans ?_
      rw [hsub, hsub]
      have h4 := (abs_le.1 (ht a)).1
      linarith
  obtain ⟨ε1, hε1, hesc⟩ := escape hS (c := 0) (e := η) u le_rfl h0 hρ2 hind hres
    (δ := ε / 2) (half_pos hε)
  -- the increments of the limit law are white noise
  have hZρ : ρ.map incr = gauss (1 : Matrix (Fin r) (Fin r) ℝ) := by
    obtain ⟨H, hHm, -, hHl⟩ := marks hind
    have hin : inputs (m + 1) S = (volume : Measure unitInterval).prod
        (Measure.pi fun j : Fin (m + 1) => gauss (S (j + 1) - S j)) := rfl
    rw [← hin] at hHl
    rw [← sum_inputs hS, ← hHl, Measure.map_map measurable_incr
      (measurable_snd.prodMk (measurable_pi_iff.2 fun j => hHm j))]
    rfl
  have hZsq : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂ρ = a ⬝ᵥ a := by
    intro a
    have h := gauss_sq (PosSemidef.one (n := Fin r) (R := ℝ)) a
    rw [← hZρ, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by
      unfold dotProduct; fun_prop)), one_mulVec] at h
    exact h
  have hZ2 := memLp_incr hρ2
  have hO2 := memLp_out hρ2 u
  have hκZ : ∀ k, MemLp incr 2 (κ k) := fun k => memLp_incr (hT k).sq
  have hκO : ∀ k, MemLp (out u) 2 (κ k) := fun k => memLp_out (hT k).sq u
  -- second moments along the sequence
  set B : ℝ := ((m + 1) * (1 + u)) ^ 2 * K with hB
  have hOb : ∀ (k : ℕ) (i : Fin r), ∫ x, out u x i ^ 2 ∂(κ k) ≤ B := by
    intro k i
    refine (integral_mono (memLp_pi_iff.1 (hκO k) i).integrable_sq
      ((hi k).const_mul (((m + 1) * (1 + u)) ^ 2)) fun x => ?_).trans ?_
    · have h3 : |out u x i| ≤ (m + 1) * (1 + u) * ‖x‖ :=
        (norm_le_pi_norm (out u x) i).trans (norm_out_le hu.le x)
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hT k).bound (sq_nonneg _)
  -- cross moments with the increments
  have hZlim : ∀ a : Fin r → ℝ,
      Tendsto (fun k => ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂(κ k)) l (𝓝 (a ⬝ᵥ a)) := by
    intro a
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · by_contra hn
      rw [← Ultrafilter.eventually_not] at hn
      have h3 := (weak_le hρ (F := fun x => (a ⬝ᵥ incr x) ^ 2) (by unfold dotProduct; fun_prop)
        (fun x => sq_nonneg _) (fun k => (memLp_form (hκZ k) a).integrable_sq)
        (hn.mono fun k hk => not_lt.1 hk)).2
      rw [hZsq] at h3
      exact absurd (hb.trans_le h3) (lt_irrefl b)
    · have h3 : Tendsto (fun k => (1 + τ k) * (a ⬝ᵥ a)) l (𝓝 ((1 + 0) * (a ⬝ᵥ a))) :=
        (hτl.const_add 1).mul_const _
      rw [add_zero, one_mul] at h3
      filter_upwards [h3.eventually_lt_const hb] with k hk
      exact ((hT k).incr a).trans_lt hk
  have hZij : ∀ i j : Fin r, Tendsto (fun k => ∫ x, incr x i * incr x j ∂(κ k) -
      ∫ x, incr x i * incr x j ∂ρ) l (𝓝 0) := by
    refine pair_of_forms (fun k => κ k) (fun _ => ρ) (fun _ => incr) (fun _ => incr) hκZ
      (fun _ => hZ2) fun a => ?_
    have h3 := (hZlim a).sub_const (a ⬝ᵥ a)
    rw [sub_self] at h3
    simpa only [hZsq] using h3
  have hqz : ∀ i j : Fin r, Tendsto (fun k => ∫ x, out u x i * incr x j ∂(κ k)) l
      (𝓝 (∫ x, out u x i * incr x j ∂ρ)) := by
    intro i j
    have co : Continuous fun x : Rows r (m + 1) => out u x i := by
      unfold out incr disp; fun_prop
    have cz : Continuous fun x : Rows r (m + 1) => incr x j := by unfold incr; fun_prop
    refine cross_tendsto hρ (q := fun x => out u x i) (z := fun x => incr x j) co cz
      (fun k => memLp_pi_iff.1 (hκO k) i) (fun k => memLp_pi_iff.1 (hκZ k) j)
      (memLp_pi_iff.1 hO2 i) (memLp_pi_iff.1 hZ2 j) (C := B) (fun k => hOb k i) ?_ ?_
    · exact (weak_le hρ (F := fun x => out u x i ^ 2) (co.pow 2) (fun x => sq_nonneg _)
        (fun k => (memLp_pi_iff.1 (hκO k) i).integrable_sq)
        (Eventually.of_forall fun k => hOb k i)).2
    · have h3 := hZlim (Pi.single j 1)
      rw [← hZsq (Pi.single j 1)] at h3
      simp only [single_one_dotProduct] at h3
      exact h3
  -- the law compared with
  set μ : Measure (Fin r → ℝ) := ρ.map (out u) with hμ
  have hout : Measurable (out u : Rows r (m + 1) → Fin r → ℝ) := by
    unfold out incr disp; fun_prop
  have hμP : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hout.aemeasurable
  have hsec0 : ∀ a : Fin r → ℝ, Tendsto (fun k => ∫ y, (a ⬝ᵥ y) ^ 2 ∂(ν k) -
      ∫ x, (a ⬝ᵥ out u x) ^ 2 ∂(κ k)) l (𝓝 0) := by
    intro a
    refine squeeze_zero_norm (fun k => (hsec k a)) ?_
    simpa using hτl.mul_const (a ⬝ᵥ a)
  have hsecij := pair_of_forms (l := (l : Filter ℕ)) ν (fun k => κ k) (fun _ y => y)
    (fun _ => out u) hν2 hκO hsec0
  have hνb : ∀ k, ∫ y, ‖y‖ ^ 2 ∂(ν k) ≤ r * (B + 1) := by
    intro k
    have h3 : ∀ y : Fin r → ℝ, ‖y‖ ^ 2 ≤ ∑ i, y i ^ 2 := by
      intro y
      have h4 : ‖y‖ ≤ √(∑ i, y i ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        refine Real.le_sqrt_of_sq_le ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h5
    have hyi : ∀ i, Integrable (fun y : Fin r → ℝ => y i ^ 2) (ν k) := fun i =>
      (memLp_pi_iff.1 (hν2 k) i).integrable_sq
    refine (integral_mono ((hν2 k).integrable_norm_pow two_ne_zero)
      (integrable_finsetSum _ fun i _ => hyi i) h3).trans ?_
    rw [integral_finsetSum _ fun i _ => hyi i]
    refine (Finset.sum_le_sum (g := fun _ : Fin r => B + 1) fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h6 := hsec k (Pi.single i 1)
    simp only [single_one_dotProduct, Pi.single_eq_same, mul_one] at h6
    have h7 := (abs_le.1 h6).2
    linarith [hOb k i, hτ11 k]
  let ν' : ℕ → ProbabilityMeasure (Fin r → ℝ) := fun k => ⟨ν k, hνp k⟩
  have hνlim : Tendsto ν' l (𝓝 ⟨μ, hμP⟩) := by
    obtain ⟨μ', hμ'⟩ := limit_exists (κ := ν') l
      (fun k => (hν2 k).integrable_norm_pow two_ne_zero) hνb
    have hchar0 : ∀ (v : Fin r → ℝ) (θ : ℝ), θ = 0 ∨ θ = -(Real.pi / 2) →
        ∫ y, Real.cos (θ + v ⬝ᵥ y) ∂(μ' : Measure (Fin r → ℝ)) =
          ∫ y, Real.cos (θ + v ⬝ᵥ y) ∂μ := by
      intro v θ hθ
      have c1 : Continuous fun y : Fin r → ℝ => θ + v ⬝ᵥ y := by unfold dotProduct; fun_prop
      let F : BoundedContinuousFunction (Fin r → ℝ) ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup (fun y => Real.cos (θ + v ⬝ᵥ y))
          (Real.continuous_cos.comp c1) 1 fun x => by simpa using Real.abs_cos_le_one _
      have t1 : Tendsto (fun k => ∫ y, Real.cos (θ + v ⬝ᵥ y) ∂(ν k)) l
          (𝓝 (∫ y, Real.cos (θ + v ⬝ᵥ y) ∂(μ' : Measure (Fin r → ℝ)))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ' F
      have t2 : Tendsto (fun k => ∫ x, Real.cos (θ + v ⬝ᵥ out u x) ∂(κ k)) l
          (𝓝 (∫ x, Real.cos (θ + v ⬝ᵥ out u x) ∂ρ)) :=
        hcos (c1.comp (by unfold out incr disp; fun_prop))
      have t3 : Tendsto (fun k => ∫ y, Real.cos (θ + v ⬝ᵥ y) ∂(ν k) -
          ∫ x, Real.cos (θ + v ⬝ᵥ out u x) ∂(κ k)) l (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hτl
        filter_upwards [hτi.eventually_ge_atTop (v ⬝ᵥ v)] with k hk
        exact hchar k v θ hθ hk
      have h3 := tendsto_nhds_unique (t1.sub t2) t3
      have c3 : Continuous fun y : Fin r → ℝ => Real.cos (θ + v ⬝ᵥ y) :=
        Real.continuous_cos.comp c1
      rw [hμ, integral_map hout.aemeasurable c3.aestronglyMeasurable]
      exact sub_eq_zero.1 h3
    have e : (μ' : Measure (Fin r → ℝ)) = μ := by
      refine Exposure.ext_vec fun v => ?_
      have key : ∀ (m' : Measure (Fin r → ℝ)) [IsProbabilityMeasure m'],
          ∫ x, Complex.exp ((x ⬝ᵥ v : ℝ) * Complex.I) ∂m' =
            (∫ y, Real.cos (0 + v ⬝ᵥ y) ∂m' : ℝ) +
              (∫ y, Real.cos (-(Real.pi / 2) + v ⬝ᵥ y) ∂m' : ℝ) * Complex.I := by
        intro m' _
        have c1 : Continuous fun y : Fin r → ℝ => v ⬝ᵥ y := by unfold dotProduct; fun_prop
        have i1 : Integrable (fun y : Fin r → ℝ => Real.cos (0 + v ⬝ᵥ y)) m' :=
          Integrable.of_bound (Continuous.aestronglyMeasurable
            (Real.continuous_cos.comp (continuous_const.add c1))) 1
            (Eventually.of_forall fun y => by simpa using Real.abs_cos_le_one _)
        have i2 : Integrable (fun y : Fin r → ℝ => Real.cos (-(Real.pi / 2) + v ⬝ᵥ y)) m' :=
          Integrable.of_bound (Continuous.aestronglyMeasurable
            (Real.continuous_cos.comp (continuous_const.add c1))) 1
            (Eventually.of_forall fun y => by simpa using Real.abs_cos_le_one _)
        rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
          ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have e1 : Real.cos (-(Real.pi / 2) + v ⬝ᵥ y) = Real.sin (v ⬝ᵥ y) := by
          rw [neg_add_eq_sub, Real.cos_sub_pi_div_two]
        dsimp only
        rw [zero_add, e1, dotProduct_comm y v, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
      rw [key, key, hchar0 v 0 (Or.inl rfl), hchar0 v _ (Or.inr rfl)]
    have e' : μ' = ⟨μ, hμP⟩ := Subtype.ext e
    rwa [e'] at hμ'
  -- couple the two laws
  set ε' := min ε1 (u * ε1) with hε'
  have hε'0 : 0 < ε' := lt_min hε1 (by positivity)
  have hcpl : ∀ δ > 0, ∀ᶠ k in (l : Filter ℕ), ∃ γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)),
      γ.map Prod.fst = ν k ∧ γ.map Prod.snd = μ ∧
        γ {z | δ ≤ dist z.1 z.2} ≤ ENNReal.ofReal δ := fun δ hδ => weak_coupling hνlim hδ
  -- a sequence of couplings with vanishing tolerance
  have hsmall : ∀ᶠ k in (l : Filter ℕ), ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε' ∧
      ∃ γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)), γ.map Prod.fst = ν k ∧ γ.map Prod.snd = μ ∧
        γ {z | δ ≤ dist z.1 z.2} ≤ ENNReal.ofReal δ := by
    filter_upwards [hcpl ε' hε'0] with k hk
    exact ⟨ε', hε'0, le_rfl, hk⟩
  have hdiag : ∃ (δ : ℕ → ℝ) (γ : ℕ → Measure ((Fin r → ℝ) × (Fin r → ℝ))),
      Tendsto δ l (𝓝 0) ∧ (∀ k, 0 ≤ δ k) ∧ ∀ᶠ k in (l : Filter ℕ),
        (γ k).map Prod.fst = ν k ∧ (γ k).map Prod.snd = μ ∧
          (γ k) {z | δ k ≤ dist z.1 z.2} ≤ ENNReal.ofReal (δ k) ∧ δ k ≤ ε' := by
    let Good : ℕ → ℝ → Prop := fun k δ => ∃ γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)),
      γ.map Prod.fst = ν k ∧ γ.map Prod.snd = μ ∧ γ {z | δ ≤ dist z.1 z.2} ≤ ENNReal.ofReal δ
    let I : ℕ → Set ℝ := fun k => {δ | 0 < δ ∧ δ ≤ ε' ∧ Good k δ}
    have hpick : ∀ k, ∃ δ : ℝ, 0 ≤ δ ∧ ((I k).Nonempty → δ ∈ I k ∧ δ ≤ 2 * sInf (I k) + 1 / (k + 1)) := by
      intro k
      by_cases hk : (I k).Nonempty
      · have hbdd : BddBelow (I k) := ⟨0, fun x hx => hx.1.le⟩
        have hinf : 0 ≤ sInf (I k) := le_csInf hk fun x hx => hx.1.le
        have hlt : sInf (I k) < 2 * sInf (I k) + 1 / ((k : ℝ) + 1) := by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        obtain ⟨δ, h3, h4⟩ := exists_lt_of_csInf_lt hk hlt
        exact ⟨δ, h3.1.le, fun _ => ⟨h3, h4.le⟩⟩
      · exact ⟨0, le_rfl, fun h => absurd h hk⟩
    choose δ hδ0 hδ using hpick
    have hne : ∀ᶠ k in (l : Filter ℕ), (I k).Nonempty := hsmall.mono fun k ⟨d, h3⟩ => ⟨d, h3⟩
    have hγ : ∀ k, ∃ γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)), Good k (δ k) →
        γ.map Prod.fst = ν k ∧ γ.map Prod.snd = μ ∧
          γ {z | δ k ≤ dist z.1 z.2} ≤ ENNReal.ofReal (δ k) := by
      intro k
      by_cases hk : Good k (δ k)
      · obtain ⟨γ, hγ⟩ := hk
        exact ⟨γ, fun _ => hγ⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose γ hγ using hγ
    refine ⟨δ, γ, ?_, hδ0, ?_⟩
    · refine Metric.tendsto_nhds.2 fun a ha => ?_
      set b := min (a / 4) ε' with hb
      have hb0 : 0 < b := lt_min (by positivity) hε'0
      have h3 : ∀ᶠ k : ℕ in (l : Filter ℕ), 1 / ((k : ℝ) + 1) < a / 4 :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl).eventually_lt_const (by positivity)
      filter_upwards [hne, hcpl b hb0, h3] with k k1 k2 k3
      have hmem : b ∈ I k := ⟨hb0, min_le_right _ _, k2⟩
      have h4 : sInf (I k) ≤ b := csInf_le ⟨0, fun x hx => hx.1.le⟩ hmem
      have h5 := (hδ k k1).2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 k)]
      linarith [min_le_left (a / 4) ε']
    · filter_upwards [hne] with k k1
      obtain ⟨⟨-, h4, h5⟩, -⟩ := hδ k k1
      obtain ⟨g1, g2, g3⟩ := hγ k h5
      exact ⟨g1, g2, g3, h4⟩
  obtain ⟨δ, γ, hδl, hδ0, hγ⟩ := hdiag
  -- the glued laws
  let γs : ℕ → Measure ((Fin r → ℝ) × (Fin r → ℝ)) := fun k =>
    if (γ k).map Prod.fst = ν k ∧ (γ k).map Prod.snd = μ then (γ k).map Prod.swap
    else μ.prod (ν k)
  have hγs : ∀ k, IsProbabilityMeasure (γs k) ∧ (γs k).map Prod.fst = μ ∧
      (γs k).map Prod.snd = ν k := by
    intro k
    have := hνp k
    unfold γs
    split_ifs with h
    · have h4 : ((γ k).map Prod.swap).map Prod.fst = μ := by
        rw [Measure.map_map measurable_fst measurable_swap]; exact h.2
      have h5 : ((γ k).map Prod.swap).map Prod.snd = ν k := by
        rw [Measure.map_map measurable_snd measurable_swap]; exact h.1
      refine ⟨⟨?_⟩, h4, h5⟩
      have h6 := congrArg (fun m' : Measure (Fin r → ℝ) => m' Set.univ) h4
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h6
    · refine ⟨inferInstance, ?_, ?_⟩
      · exact (Measure.map_fst_prod ..).trans (by rw [measure_univ, one_smul])
      · exact (Measure.map_snd_prod ..).trans (by rw [measure_univ, one_smul])
  have hfin : ∀ k, IsFiniteMeasure (γs k) := fun k => by
    have := (hγs k).1; infer_instance
  let J : ℕ → Measure (Rows r (m + 1) × (Fin r → ℝ)) := fun k =>
    ρ.compProd ((γs k).condKernel.comap (out u) hout)
  have hJP : ∀ k, IsProbabilityMeasure (J k) := fun k => by
    unfold J; infer_instance
  have hJ1 : ∀ k, (J k).map Prod.fst = ρ := fun k => Measure.fst_compProd _ _
  have hpair : Measurable fun p : Rows r (m + 1) × (Fin r → ℝ) => (out u p.1, p.2) :=
    (hout.comp measurable_fst).prodMk measurable_snd
  have hJ12 : ∀ k, (J k).map (fun p => (out u p.1, p.2)) = γs k := by
    intro k
    have h3 := glue_map ρ (γs k).condKernel hout
    have h4 : (γs k).fst = μ := (hγs k).2.1
    rw [← hμ, ← h4, Measure.disintegrate] at h3
    exact h3
  have hJ2 : ∀ k, (J k).map Prod.snd = ν k := by
    intro k
    rw [← (hγs k).2.2, ← hJ12 k, Measure.map_map measurable_snd hpair]
    rfl
  have p1 : ∀ k, MeasurePreserving Prod.fst (J k) ρ := fun k => ⟨measurable_fst, hJ1 k⟩
  have p2 : ∀ k, MeasurePreserving Prod.snd (J k) (ν k) := fun k => ⟨measurable_snd, hJ2 k⟩
  let W : Rows r (m + 1) × (Fin r → ℝ) → Fin r → ℝ := fun p => p.2 - out u p.1
  have hWm : Measurable W := measurable_snd.sub (hout.comp measurable_fst)
  have hW2 : ∀ k, MemLp W 2 (J k) := fun k =>
    ((hν2 k).comp_measurePreserving (p2 k)).sub (hO2.comp_measurePreserving (p1 k))
  have hZJ : ∀ k, MemLp (fun p => incr p.1) 2 (J k) := fun k =>
    hZ2.comp_measurePreserving (p1 k)
  -- the mismatch is rare and hardly correlated with the increments
  set Bad : ℕ → Set (Rows r (m + 1) × (Fin r → ℝ)) := fun k =>
    {p | δ k ≤ dist p.2 (out u p.1)} with hBad
  have hBadm : ∀ k, MeasurableSet (Bad k) := fun k =>
    measurableSet_le measurable_const (measurable_snd.dist (hout.comp measurable_fst))
  have hBadp : ∀ᶠ k in (l : Filter ℕ), (J k).real (Bad k) ≤ δ k := by
    filter_upwards [hγ] with k ⟨g1, g2, g3, _⟩
    have h3 : γs k = (γ k).map Prod.swap := if_pos ⟨g1, g2⟩
    have hDm : MeasurableSet {q : (Fin r → ℝ) × (Fin r → ℝ) | δ k ≤ dist q.2 q.1} :=
      measurableSet_le measurable_const (measurable_snd.dist measurable_fst)
    have h4 : J k (Bad k) = γ k {z | δ k ≤ dist z.1 z.2} := by
      have h5 : J k (Bad k) = γs k {q | δ k ≤ dist q.2 q.1} := by
        rw [← hJ12 k, Measure.map_apply hpair hDm]
        rfl
      rw [h5, h3, Measure.map_apply measurable_swap hDm]
      rfl
    rw [Measure.real, h4]
    exact ENNReal.toReal_le_of_le_ofReal (hδ0 k) g3
  have hWi : ∀ (k : ℕ) (i : Fin r), ∫ p, W p i ^ 2 ∂(J k) ≤ 2 * (B + 1) + 2 * B := by
    intro k i
    have a1 : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => p.2 i) 2 (J k) :=
      memLp_pi_iff.1 ((hν2 k).comp_measurePreserving (p2 k)) i
    have a2 : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => out u p.1 i) 2 (J k) :=
      memLp_pi_iff.1 (hO2.comp_measurePreserving (p1 k)) i
    have b1 : ∫ p, p.2 i ^ 2 ∂(J k) = ∫ y, y i ^ 2 ∂(ν k) := by
      rw [← hJ2 k, integral_map measurable_snd.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have b2 : ∫ p, out u p.1 i ^ 2 ∂(J k) = ∫ x, out u x i ^ 2 ∂ρ := by
      rw [← hJ1 k, integral_map measurable_fst.aemeasurable (by
        rw [hJ1 k]; exact (((measurable_pi_apply i).comp hout).pow_const 2).aestronglyMeasurable)]
    have b3 : ∫ y, y i ^ 2 ∂(ν k) ≤ B + 1 := by
      have h6 := hsec k (Pi.single i 1)
      simp only [single_one_dotProduct, Pi.single_eq_same, mul_one] at h6
      have h7 := (abs_le.1 h6).2
      linarith [hOb k i, hτ11 k]
    have b4 : ∫ x, out u x i ^ 2 ∂ρ ≤ B := by
      refine (weak_le hρ (F := fun x => out u x i ^ 2) (by unfold out incr disp; fun_prop)
        (fun x => sq_nonneg _) (fun t => (memLp_pi_iff.1 (hκO t) i).integrable_sq)
        (Eventually.of_forall fun t => hOb t i)).2
    have i1 : Integrable (fun p => 2 * p.2 i ^ 2 + 2 * out u p.1 i ^ 2) (J k) :=
      (a1.integrable_sq.const_mul 2).add (a2.integrable_sq.const_mul 2)
    refine (integral_mono (memLp_pi_iff.1 (hW2 k) i).integrable_sq i1 fun p => ?_).trans ?_
    · change (p.2 i - out u p.1 i) ^ 2 ≤ _
      nlinarith [sq_nonneg (p.2 i + out u p.1 i)]
    · rw [integral_add (a1.integrable_sq.const_mul 2) (a2.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul, b1, b2]
      linarith
  have hwz : ∀ i j : Fin r, Tendsto (fun k => ∫ p, W p i * incr p.1 j ∂(J k)) l (𝓝 0) := by
    intro i j
    have zm : Measurable fun x : Rows r (m + 1) => incr x j := by unfold incr; fun_prop
    have z2 : MemLp (fun x : Rows r (m + 1) => incr x j) 2 ρ := memLp_pi_iff.1 hZ2 j
    -- the part on the bad event
    have hBρ : Tendsto (fun k => ∫ p in Bad k, incr p.1 j ^ 2 ∂(J k)) l (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun a ha => ?_
      have hdom : Tendsto (fun N : ℕ => ∫ x, clip N (incr x j) ^ 2 ∂ρ) atTop
          (𝓝 (∫ x, incr x j ^ 2 ∂ρ)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => incr x j ^ 2)
          (fun N => (((continuous_clip _).measurable.comp zm).pow_const 2).aestronglyMeasurable)
          z2.integrable_sq (fun N => Eventually.of_forall fun x => ?_)
          (Eventually.of_forall fun x => ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (incr x j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le_abs (Nat.cast_nonneg N) _) 2
        · obtain ⟨N0, hN0⟩ := exists_nat_ge |incr x j|
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N0] with N hN
          have h3 : |incr x j| ≤ (N : ℝ) := hN0.trans (by exact_mod_cast hN)
          obtain ⟨h4, h5⟩ := abs_le.1 h3
          rw [clip, min_eq_left h5, max_eq_right h4]
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 hdom (a / 2) (half_pos ha)).exists
      rw [Real.dist_eq] at hN
      obtain ⟨L, hLdef⟩ : ∃ z : ℝ, z = (N : ℝ) := ⟨_, rfl⟩
      rw [← hLdef] at hN
      have hL : 0 ≤ L := hLdef ▸ Nat.cast_nonneg N
      have hcz : MemLp (fun x : Rows r (m + 1) => clip L (incr x j)) 2 ρ :=
        MemLp.of_bound ((continuous_clip L).comp_aestronglyMeasurable z2.1) L
          (Eventually.of_forall fun x => by simpa using abs_clip_le hL _)
      have htail : ∫ x, (incr x j ^ 2 - clip L (incr x j) ^ 2) ∂ρ < a / 2 := by
        rw [integral_sub z2.integrable_sq hcz.integrable_sq]
        have := (abs_lt.1 hN).1; linarith
      have h6 : ∀ᶠ k in (l : Filter ℕ), L ^ 2 * δ k < a / 2 := by
        have h7 := hδl.const_mul (L ^ 2)
        rw [mul_zero] at h7
        exact h7.eventually_lt_const (half_pos ha)
      filter_upwards [h6, hBadp] with k k1 k2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
      have c1 : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => incr p.1 j) 2 (J k) :=
        memLp_pi_iff.1 (hZJ k) j
      have c2 : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => clip L (incr p.1 j)) 2 (J k) :=
        hcz.comp_measurePreserving (p1 k)
      have i1 : Integrable (fun p : Rows r (m + 1) × (Fin r → ℝ) =>
          incr p.1 j ^ 2 - clip L (incr p.1 j) ^ 2) (J k) := c1.integrable_sq.sub c2.integrable_sq
      have h8 : ∫ p in Bad k, incr p.1 j ^ 2 ∂(J k) ≤
          ∫ p in Bad k, ((incr p.1 j ^ 2 - clip L (incr p.1 j) ^ 2) + L ^ 2) ∂(J k) := by
        refine integral_mono c1.integrable_sq.integrableOn
          (i1.integrableOn.add (integrable_const _)) fun p => ?_
        have : clip L (incr p.1 j) ^ 2 ≤ L ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le hL _) 2
        linarith
      rw [integral_add i1.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at h8
      have h9 : ∫ p in Bad k, (incr p.1 j ^ 2 - clip L (incr p.1 j) ^ 2) ∂(J k) ≤
          ∫ p, (incr p.1 j ^ 2 - clip L (incr p.1 j) ^ 2) ∂(J k) :=
        setIntegral_le_integral i1 (Eventually.of_forall fun p =>
          (sq_nonneg _).trans (sq_sub_clip_le hL _))
      have h10 : ∫ p, (incr p.1 j ^ 2 - clip L (incr p.1 j) ^ 2) ∂(J k) =
          ∫ x, (incr x j ^ 2 - clip L (incr x j) ^ 2) ∂ρ := by
        rw [← hJ1 k, integral_map measurable_fst.aemeasurable (by
          rw [hJ1 k]
          exact ((zm.pow_const 2).sub (((continuous_clip L).measurable.comp zm).pow_const
            2)).aestronglyMeasurable)]
      have h11 : (J k).real (Bad k) * L ^ 2 ≤ δ k * L ^ 2 :=
        mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
      linarith [mul_comm (δ k) (L ^ 2)]
    set C1 := ∫ x, |incr x j| ∂ρ with hC1
    set C2 := √(2 * (B + 1) + 2 * B) with hC2
    have hbound : ∀ᶠ k in (l : Filter ℕ), ‖∫ p, W p i * incr p.1 j ∂(J k)‖ ≤
        δ k * C1 + C2 * √(∫ p in Bad k, incr p.1 j ^ 2 ∂(J k)) := by
      filter_upwards [hBadp] with k _
      have c1 : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => incr p.1 j) 2 (J k) :=
        memLp_pi_iff.1 (hZJ k) j
      have cw : MemLp (fun p => W p i) 2 (J k) := memLp_pi_iff.1 (hW2 k) i
      have i1 : Integrable (fun p => W p i * incr p.1 j) (J k) := cw.integrable_mul c1
      rw [Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_add_compl (hBadm k) i1.abs, add_comm]
      refine add_le_add ?_ ?_
      · have h3 : ∫ p in (Bad k)ᶜ, |W p i * incr p.1 j| ∂(J k) ≤
            ∫ p in (Bad k)ᶜ, δ k * |incr p.1 j| ∂(J k) := by
          refine setIntegral_mono_on i1.abs.integrableOn
            ((c1.integrable one_le_two).abs.const_mul _).integrableOn (hBadm k).compl
            fun p hp => ?_
          have h4 : dist p.2 (out u p.1) < δ k := not_le.1 hp
          rw [dist_eq_norm] at h4
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (W p) i).trans h4.le) (abs_nonneg _)
        refine h3.trans ?_
        refine (setIntegral_le_integral ((c1.integrable one_le_two).abs.const_mul _)
          (Eventually.of_forall fun p => mul_nonneg (hδ0 k) (abs_nonneg _))).trans_eq ?_
        rw [integral_const_mul, hC1, ← hJ1 k, integral_map measurable_fst.aemeasurable (by
          rw [hJ1 k]; exact zm.norm.aestronglyMeasurable)]
      · refine (integral_abs_prod_le (cw.restrict _) (c1.restrict _)).trans ?_
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        exact (setIntegral_le_integral cw.integrable_sq
          (Eventually.of_forall fun p => sq_nonneg _)).trans (hWi k i)
    refine squeeze_zero_norm' hbound ?_
    have h3 := (hδl.mul_const C1).add (((Real.continuous_sqrt.tendsto _).comp hBρ).const_mul C2)
    simpa using h3
  -- the quadratic forms of the errors
  set E : ℕ → Fin r → Fin r → ℝ := fun k i j =>
    (∫ y, y i * y j ∂(ν k) - ∫ x, out u x i * out u x j ∂(κ k)) +
    2 * (∫ x, out u x i * incr x j ∂(κ k) - ∫ x, out u x i * incr x j ∂ρ) -
    (∫ x, incr x i * incr x j ∂(κ k) - ∫ x, incr x i * incr x j ∂ρ) -
    2 * ∫ p, W p i * incr p.1 j ∂(J k) with hE
  have hEl : ∀ i j, Tendsto (fun k => E k i j) l (𝓝 0) := by
    intro i j
    have h3 := (((hsecij i j).add (((hqz i j).sub_const
      (∫ x, out u x i * incr x j ∂ρ)).const_mul 2)).sub (hZij i j)).sub ((hwz i j).const_mul 2)
    simpa only [sub_self, mul_zero, add_zero, sub_zero] using h3
  have hη2 : 0 < u ^ 2 * (η / 2) := by positivity
  have hfinal := (entries_small E hEl hη2).and (hγ.and (hτl.eventually_le_const hε1))
  obtain ⟨k, kE, ⟨g1, g2, g3, g4⟩, kτ⟩ := hfinal.exists
  have := hJP k
  have := hνp k
  -- the adjusted law
  set κa : Measure (Rows r (m + 1)) := (J k).map (adjust m u) with hκa
  have hκaP : IsProbabilityMeasure κa :=
    Measure.isProbabilityMeasure_map measurable_adjust.aemeasurable
  have hDJ : MemLp (fun p => disp p.1) 2 (J k) := (memLp_disp hρ2).comp_measurePreserving (p1 k)
  have hκa2 : MemLp (fun x => x) 2 κa := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id measurable_adjust.aemeasurable).2 ?_
    have a1 : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => p.1) 2 (J k) :=
      hρ2.comp_measurePreserving (p1 k)
    have a2 : MemLp (fun p => adjust m u p - p.1) 2 (J k) := by
      have e : (fun p => adjust m u p - p.1) = fun p => (ContinuousLinearMap.inr ℝ
          (Fin (m + 1) → Fin r → ℝ) (Fin (m + 1) → Fin r → ℝ))
          (ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => Fin r → ℝ) (Fin.last m)
            (u⁻¹ • W p)) := by
        funext p
        refine Prod.ext (sub_self _) ?_
        exact add_sub_cancel_left _ _
      rw [e]
      exact ContinuousLinearMap.comp_memLp' _ (ContinuousLinearMap.comp_memLp' _
        ((hW2 k).const_smul u⁻¹))
    have h3 := a1.add a2
    have e : (id ∘ adjust m u : Rows r (m + 1) × (Fin r → ℝ) → _) =
        (fun p => p.1) + fun p => adjust m u p - p.1 := by
      funext p; simp
    rwa [e]
  have hκaO : κa.map (out u) = ν k := by
    rw [hκa, Measure.map_map hout measurable_adjust]
    refine Eq.trans ?_ (hJ2 k)
    congr 1
    funext p
    exact out_adjust hu.ne' p
  have hinc : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂κa ≤ (1 + ε1) * (a ⬝ᵥ a) := by
    intro a
    have h3 : ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂κa = ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂ρ := by
      have c1 : Continuous fun x : Rows r (m + 1) => (a ⬝ᵥ incr x) ^ 2 := by
        unfold dotProduct incr; fun_prop
      rw [hκa, integral_map measurable_adjust.aemeasurable c1.aestronglyMeasurable, ← hJ1 k,
        integral_map measurable_fst.aemeasurable c1.aestronglyMeasurable]
      rfl
    rw [h3, hZsq]
    exact le_mul_of_one_le_left (dot_nonneg' a) (by linarith)
  have hdis : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ disp x) ^ 2 ∂κa ≤
      a ⬝ᵥ (1 - (0 : ℝ) • S 1) *ᵥ a + η / 2 * (a ⬝ᵥ a) := by
    intro a
    rw [zero_smul, sub_zero, one_mulVec]
    have cd : Continuous fun x : Rows r (m + 1) => (a ⬝ᵥ disp x) ^ 2 := by
      unfold dotProduct disp; fun_prop
    rw [hκa, integral_map measurable_adjust.aemeasurable cd.aestronglyMeasurable]
    have zJ := hZJ k
    have wJ := hW2 k
    have yJ : MemLp (fun p : Rows r (m + 1) × (Fin r → ℝ) => p.2) 2 (J k) :=
      (hν2 k).comp_measurePreserving (p2 k)
    have qJ : MemLp (fun p => out u p.1) 2 (J k) := hO2.comp_measurePreserving (p1 k)
    -- moments in the glued law
    have m1 : ∫ p, (a ⬝ᵥ p.2) ^ 2 ∂(J k) = ∫ y, (a ⬝ᵥ y) ^ 2 ∂(ν k) := by
      rw [← hJ2 k, integral_map measurable_snd.aemeasurable
        (Continuous.aestronglyMeasurable (by unfold dotProduct; fun_prop))]
    have tr : ∀ f : Rows r (m + 1) → ℝ, Measurable f → ∫ p, f p.1 ∂(J k) = ∫ x, f x ∂ρ := by
      intro f hf
      rw [← hJ1 k, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
    have mz : Measurable fun x : Rows r (m + 1) => a ⬝ᵥ incr x := by
      unfold dotProduct incr; fun_prop
    have mq : Measurable fun x : Rows r (m + 1) => a ⬝ᵥ out u x := by
      unfold dotProduct out incr disp; fun_prop
    have z2 : ∫ p, (a ⬝ᵥ incr p.1) ^ 2 ∂(J k) = a ⬝ᵥ a := by
      rw [tr _ (mz.pow_const 2), hZsq]
    have qz : ∫ p, (a ⬝ᵥ out u p.1) * (a ⬝ᵥ incr p.1) ∂(J k) =
        ∫ x, (a ⬝ᵥ out u x) * (a ⬝ᵥ incr x) ∂ρ := tr _ (mq.mul mz)
    have izz := (memLp_form zJ a).integrable_sq
    have iyy := (memLp_form yJ a).integrable_sq
    have iqz : Integrable (fun p => (a ⬝ᵥ out u p.1) * (a ⬝ᵥ incr p.1)) (J k) :=
      (memLp_form qJ a).integrable_mul (memLp_form zJ a)
    have iwz : Integrable (fun p => (a ⬝ᵥ W p) * (a ⬝ᵥ incr p.1)) (J k) :=
      (memLp_form wJ a).integrable_mul (memLp_form zJ a)
    have hsplit : u ^ 2 * ∫ p, (a ⬝ᵥ disp (adjust m u p)) ^ 2 ∂(J k) =
        ∫ y, (a ⬝ᵥ y) ^ 2 ∂(ν k) - 2 * ∫ x, (a ⬝ᵥ out u x) * (a ⬝ᵥ incr x) ∂ρ -
          2 * ∫ p, (a ⬝ᵥ W p) * (a ⬝ᵥ incr p.1) ∂(J k) + a ⬝ᵥ a := by
      have e : ∀ p : Rows r (m + 1) × (Fin r → ℝ), u ^ 2 * (a ⬝ᵥ disp (adjust m u p)) ^ 2 =
          (a ⬝ᵥ p.2) ^ 2 - 2 * ((a ⬝ᵥ out u p.1) * (a ⬝ᵥ incr p.1)) -
            2 * ((a ⬝ᵥ W p) * (a ⬝ᵥ incr p.1)) + (a ⬝ᵥ incr p.1) ^ 2 := by
        intro p
        have e1 : u • disp (adjust m u p) = p.2 - incr p.1 := by
          have h3 := out_adjust hu.ne' p
          change incr (adjust m u p) + u • disp (adjust m u p) = p.2 at h3
          rw [incr_adjust] at h3
          exact eq_sub_of_add_eq' h3
        have e2 : u * (a ⬝ᵥ disp (adjust m u p)) = a ⬝ᵥ p.2 - a ⬝ᵥ incr p.1 := by
          rw [← dotProduct_sub, ← e1, dotProduct_smul, smul_eq_mul]
        have e3 : a ⬝ᵥ W p = a ⬝ᵥ p.2 - a ⬝ᵥ out u p.1 := dotProduct_sub _ _ _
        rw [← mul_pow, e2, e3]
        ring
      rw [← integral_const_mul]
      simp_rw [e]
      have i1 : Integrable (fun p => (a ⬝ᵥ p.2) ^ 2 -
          2 * ((a ⬝ᵥ out u p.1) * (a ⬝ᵥ incr p.1))) (J k) := iyy.sub (iqz.const_mul 2)
      have i2 : Integrable (fun p => (a ⬝ᵥ p.2) ^ 2 -
          2 * ((a ⬝ᵥ out u p.1) * (a ⬝ᵥ incr p.1)) -
          2 * ((a ⬝ᵥ W p) * (a ⬝ᵥ incr p.1))) (J k) := i1.sub (iwz.const_mul 2)
      rw [integral_add i2 izz, integral_sub i1 (iwz.const_mul 2),
        integral_sub iyy (iqz.const_mul 2), integral_const_mul, integral_const_mul, m1, qz, z2]
    -- the bound for the row law before the adjustment
    have hcell : ∫ x, (a ⬝ᵥ out u x) ^ 2 ∂(κ k) -
        2 * ∫ x, (a ⬝ᵥ out u x) * (a ⬝ᵥ incr x) ∂(κ k) +
          ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂(κ k) ≤ u ^ 2 * (a ⬝ᵥ a) := by
      have h3 := (hT k).disp a
      rw [zero_smul, sub_zero, one_mulVec] at h3
      have i1 := (memLp_form (hκO k) a).integrable_sq
      have i2 := (memLp_form (hκZ k) a).integrable_sq
      have i3 : Integrable (fun x => (a ⬝ᵥ out u x) * (a ⬝ᵥ incr x)) (κ k) :=
        (memLp_form (hκO k) a).integrable_mul (memLp_form (hκZ k) a)
      have i4 : Integrable (fun x => (a ⬝ᵥ out u x) ^ 2 -
          2 * ((a ⬝ᵥ out u x) * (a ⬝ᵥ incr x))) (κ k) := i1.sub (i3.const_mul 2)
      rw [← integral_const_mul, ← integral_sub i1 (i3.const_mul 2), ← integral_add i4 i2]
      have e : ∀ x : Rows r (m + 1), (a ⬝ᵥ out u x) ^ 2 -
          2 * ((a ⬝ᵥ out u x) * (a ⬝ᵥ incr x)) + (a ⬝ᵥ incr x) ^ 2 =
          u ^ 2 * (a ⬝ᵥ disp x) ^ 2 := by
        intro x
        rw [out, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      simp_rw [e]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
    -- the errors as one quadratic form
    have hform : ∑ i, ∑ j, a i * a j * E k i j =
        (∫ y, (a ⬝ᵥ y) ^ 2 ∂(ν k) - ∫ x, (a ⬝ᵥ out u x) ^ 2 ∂(κ k)) +
        2 * (∫ x, (a ⬝ᵥ out u x) * (a ⬝ᵥ incr x) ∂(κ k) -
          ∫ x, (a ⬝ᵥ out u x) * (a ⬝ᵥ incr x) ∂ρ) -
        (∫ x, (a ⬝ᵥ incr x) ^ 2 ∂(κ k) - ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂ρ) -
        2 * ∫ p, (a ⬝ᵥ W p) * (a ⬝ᵥ incr p.1) ∂(J k) := by
      simp only [sq]
      rw [integral_form (hν2 k) (hν2 k), integral_form (hκO k) (hκO k),
        integral_form (hκO k) (hκZ k), integral_form hO2 hZ2, integral_form (hκZ k) (hκZ k),
        integral_form hZ2 hZ2, integral_form wJ zJ]
      simp only [hE, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      · congr 1
        congr 1
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h5 := kE a
    rw [hform, hZsq] at h5
    have h6 : u ^ 2 * ∫ p, (a ⬝ᵥ disp (adjust m u p)) ^ 2 ∂(J k) ≤
        u ^ 2 * (a ⬝ᵥ a + η / 2 * (a ⬝ᵥ a)) := by
      rw [hsplit]
      linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  -- the coupling with the limit law
  set γe : Measure (Rows r (m + 1) × Rows r (m + 1)) :=
    (J k).map (fun p => (adjust m u p, p.1)) with hγe
  have hpm : Measurable fun p : Rows r (m + 1) × (Fin r → ℝ) => (adjust m u p, p.1) :=
    measurable_adjust.prodMk measurable_fst
  have c1 : γe.map Prod.fst = κa := by
    rw [hγe, Measure.map_map measurable_fst hpm]; rfl
  have c2 : γe.map Prod.snd = ρ := by
    rw [hγe, Measure.map_map measurable_snd hpm]; exact hJ1 k
  have c3 : γe {z | ε1 ≤ dist z.1 z.2} ≤ ENNReal.ofReal ε1 := by
    have hm : MeasurableSet {z : Rows r (m + 1) × Rows r (m + 1) | ε1 ≤ dist z.1 z.2} :=
      (isClosed_le continuous_const continuous_dist).measurableSet
    rw [hγe, Measure.map_apply hpm hm]
    have hsub' : (fun p : Rows r (m + 1) × (Fin r → ℝ) => (adjust m u p, p.1)) ⁻¹'
        {z | ε1 ≤ dist z.1 z.2} ⊆ Bad k := by
      intro p hp
      have h3 : ε1 ≤ u⁻¹ * dist p.2 (out u p.1) := by rw [← dist_adjust hu]; exact hp
      have h4 : u * ε1 ≤ dist p.2 (out u p.1) := by
        have h5 := mul_le_mul_of_nonneg_left h3 hu.le
        rwa [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul] at h5
      exact (g4.trans (min_le_right _ _)).trans h4
    have h6 : J k (Bad k) ≤ ENNReal.ofReal (δ k) := by
      have h3 : γs k = (γ k).map Prod.swap := if_pos ⟨g1, g2⟩
      have hDm : MeasurableSet {q : (Fin r → ℝ) × (Fin r → ℝ) | δ k ≤ dist q.2 q.1} :=
        measurableSet_le measurable_const (measurable_snd.dist measurable_fst)
      have h5 : J k (Bad k) = γs k {q | δ k ≤ dist q.2 q.1} := by
        rw [← hJ12 k, Measure.map_apply hpair hDm]
        rfl
      rw [h5, h3, Measure.map_apply measurable_swap hDm]
      exact g3
    refine (measure_mono hsub').trans (h6.trans (ENNReal.ofReal_le_ofReal ?_))
    exact g4.trans (min_le_left _ _)
  obtain ⟨D, hD, hWD⟩ := hesc κa hκa2 hinc hdis γe c1 c2 c3
  rw [hκaO] at hWD
  obtain ⟨S', D', q1, q2, q3⟩ := tighten hS (c := 0) (e := η) (η := η) (u := u) le_rfl
    (fun _ => rfl) h0 h1 h0.le le_rfl hD
  rw [zero_smul, sub_zero] at q2
  refine absurd ?_ (not_le.2 (hbad k S' D' q1 q2))
  have o1 : IsProbabilityMeasure (outputLaw (m + 1) S u D) := by
    unfold outputLaw
    have hDm : Measurable D := hD.meas.mono (before_le _ _ _) le_rfl
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  refine (W2_triangle _ (outputLaw (m + 1) S u D) _).trans ((add_le_add hWD q3).trans ?_)
  have e1 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [e1]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2)

end Access

#print axioms Access.cells_near_two
