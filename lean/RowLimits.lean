import CoarseRows
import Triangle
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak limits of rows with bounded second moments, and the output law of a delayed displacement
close to rows which satisfy the bounds of a schedule. -/

-- Copied from the empty-bands companion, commit 454d7fe, lean/RegionCompact.lean. Only the lemmas used by
-- the one-schedule theorem are kept, so the projection pursuit library is not needed.

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed probe W2 region outputs outputLaw elen elen_sq
  exists_cost)

variable {r : ℕ} {u : ℝ}

-- `len_two`, `continuous_len`, `dist_le_len` and `weak_tendsto` are from lean/Compact.lean of the
-- same commit.
lemma continuous_len : Continuous fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop

lemma len_two (v w : Fin r → ℝ) : (v + w) ⬝ᵥ (v + w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - w i)]

lemma dist_le_len (x y : Fin r → ℝ) : dist x y ≤ √((x - y) ⬝ᵥ (x - y)) := by
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- Quadratic convergence implies weak convergence. -/
lemma weak_tendsto {μ : ℕ → ProbabilityMeasure (Fin r → ℝ)} {ν : ProbabilityMeasure (Fin r → ℝ)}
    (h : Tendsto (fun k => W2 (μ k : Measure (Fin r → ℝ)) ν) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * L + 1) / 2 with hδ
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hδ0 : 0 < δ := by positivity
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) (ENNReal.ofReal (δ / 2))
    (by simpa using hδ0)] with k hk
  obtain ⟨γ, h1, h2, h3⟩ := exists_cost
    (hk.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ0).2 (half_lt_self hδ0)))
  have hγ : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have h5 := measure_univ (μ := (μ k : Measure (Fin r → ℝ)))
    rwa [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h5
  let s : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => (p.1 - p.2) ⬝ᵥ (p.1 - p.2)
  have hsc : Continuous s := continuous_len.comp (continuous_fst.sub continuous_snd)
  have hs0 : ∀ p, 0 ≤ s p := fun p => Access.Exposure.dot_self_nonneg _
  have h4 : ∫⁻ p, ENNReal.ofReal (s p) ∂γ < ENNReal.ofReal (δ ^ 2) := by
    have h5 := ENNReal.rpow_lt_rpow h3 (z := 2) (by norm_num)
    rw [Access.cost, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hδ0.le (by norm_num), Real.rpow_two] at h5
    simpa only [elen_sq] using h5
  have h5 : Integrable s γ := ⟨hsc.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hs0)]
    exact h4.trans ENNReal.ofReal_lt_top⟩
  have h6 : ∫ p, s p ∂γ ≤ δ ^ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h5 (Eventually.of_forall hs0)] at h4
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h4).le
  have hfc : Continuous f := hL.continuous
  have hbd : ∀ x, ‖f x‖ ≤ ‖f 0‖ + C := fun x => by
    have h7 := hC x 0
    rw [Real.dist_eq] at h7
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h8 := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have i1 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => f p.1) γ :=
    (integrable_const (‖f 0‖ + C)).mono' (hfc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hbd _)
  have i2 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => f p.2) γ :=
    (integrable_const (‖f 0‖ + C)).mono' (hfc.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => hbd _)
  have e1 : ∫ x, f x ∂(μ k : Measure (Fin r → ℝ)) = ∫ p, f p.1 ∂γ := by
    rw [← h1, integral_map measurable_fst.aemeasurable hfc.aestronglyMeasurable]
  have e2 : ∫ x, f x ∂(ν : Measure (Fin r → ℝ)) = ∫ p, f p.2 ∂γ := by
    rw [← h2, integral_map measurable_snd.aemeasurable hfc.aestronglyMeasurable]
  have h7 : ∀ p, |f p.1 - f p.2| ≤ L * (δ + δ⁻¹ * s p) := fun p => by
    have h8 := hL.dist_le_mul p.1 p.2
    rw [Real.dist_eq] at h8
    refine h8.trans (mul_le_mul_of_nonneg_left ((dist_le_len _ _).trans ?_) hL0)
    refine Real.sqrt_le_iff.2 ⟨by have := hs0 p; positivity, ?_⟩
    have h9 : 0 ≤ δ⁻¹ * s p := by have := hs0 p; positivity
    have h10 : s p = δ * (δ⁻¹ * s p) := by field_simp
    change s p ≤ _
    nlinarith [sq_nonneg (δ - δ⁻¹ * s p)]
  rw [Real.dist_eq, e1, e2, ← integral_sub i1 i2]
  calc |∫ p, (f p.1 - f p.2) ∂γ| ≤ ∫ p, |f p.1 - f p.2| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ p, L * (δ + δ⁻¹ * s p) ∂γ := integral_mono (i1.sub i2).abs
        (((integrable_const _).add (h5.const_mul _)).const_mul _) h7
    _ = L * (δ + δ⁻¹ * ∫ p, s p ∂γ) := by
        rw [integral_const_mul, integral_add (integrable_const _) (h5.const_mul _),
          integral_const_mul]
        simp
    _ ≤ L * (δ + δ⁻¹ * δ ^ 2) := by gcongr
    _ = 2 * L * δ := by field_simp; ring
    _ < ε := by
        have h9 : (2 * L + 1) * (2 * δ) = ε := by rw [hδ]; field_simp
        nlinarith

/-- Matrices between zero and the identity have a limit along an ultrafilter. -/
lemma matrix_limit {α : Type*} (l : Ultrafilter α) {A : α → Matrix (Fin r) (Fin r) ℝ}
    (h0 : ∀ k, (A k).PosSemidef) (h1 : ∀ k, (1 - A k).PosSemidef) :
    ∃ B, Tendsto A l (𝓝 B) := by
  have h : ∀ i j, ∃ b, Tendsto (fun k => A k i j) l (𝓝 b) := fun i j => by
    obtain ⟨b, -, hb⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (l.map fun k => A k i j) (by
        rw [le_principal_iff]
        exact mem_map.2 (Eventually.of_forall fun k =>
          abs_le.1 (Access.entry_le (h0 k) (h1 k) i j)))
    exact ⟨b, hb⟩
  choose B hB using h
  exact ⟨B, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hB i j⟩

lemma form_tendsto {α : Type*} {l : Filter α} {A : α → Matrix (Fin r) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ} (h : Tendsto A l (𝓝 B)) (a : Fin r → ℝ) :
    Tendsto (fun k => a ⬝ᵥ A k *ᵥ a) l (𝓝 (a ⬝ᵥ B *ᵥ a)) := by
  have hc : Continuous fun M : Matrix (Fin r) (Fin r) ℝ => a ⬝ᵥ M *ᵥ a :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact (hc.tendsto B).comp h

lemma psd_limit {α : Type*} {l : Filter α} [NeBot l] {A : α → Matrix (Fin r) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ} (h : Tendsto A l (𝓝 B)) (h0 : ∀ k, (A k).PosSemidef) :
    B.PosSemidef := by
  refine Access.Gauge.psd_of_form ?_ fun a =>
    ge_of_tendsto (form_tendsto h a) (Eventually.of_forall fun k => form_nonneg (h0 k) a)
  have h1 : Tendsto (fun k => (A k)ᵀ) l (𝓝 Bᵀ) := (continuous_id.matrix_transpose.tendsto B).comp h
  refine tendsto_nhds_unique (h1.congr fun k => ?_) h
  have h2 : (A k)ᴴ = A k := (h0 k).isHermitian
  rwa [conjTranspose_eq_transpose_of_trivial] at h2

/-- Rows with bounded second moments, whose outputs converge weakly, have a weak limit with the
limiting output. Means of cosines converge, and bounds on second moments are kept. -/
lemma rows_converge {α : Type*} (l : Ultrafilter α) {n : ℕ} {Ω : α → Type}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {R : ∀ k, Ω k → Access.Rows r n} (hR : ∀ k, Measurable (R k)) (h2 : ∀ k, MemLp (R k) 2 (P k))
    {M : ℝ} (hM : ∀ k, ∫ p, ‖R k p‖ ^ 2 ∂(P k) ≤ M) {μ : α → ProbabilityMeasure (Fin r → ℝ)}
    {ν : ProbabilityMeasure (Fin r → ℝ)} (h : Tendsto μ l (𝓝 ν))
    (hout : ∀ k, (μ k : Measure (Fin r → ℝ)) = (P k).map fun p => Access.out u (R k p)) :
    ∃ ρ : ProbabilityMeasure (Access.Rows r n),
      MemLp (fun x => x) 2 (ρ : Measure (Access.Rows r n)) ∧
      (ρ : Measure (Access.Rows r n)).map (Access.out u) = ν ∧
      (∀ f : Access.Rows r n → ℝ, Continuous f →
        Tendsto (fun k => ∫ p, Real.cos (f (R k p)) ∂(P k)) l
          (𝓝 (∫ x, Real.cos (f x) ∂(ρ : Measure (Access.Rows r n))))) ∧
      ∀ F : Access.Rows r n → Fin r → ℝ, Continuous F →
        (∀ k, MemLp (fun p => F (R k p)) 2 (P k)) → ∀ (a : Fin r → ℝ) (A : ℝ),
        (∀ᶠ k in l, ∫ p, (a ⬝ᵥ F (R k p)) ^ 2 ∂(P k) ≤ A) →
        ∫ x, (a ⬝ᵥ F x) ^ 2 ∂(ρ : Measure (Access.Rows r n)) ≤ A := by
  let κ : α → ProbabilityMeasure (Access.Rows r n) := fun k =>
    ⟨(P k).map (R k), Measure.isProbabilityMeasure_map (hR k).aemeasurable⟩
  have hint : ∀ k {F : Access.Rows r n → ℝ}, Continuous F →
      ∫ x, F x ∂(κ k : Measure (Access.Rows r n)) = ∫ p, F (R k p) ∂(P k) :=
    fun k F hF => integral_map (hR k).aemeasurable hF.aestronglyMeasurable
  have hi : ∀ k, Integrable (fun x : Access.Rows r n => ‖x‖ ^ 2) (κ k : Measure _) := fun k =>
    (integrable_map_measure (by fun_prop) (hR k).aemeasurable).2
      ((h2 k).integrable_norm_pow two_ne_zero)
  have hM' : ∀ k, ∫ x, ‖x‖ ^ 2 ∂(κ k : Measure (Access.Rows r n)) ≤ M := fun k =>
    (hint k (by fun_prop)).trans_le (hM k)
  obtain ⟨ρ, hρ⟩ := Access.limit_exists l hi hM'
  refine ⟨ρ, ?_, ?_, fun f hf => ?_, fun F hF hF2 a A hA => ?_⟩
  · have h1 := (Access.weak_le hρ (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => sq_nonneg _) hi
      (Eventually.of_forall hM')).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h1
  · have hco : Continuous (Access.out u : Access.Rows r n → Fin r → ℝ) := by
      unfold Access.out Access.incr Access.disp; fun_prop
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous κ ρ hρ hco
    have h3 : ∀ k, (κ k).map hco.aemeasurable = μ k := fun k => by
      refine Subtype.ext ?_
      change ((P k).map (R k)).map (Access.out u) = μ k
      rw [Measure.map_map hco.measurable (hR k), hout k]
      rfl
    have h4 : ρ.map hco.aemeasurable = ν := tendsto_nhds_unique (h1.congr h3) h
    rw [← h4]
    rfl
  · let F : BoundedContinuousFunction (Access.Rows r n) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (f x))
        (Real.continuous_cos.comp hf) 1 fun x => by simpa using Real.abs_cos_le_one _
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F).congr fun k => ?_
    exact hint k (Real.continuous_cos.comp hf)
  · have hc : Continuous fun x => (a ⬝ᵥ F x) ^ 2 := by unfold dotProduct; fun_prop
    refine (Access.weak_le hρ hc (fun x => sq_nonneg _) (fun k => ?_)
      (hA.mono fun k hk => (hint k hc).trans_le hk)).2
    exact (integrable_map_measure hc.aestronglyMeasurable (hR k).aemeasurable).2
      (Access.memLp_dotProduct (hF2 k) a).integrable_sq

/-- Rows with independent blocks and the bounds of a schedule, up to `e`, have an output close to
that of a delayed displacement. -/
lemma near_of_rows {m : ℕ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ} (hT : Schedule (m + 1) T) {e : ℝ}
    (he0 : 0 < e) (he1 : e < 1) {ρ : Measure (Access.Rows r (m + 1))} [IsProbabilityMeasure ρ]
    (h2 : MemLp (fun x => x) 2 ρ)
    (htest : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ),
      ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂ρ =
        Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2) * ∫ x, Real.cos (θ + probe j s t x) ∂ρ)
    (hZ : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ Access.incr x) ^ 2 ∂ρ ≤ a ⬝ᵥ a)
    (hD : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ Access.disp x) ^ 2 ∂ρ ≤ a ⬝ᵥ a + e / 2 * (a ⬝ᵥ a))
    (hres : ∀ i < m, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ ≤
        a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν ∈ outputs r u, W2 (ρ.map (Access.out u)) ν ≤
      ENNReal.ofReal (δ + √(e * (r * (6 + 8 * u ^ 2)))) := by
  have h0 := fun a : Fin r → ℝ => mul_nonneg he0.le (Access.Exposure.dot_self_nonneg a)
  have h := Access.limit_loose hT (c := 0) (e := e) u le_rfl he0 (Ultrafilter.of (atTop : Filter ℕ))
    (fun _ => ρ) (M := ∫ x, ‖x‖ ^ 2 ∂ρ) (fun _ => h2) (fun _ => le_rfl)
    (fun j s t v θ _ => by rw [htest, sub_self]; exact tendsto_const_nhds)
    (fun ε hε => Eventually.of_forall fun _ a => by
      have := mul_nonneg hε.le (Access.Exposure.dot_self_nonneg a)
      linarith [hZ a])
    (Eventually.of_forall fun _ a => by
      rw [zero_smul, sub_zero, one_mulVec]
      linarith [hD a])
    (fun i hi => Eventually.of_forall fun _ a => hres i hi a) hδ
  obtain ⟨-, D₁, hD₁, hn⟩ := h.exists
  obtain ⟨T', D₂, hT', hD₂, hn'⟩ := Access.tighten hT (u := u) le_rfl (fun _ => rfl)
    he0 he1 he0.le le_rfl hD₁
  rw [zero_smul, sub_zero] at hD₂
  have hm : Measurable D₁ := hD₁.meas.mono (Access.before_le r _ _) le_rfl
  have hp : IsProbabilityMeasure (outputLaw (m + 1) T u D₁) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine ⟨_, ⟨m + 1, T', D₂, hT', hD₂, rfl⟩, (Access.W2_triangle _ _ _).trans
    ((add_le_add hn hn').trans (le_of_eq ?_))⟩
  rw [← ENNReal.ofReal_add hδ.le (Real.sqrt_nonneg _)]

end Band

#print axioms Band.near_of_rows
