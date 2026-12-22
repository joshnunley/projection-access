import Reach

/-! Orthonormal functions of the seed and the increments can be replaced by bounded uniformly continuous ones
of the same arguments, still orthonormal and as close as desired. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

namespace Access

open Exposure

/-- Orthonormal vectors in the closures of increasing subspaces are near orthonormal vectors
of these subspaces. Vectors equal to zero are kept. -/
theorem approx_frame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V : ℕ → Submodule ℝ H} (hV : Monotone V) {ψ : ℕ → H} (h1 : ∀ t, ψ t = 0 ∨ ‖ψ t‖ = 1)
    (h2 : ∀ s t, s ≠ t → ⟪ψ s, ψ t⟫_ℝ = 0) (h3 : ∀ t, ψ t ∈ closure (V t : Set H)) (N : ℕ) :
    ∀ η > 0, ∃ φ : ℕ → H, (∀ t, φ t ∈ V t) ∧ (∀ t, φ t = 0 ∨ ‖φ t‖ = 1) ∧
      (∀ s t, s ≠ t → ⟪φ s, φ t⟫_ℝ = 0) ∧ (∀ t, ψ t = 0 ∨ N ≤ t → φ t = 0) ∧
      (∀ t < N, ψ t ≠ 0 → φ t ≠ 0) ∧ ∀ t < N, ‖φ t - ψ t‖ ≤ η := by
  induction N with
  | zero =>
    intro η _
    exact ⟨fun _ => 0, fun t => (V t).zero_mem, fun _ => Or.inl rfl, fun _ _ _ => by simp,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    intro η hη
    by_cases h0 : ψ N = 0
    · obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := ih η hη
      refine ⟨φ, a1, a2, a3, fun t ht => a4 t ?_, fun t ht h => ?_, fun t ht => ?_⟩
      · exact ht.imp_right fun h => by omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | rfl
        · exact a5 t h' h
        · exact absurd h0 h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | rfl
        · exact a6 t h'
        · rw [a4 t (Or.inl h0), h0]; simpa using hη.le
    have hu : ‖ψ N‖ = 1 := (h1 N).resolve_left h0
    set β := min (1 / 4) (η / 2) with hβ
    have hβ0 : 0 < β := by positivity
    set η' := β / (1 + 3 * N) with hη'
    have hη0 : 0 < η' := by positivity
    have hη1 : η' * (1 + 3 * N) = β := by rw [hη']; field_simp
    have hη2 : η' ≤ 1 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h4 : β ≤ 1 / 4 := min_le_left _ _
      nlinarith
    obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := ih η' hη0
    obtain ⟨χ, hχ, hd⟩ := Metric.mem_closure_iff.1 (h3 N) η' hη0
    rw [dist_comm, dist_eq_norm] at hd
    have hχn : ‖χ‖ ≤ 2 := by
      calc ‖χ‖ = ‖(χ - ψ N) + ψ N‖ := by rw [sub_add_cancel]
        _ ≤ ‖χ - ψ N‖ + ‖ψ N‖ := norm_add_le _ _
        _ ≤ 2 := by rw [hu]; linarith
    have hψ1 : ∀ t, ‖ψ t‖ ≤ 1 := fun t => by
      rcases h1 t with h | h
      · rw [h]; simp
      · exact h.le
    have hφ1 : ∀ t, ‖φ t‖ ≤ 1 := fun t => by
      rcases a2 t with h | h
      · rw [h]; simp
      · exact h.le
    have hc : ∀ t < N, |⟪φ t, χ⟫_ℝ| ≤ 3 * η' := by
      intro t ht
      have e : ⟪φ t, χ⟫_ℝ = ⟪φ t - ψ t, χ⟫_ℝ + ⟪ψ t, χ - ψ N⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right, h2 t N ht.ne]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have e1 := (abs_real_inner_le_norm (φ t - ψ t) χ).trans
        (mul_le_mul (a6 t ht) hχn (norm_nonneg _) hη0.le)
      have e2 := (abs_real_inner_le_norm (ψ t) (χ - ψ N)).trans
        (mul_le_mul (hψ1 t) hd.le (norm_nonneg _) zero_le_one)
      linarith
    set z := χ - ∑ t ∈ Finset.range N, ⟪φ t, χ⟫_ℝ • φ t with hz
    have hzV : z ∈ V N := (V N).sub_mem hχ ((V N).sum_mem fun t ht =>
      (V N).smul_mem _ (hV (Finset.mem_range.1 ht).le (a1 t)))
    have hzd : ‖z - ψ N‖ ≤ β := by
      have e : z - ψ N = (χ - ψ N) - ∑ t ∈ Finset.range N, ⟪φ t, χ⟫_ℝ • φ t := by rw [hz]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖∑ t ∈ Finset.range N, ⟪φ t, χ⟫_ℝ • φ t‖ ≤ ∑ _t ∈ Finset.range N, 3 * η' := by
        refine norm_sum_le_of_le _ fun t ht => ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |⟪φ t, χ⟫_ℝ| * ‖φ t‖ ≤ 3 * η' * 1 :=
              mul_le_mul (hc t (Finset.mem_range.1 ht)) (hφ1 t) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e1
      rw [← hη1]
      linarith
    have hzo : ∀ t < N, ⟪φ t, z⟫_ℝ = 0 := by
      intro t ht
      rw [hz, inner_sub_right, inner_sum, Finset.sum_eq_single t]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq]
        rcases a2 t with h | h
        · rw [h]; simp
        · rw [h]; ring
      · intro s _ hs
        rw [inner_smul_right, a3 t s hs.symm, mul_zero]
      · exact fun h => absurd (Finset.mem_range.2 ht) h
    have hzn : |1 - ‖z‖| ≤ β := by
      rw [← hu, abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans hzd
    have hz0 : 0 < ‖z‖ := by
      have := (abs_le.1 hzn).2
      have h4 : β ≤ 1 / 4 := min_le_left _ _
      linarith
    have hnew : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne']
    have ho : ∀ t, t ≠ N → ⟪φ t, ‖z‖⁻¹ • z⟫_ℝ = 0 := by
      intro t ht
      rcases lt_or_gt_of_ne ht with h | h
      · rw [inner_smul_right, hzo t h, mul_zero]
      · rw [a4 t (Or.inr h.le), inner_zero_left]
    refine ⟨Function.update φ N (‖z‖⁻¹ • z), fun t => ?_, fun t => ?_, fun s t hst => ?_,
      fun t ht => ?_, fun t ht h => ?_, fun t ht => ?_⟩
    · rcases eq_or_ne t N with rfl | h
      · rw [Function.update_self]; exact (V t).smul_mem _ hzV
      · rw [Function.update_of_ne h]; exact a1 t
    · rcases eq_or_ne t N with rfl | h
      · rw [Function.update_self]; exact Or.inr hnew
      · rw [Function.update_of_ne h]; exact a2 t
    · rcases eq_or_ne s N with rfl | hs
      · rw [Function.update_self, Function.update_of_ne hst.symm, real_inner_comm]
        exact ho t hst.symm
      · rw [Function.update_of_ne hs]
        rcases eq_or_ne t N with rfl | ht
        · rw [Function.update_self]; exact ho s hs
        · rw [Function.update_of_ne ht]; exact a3 s t hst
    · have h : t ≠ N := by
        rintro rfl
        exact ht.elim h0 fun h => by omega
      rw [Function.update_of_ne h]
      exact a4 t (ht.imp_right fun h => by omega)
    · rcases eq_or_ne t N with rfl | h'
      · rw [Function.update_self]
        intro h4
        rw [h4, norm_zero] at hnew
        exact zero_ne_one hnew
      · rw [Function.update_of_ne h']; exact a5 t (by omega) h
    · rcases eq_or_ne t N with rfl | h'
      · rw [Function.update_self]
        have e : ‖‖z‖⁻¹ • z - z‖ = |1 - ‖z‖| := by
          have e1 : ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z := by rw [sub_smul, one_smul]
          rw [e1, norm_smul, Real.norm_eq_abs, ← abs_of_pos hz0, ← abs_mul, abs_of_pos hz0,
            sub_mul, inv_mul_cancel₀ hz0.ne', one_mul]
        calc ‖‖z‖⁻¹ • z - ψ t‖ = ‖(‖z‖⁻¹ • z - z) + (z - ψ t)‖ := by rw [sub_add_sub_cancel]
          _ ≤ β + β := (norm_add_le _ _).trans (add_le_add (e.trans_le hzn) hzd)
          _ ≤ η := by have : β ≤ η / 2 := min_le_right _ _; linarith
      · rw [Function.update_of_ne h']
        refine (a6 t (by omega)).trans ?_
        have h4 : β ≤ η / 2 := min_le_right _ _
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith

/-- A bounded Lipschitz function of the seed and of the first `t` increments. -/
structure Nice {r J : ℕ} (t : ℕ) (g : Input r J → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K g
  bdd : ∃ M, ∀ x, |g x| ≤ M
  dep : ∀ s x y, (∀ j : Fin J, j.1 < t → x j = y j) → g (s, x) = g (s, y)

/-- A bounded uniformly continuous function is uniformly close to a bounded Lipschitz one. -/
lemma lipschitz_approx {X : Type*} [PseudoMetricSpace X] {g : X → ℝ} (hg : UniformContinuous g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ h : X → ℝ, (∃ K, LipschitzWith K h) ∧ (∀ x, |h x| ≤ C) ∧ ∀ x, |g x - h x| ≤ η := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨g, ⟨0, LipschitzWith.of_dist_le_mul fun x => (hX.false x).elim⟩, hC,
      fun x => (hX.false x).elim⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1 hg η hη
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * C + 1) / δ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have Kδ : K * δ = 2 * C + 1 := by rw [hK]; field_simp
  have low : ∀ x y, -C ≤ g y + K * dist x y := fun x y => by
    have := (abs_le.1 (hC y)).1
    have := mul_nonneg K0 (dist_nonneg (x := x) (y := y))
    linarith
  have bdd : ∀ x, BddBelow (Set.range fun y => g y + K * dist x y) := fun x =>
    ⟨-C, fun _ ⟨y, hy⟩ => hy ▸ low x y⟩
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨h, hh⟩ : ∃ h : X → ℝ, h = fun x => ⨅ y, g y + K * dist x y := ⟨_, rfl⟩
  have up : ∀ x y, h x ≤ g y + K * dist x y := fun x y => by
    rw [hh]; exact ciInf_le (bdd x) y
  have self : ∀ x, h x ≤ g x := fun x => by simpa using up x x
  have down : ∀ x, -C ≤ h x := fun x => by rw [hh]; exact le_ciInf (low x)
  refine ⟨h, ⟨⟨K, K0⟩, LipschitzWith.of_le_add_mul ⟨K, K0⟩ fun x x' => ?_⟩, fun x => ?_,
    fun x => ?_⟩
  · change h x ≤ h x' + K * dist x x'
    have : h x - K * dist x x' ≤ h x' := by
      conv_rhs => rw [hh]
      refine le_ciInf fun y => ?_
      have h1 := up x y
      have h2 := mul_le_mul_of_nonneg_left (dist_triangle x x' y) K0
      rw [mul_add] at h2
      linarith
    linarith
  · exact abs_le.2 ⟨down x, (self x).trans (abs_le.1 (hC x)).2⟩
  · have near : g x - η ≤ h x := by
      rw [hh]
      refine le_ciInf fun y => ?_
      by_cases hd : dist x y < δ
      · have h1 := hgδ hd
        rw [Real.dist_eq] at h1
        have := (abs_lt.1 h1).2
        have := mul_nonneg K0 (dist_nonneg (x := x) (y := y))
        linarith
      · have h1 := mul_le_mul_of_nonneg_left (not_lt.1 hd) K0
        have := (abs_le.1 (hC x)).2
        have := (abs_le.1 (hC y)).1
        linarith
    rw [abs_le]
    exact ⟨by linarith [self x], by linarith⟩

section nice
variable {r J t : ℕ}

lemma Nice.cont {g : Input r J → ℝ} (hg : Nice t g) : UniformContinuous g := by
  obtain ⟨K, h⟩ := hg.lip
  exact h.uniformContinuous

lemma nice_zero : Nice t (fun _ : Input r J => (0 : ℝ)) :=
  ⟨⟨0, LipschitzWith.const 0⟩, ⟨0, by simp⟩, fun _ _ _ _ => rfl⟩

lemma Nice.add {g h : Input r J → ℝ} (hg : Nice t g) (hh : Nice t h) :
    Nice t fun x => g x + h x := by
  obtain ⟨M, hM⟩ := hg.bdd
  obtain ⟨M', hM'⟩ := hh.bdd
  obtain ⟨K, hK⟩ := hg.lip
  obtain ⟨K', hK'⟩ := hh.lip
  exact ⟨⟨K + K', hK.add hK'⟩, ⟨M + M', fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hM' x))⟩,
    fun s x y h => by rw [hg.dep s x y h, hh.dep s x y h]⟩

lemma Nice.smul {g : Input r J → ℝ} (hg : Nice t g) (c : ℝ) : Nice t fun x => c * g x := by
  obtain ⟨M, hM⟩ := hg.bdd
  obtain ⟨K, hK⟩ := hg.lip
  refine ⟨⟨_, (lipschitzWith_smul c).comp hK⟩, ⟨|c| * M, fun x => ?_⟩,
    fun s x y h => by rw [hg.dep s x y h]⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

lemma Nice.mono {t' : ℕ} (ht : t ≤ t') {g : Input r J → ℝ} (hg : Nice t g) :
    Nice t' g := ⟨hg.lip, hg.bdd, fun s x y h => hg.dep s x y fun j hj => h j (hj.trans_le ht)⟩

variable (ρ : Measure (Input r J)) [IsProbabilityMeasure ρ]

lemma Nice.memLp {g : Input r J → ℝ} (hg : Nice t g) : MemLp g 2 ρ := by
  obtain ⟨M, hM⟩ := hg.bdd
  exact MemLp.of_bound hg.cont.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa using hM x)

/-- Classes of such functions. -/
noncomputable def niceSpace (t : ℕ) : Submodule ℝ (Lp ℝ 2 ρ) where
  carrier := {F | ∃ g, Nice t g ∧ F =ᵐ[ρ] g}
  zero_mem' := ⟨_, nice_zero, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro F G ⟨f, hf, h1⟩ ⟨g, hg, h2⟩
    refine ⟨_, hf.add hg, ?_⟩
    filter_upwards [Lp.coeFn_add F G, h1, h2] with x a b c
    rw [a, Pi.add_apply, b, c]
  smul_mem' := by
    rintro c F ⟨f, hf, h1⟩
    refine ⟨_, hf.smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c F, h1] with x a b
    rw [a, Pi.smul_apply, b, smul_eq_mul]

omit [IsProbabilityMeasure ρ] in
lemma niceSpace_mono : Monotone (niceSpace ρ) := by
  rintro t t' h F ⟨g, hg, h'⟩
  exact ⟨g, hg.mono h, h'⟩

lemma compact_approx {ψ : Input r J → ℝ} (h : MemLp ψ 2 ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : Input r J → ℝ, HasCompactSupport g ∧ eLpNorm (ψ - g) 2 ρ ≤ ε ∧ Continuous g := by
  have hreg : ρ.Regular := inferInstance
  obtain ⟨g, h1, h2, h3, -⟩ := h.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε
  exact ⟨g, h1, h2, h3⟩

/-- Square integrable functions of the seed and of the first increments are limits of
bounded uniformly continuous ones. -/
theorem nice_dense {ψ : Input r J → ℝ} (hψ : MemLp ψ 2 ρ)
    (hdep : ∀ s x y, (∀ j : Fin J, j.1 < t → x j = y j) → ψ (s, x) = ψ (s, y))
    (hm : Measurable ψ) : hψ.toLp ψ ∈ closure (niceSpace ρ t : Set (Lp ℝ 2 ρ)) := by
  let mask : Input r J → Input r J := fun x => (x.1, fun j => if j.1 < t then x.2 j else 0)
  have hmu : LipschitzWith 1 mask := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    refine max_le_max le_rfl ((dist_pi_le_iff dist_nonneg).2 fun j => ?_)
    simp only [mask]
    split_ifs
    · exact dist_le_pi_dist x.2 y.2 j
    · rw [dist_self]; exact dist_nonneg
  have hmm : Measurable mask := hmu.continuous.measurable
  have e : ψ ∘ mask = ψ := by
    funext x
    exact hdep _ _ _ fun j hj => by simp [hj]
  have hρ : IsProbabilityMeasure (ρ.map mask) :=
    Measure.isProbabilityMeasure_map hmm.aemeasurable
  have h1 : MemLp ψ 2 (ρ.map mask) := by
    rw [memLp_map_measure_iff hm.aestronglyMeasurable hmm.aemeasurable, e]; exact hψ
  refine EMetric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨ε', hε', hlt⟩ := exists_between hε
  have htop : ε' ≠ ⊤ := ne_top_of_lt hlt
  have half : ε' / 2 ≠ 0 := by simpa using hε'.ne'
  obtain ⟨g, hg1, hg2, hg3⟩ := compact_approx (ρ.map mask) h1 half
  obtain ⟨C, hC⟩ := hg1.exists_bound_of_continuous hg3
  have hη : 0 < (ε' / 2).toReal :=
    ENNReal.toReal_pos half (ENNReal.div_ne_top htop two_ne_zero)
  obtain ⟨h, ⟨K, hK⟩, hbd, hclose⟩ := lipschitz_approx (hg1.uniformContinuous_of_continuous hg3)
    (fun x => by simpa using hC x) hη
  have hn : Nice t (h ∘ mask) := by
    refine ⟨⟨_, hK.comp hmu⟩, ⟨C, fun x => hbd (mask x)⟩, fun s x y h' => ?_⟩
    · simp only [Function.comp_apply, mask]
      congr 2
      funext j
      split_ifs with hj
      · exact h' j hj
      · rfl
  refine ⟨(hn.memLp ρ).toLp _, ⟨_, hn, (hn.memLp ρ).coeFn_toLp⟩, ?_⟩
  rw [Lp.edist_toLp_toLp]
  have h2 : ψ - h ∘ mask = (ψ - h) ∘ mask := by
    funext x
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [← congrFun e x]; rfl
  have hhm : Measurable h := hK.continuous.measurable
  rw [h2, ← eLpNorm_map_measure (hm.sub hhm).aestronglyMeasurable hmm.aemeasurable]
  have h3 : eLpNorm (g - h) 2 (ρ.map mask) ≤ ε' / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := (ε' / 2).toReal)
      (Eventually.of_forall fun x => by simpa using hclose x)).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top htop two_ne_zero)]
  have h4 : ψ - h = (ψ - g) + (g - h) := by abel
  rw [h4]
  refine (eLpNorm_add_le (hm.aestronglyMeasurable.sub hg3.aestronglyMeasurable)
    (hg3.aestronglyMeasurable.sub hhm.aestronglyMeasurable) one_le_two).trans_lt ?_
  refine (add_le_add hg2 h3).trans_lt ?_
  rwa [ENNReal.add_halves]

end nice

end Access

#print axioms Access.approx_frame
#print axioms Access.nice_dense
