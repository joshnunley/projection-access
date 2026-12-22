import Reach

/-! Orthonormal functions of the row data can be replaced by bounded uniformly continuous ones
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

/-- A bounded uniformly continuous function of the seed and of the coordinates in `P`. -/
structure Nice {K : ℕ} (P : Fin K → Prop) (g : Datum K → ℝ) : Prop where
  cont : UniformContinuous g
  bdd : ∃ M, ∀ x, |g x| ≤ M
  dep : ∀ s x y, (∀ l, P l → x l = y l) → g (s, x) = g (s, y)

section nice
variable {K : ℕ} {P : Fin K → Prop}

lemma nice_zero : Nice P (fun _ : Datum K => (0 : ℝ)) :=
  ⟨uniformContinuous_const, ⟨0, by simp⟩, fun _ _ _ _ => rfl⟩

lemma Nice.add {g h : Datum K → ℝ} (hg : Nice P g) (hh : Nice P h) :
    Nice P fun x => g x + h x := by
  obtain ⟨M, hM⟩ := hg.bdd
  obtain ⟨M', hM'⟩ := hh.bdd
  exact ⟨hg.cont.add hh.cont, ⟨M + M', fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hM' x))⟩,
    fun s x y h => by rw [hg.dep s x y h, hh.dep s x y h]⟩

lemma Nice.smul {g : Datum K → ℝ} (hg : Nice P g) (c : ℝ) : Nice P fun x => c * g x := by
  obtain ⟨M, hM⟩ := hg.bdd
  refine ⟨hg.cont.const_mul' c, ⟨|c| * M, fun x => ?_⟩, fun s x y h => by rw [hg.dep s x y h]⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

lemma Nice.mono {P' : Fin K → Prop} (hP : ∀ l, P l → P' l) {g : Datum K → ℝ} (hg : Nice P g) :
    Nice P' g := ⟨hg.cont, hg.bdd, fun s x y h => hg.dep s x y fun l hl => h l (hP l hl)⟩

lemma Nice.memLp {g : Datum K → ℝ} (hg : Nice P g) : MemLp g 2 (datum K) := by
  obtain ⟨M, hM⟩ := hg.bdd
  exact MemLp.of_bound hg.cont.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa using hM x)

/-- Classes of such functions. -/
noncomputable def niceSpace (P : Fin K → Prop) : Submodule ℝ (Lp ℝ 2 (datum K)) where
  carrier := {F | ∃ g, Nice P g ∧ F =ᵐ[datum K] g}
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

lemma niceSpace_mono {P' : Fin K → Prop} (hP : ∀ l, P l → P' l) : niceSpace P ≤ niceSpace P' := by
  rintro F ⟨g, hg, h⟩
  exact ⟨g, hg.mono hP, h⟩

lemma compact_approx (ρ : Measure (Datum K)) [IsProbabilityMeasure ρ] {ψ : Datum K → ℝ}
    (h : MemLp ψ 2 ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : Datum K → ℝ, HasCompactSupport g ∧ eLpNorm (ψ - g) 2 ρ ≤ ε ∧ Continuous g := by
  have hreg : ρ.Regular := inferInstance
  obtain ⟨g, h1, h2, h3, -⟩ := h.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε
  exact ⟨g, h1, h2, h3⟩

/-- Square integrable functions of the seed and of the coordinates in `P` are limits of
bounded uniformly continuous ones. -/
theorem nice_dense {ψ : Datum K → ℝ} (hψ : MemLp ψ 2 (datum K))
    (hdep : ∀ s x y, (∀ l, P l → x l = y l) → ψ (s, x) = ψ (s, y)) (hm : Measurable ψ) :
    hψ.toLp ψ ∈ closure (niceSpace P : Set (Lp ℝ 2 (datum K))) := by
  classical
  let mask : Datum K → Datum K := fun x => (x.1, fun l => if P l then x.2 l else 0)
  have hmu : UniformContinuous mask := by
    refine uniformContinuous_fst.prodMk (uniformContinuous_pi.2 fun l => ?_)
    by_cases h : P l
    · simp only [if_pos h]
      exact (Pi.uniformContinuous_proj _ l).comp uniformContinuous_snd
    · simp only [if_neg h]; exact uniformContinuous_const
  have hmm : Measurable mask := hmu.continuous.measurable
  have e : ψ ∘ mask = ψ := by
    funext x
    exact hdep _ _ _ fun l hl => by simp [hl]
  have hρ : IsProbabilityMeasure ((datum K).map mask) :=
    Measure.isProbabilityMeasure_map hmm.aemeasurable
  have h1 : MemLp ψ 2 ((datum K).map mask) := by
    rw [memLp_map_measure_iff hm.aestronglyMeasurable hmm.aemeasurable, e]; exact hψ
  refine EMetric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨ε', hε', hlt⟩ := exists_between hε
  obtain ⟨g, hg1, hg2, hg3⟩ := compact_approx ((datum K).map mask) h1 hε'.ne'
  have hn : Nice P (g ∘ mask) := by
    refine ⟨(hg1.uniformContinuous_of_continuous hg3).comp hmu, ?_, fun s x y h => ?_⟩
    · obtain ⟨C, hC⟩ := hg1.exists_bound_of_continuous hg3
      exact ⟨C, fun x => by simpa using hC (mask x)⟩
    · simp only [Function.comp_apply, mask]
      congr 2
      funext l
      split_ifs with hl
      · exact h l hl
      · rfl
  refine ⟨hn.memLp.toLp _, ⟨_, hn, hn.memLp.coeFn_toLp⟩, ?_⟩
  rw [Lp.edist_toLp_toLp]
  have h2 : ψ - g ∘ mask = (ψ - g) ∘ mask := by
    funext x
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [← congrFun e x]; rfl
  rw [h2, ← eLpNorm_map_measure (hm.aestronglyMeasurable.sub hg3.aestronglyMeasurable)
    hmm.aemeasurable]
  exact hg2.trans_lt hlt

end nice

end Access

#print axioms Access.approx_frame
#print axioms Access.nice_dense
