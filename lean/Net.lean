import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite nets of exponential size in a Euclidean ball, and norms of linear maps on a net. -/

open MeasureTheory Metric Module Set
open scoped ENNReal

namespace Access.Exposure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Volume bound for separated points of a ball. -/
lemma card_separated {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ R)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → θ ≤ ‖c - d‖) :
    (s.card : ℝ) ≤ (1 + 2 * R / θ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := θ / 2
  let ρ : ℝ := R + θ / 2
  have hδ : 0 < δ := by positivity
  have hρ : 0 < ρ := by positivity
  set A := ⋃ c ∈ s, ball (c : E) δ with hA
  have D : Set.Pairwise (s : Set E) (Function.onFun Disjoint fun c => ball (c : E) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := h c hc d hd hcd
    have e : δ + δ = θ := by simp only [δ]; ring
    rwa [e]
  have hsub : A ⊆ ball (0 : E) ρ := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    have := hs x hx
    simp only [δ, ρ]; linarith
  have h1 : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) := by
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
          rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) ρ) := measure_mono hsub
      _ = _ := by rw [μ.addHaar_ball_of_pos _ hρ]
  have h2 : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 h1
  have h3 := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h3
  have h4 : ρ = δ * (1 + 2 * R / θ) := by simp only [δ, ρ]; field_simp; ring
  rw [h4, mul_pow, mul_comm] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- A ball has a net of exponential size. -/
lemma exists_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) :
    ∃ s : Finset E, (∀ c ∈ s, ‖c‖ ≤ R) ∧ (s.card : ℝ) ≤ (1 + 2 * R / θ) ^ finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ R → ∃ c ∈ s, ‖x - c‖ ≤ θ := by
  classical
  let P : Finset E → Prop := fun s => (∀ c ∈ s, ‖c‖ ≤ R) ∧
    ∀ c ∈ s, ∀ d ∈ s, c ≠ d → θ ≤ ‖c - d‖
  let T : Set ℕ := {n | ∃ s, P s ∧ s.card = n}
  have hne : T.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbd : BddAbove T := by
    refine ⟨⌊(1 + 2 * R / θ) ^ finrank ℝ E⌋₊, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Nat.le_floor (card_separated hR hθ s hs.1 hs.2)
  obtain ⟨s, hs, hcard⟩ := Nat.sSup_mem hne hbd
  refine ⟨s, hs.1, card_separated hR hθ s hs.1 hs.2, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxs : x ∉ s := fun h => by
    have := hcon x h
    simp only [sub_self, norm_zero] at this
    linarith
  have hP : P (insert x s) := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hx
      · exact hs.1 c hc
    · intro c hc d hd hcd
      rcases Finset.mem_insert.1 hc with e | hc1 <;> rcases Finset.mem_insert.1 hd with e' | hd1
      · exact absurd (e.trans e'.symm) hcd
      · rw [e]; exact (hcon d hd1).le
      · rw [e', norm_sub_rev]; exact (hcon c hc1).le
      · exact hs.2 c hc1 d hd1 hcd
  have h1 : (insert x s).card ≤ sSup T := le_csSup hbd ⟨_, hP, rfl⟩
  rw [Finset.card_insert_of_notMem hxs, hcard] at h1
  omega

omit [FiniteDimensional ℝ E] in
/-- A linear map bounded on a net of the unit ball is bounded. -/
lemma opNorm_net {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    {s : Finset E} {θ M : ℝ} (hθ : 0 ≤ θ) (h1 : θ < 1) (hM : 0 ≤ M)
    (hs : ∀ x : E, ‖x‖ ≤ 1 → ∃ c ∈ s, ‖x - c‖ ≤ θ) (h : ∀ c ∈ s, ‖T c‖ ≤ M) :
    ‖T‖ ≤ M / (1 - θ) := by
  have h2 : ‖T‖ ≤ M + θ * ‖T‖ := by
    refine T.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    obtain ⟨c, hc, hxc⟩ := hs x hx.le
    calc ‖T x‖ = ‖T c + T (x - c)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖T c‖ + ‖T (x - c)‖ := norm_add_le _ _
      _ ≤ M + ‖T‖ * θ := add_le_add (h c hc) ((T.le_opNorm _).trans (by gcongr))
      _ = _ := by ring
  rw [le_div_iff₀ (by linarith)]
  linarith

end Access.Exposure

#print axioms Access.Exposure.exists_net
#print axioms Access.Exposure.opNorm_net
