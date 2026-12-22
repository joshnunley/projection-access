import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! An increasing bounded energy is almost constant between two of finitely many scales, on a part
of a given event whose probability is bounded below. -/

open MeasureTheory

namespace Access.Grove

/-- Scales and probabilities, chosen in advance. -/
noncomputable def scale (Φ : ℕ → ℝ → ℕ) (δ : ℝ) (L₀ : ℕ) : ℕ → ℕ
  | 0 => L₀
  | k + 1 => Φ (scale Φ δ L₀ k) (δ / 2 ^ (k + 1))

variable {Ω : Type*} [MeasurableSpace Ω]

lemma half_split (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω} {f : Ω → ℝ}
    (hf : Measurable f) (ε : ℝ) {c : ℝ} (h : c ≤ μ.real S) :
    c / 2 ≤ μ.real (S ∩ {x | f x ≤ ε}) ∨ c / 2 ≤ μ.real (S ∩ {x | ε < f x}) := by
  have h1 : μ.real S = μ.real (S ∩ {x | f x ≤ ε}) + μ.real (S \ {x | f x ≤ ε}) :=
    (measureReal_inter_add_sdiff (measurableSet_le hf measurable_const)).symm
  have h2 : S \ {x | f x ≤ ε} = S ∩ {x | ε < f x} := by
    ext x; simp [not_le]
  rw [h2] at h1
  by_contra h3
  push Not at h3
  linarith [h3.1, h3.2]

/-- **Selection of a scale.** -/
theorem select (Φ : ℕ → ℝ → ℕ) {δ ε : ℝ} (hδ : 0 < δ)
    (L₀ : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : δ ≤ μ.real S) {e : ℕ → Ω → ℝ} (me : ∀ L, Measurable (e L))
    (h0 : ∀ L x, 0 ≤ e L x) {K : ℕ}
    (hB : ∀ L x, e L x < K * ε) :
    ∃ k < K, δ / 2 ^ (k + 1) ≤ μ.real (S ∩
      {x | e (Φ (scale Φ δ L₀ k) (δ / 2 ^ (k + 1))) x - e (scale Φ δ L₀ k) x ≤ ε}) := by
  by_contra h
  push Not at h
  have key : ∀ k ≤ K, δ / 2 ^ k ≤ μ.real (S ∩ {x | k * ε ≤ e (scale Φ δ L₀ k) x}) := by
    intro k
    induction k with
    | zero =>
        intro _
        have h1 : S ∩ {x | ((0 : ℕ) : ℝ) * ε ≤ e (scale Φ δ L₀ 0) x} = S := by
          refine Set.inter_eq_left.2 fun x _ => ?_
          simpa using h0 _ x
        rw [h1]; simpa using hS
    | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have mf : Measurable fun x => e (Φ (scale Φ δ L₀ k) (δ / 2 ^ (k + 1))) x -
            e (scale Φ δ L₀ k) x := (me _).sub (me _)
        have e1 : δ / 2 ^ (k + 1) = δ / 2 ^ k / 2 := by rw [pow_succ]; field_simp
        rcases half_split μ mf ε h1 with h2 | h2
        · exfalso
          have h3 := h k hk
          have h4 : μ.real ((S ∩ {x | k * ε ≤ e (scale Φ δ L₀ k) x}) ∩
              {x | e (Φ (scale Φ δ L₀ k) (δ / 2 ^ (k + 1))) x - e (scale Φ δ L₀ k) x ≤ ε}) ≤
              μ.real (S ∩
              {x | e (Φ (scale Φ δ L₀ k) (δ / 2 ^ (k + 1))) x - e (scale Φ δ L₀ k) x ≤ ε}) :=
            measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
          linarith
        · rw [e1]
          refine h2.trans (measureReal_mono ?_)
          rintro x ⟨⟨h3, h4⟩, h5⟩
          refine ⟨h3, ?_⟩
          simp only [Set.mem_ofPred_eq] at h4 h5 ⊢
          simp only [scale]
          push_cast
          linarith
  have h1 := key K le_rfl
  have h2 : S ∩ {x | K * ε ≤ e (scale Φ δ L₀ K) x} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_le]
    exact fun _ => hB _ x
  rw [h2, measureReal_empty] at h1
  have : 0 < δ / 2 ^ K := by positivity
  linarith

/-- One of finitely many cells carries its share of an event. -/
lemma share {C : Type*} [Fintype C] [Nonempty C] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (f : Ω → C) {c : ℝ}
    (hc : c ≤ μ.real S) : ∃ v, c / Fintype.card C ≤ μ.real (S ∩ f ⁻¹' {v}) := by
  by_contra h
  push Not at h
  have h1 : μ.real S ≤ ∑ v, μ.real (S ∩ f ⁻¹' {v}) := by
    have h2 : S = ⋃ v ∈ (Finset.univ : Finset C), S ∩ f ⁻¹' {v} := by
      ext x; simp
    conv_lhs => rw [h2]
    exact measureReal_biUnion_finset_le _ _
  have h2 : ∑ v, μ.real (S ∩ f ⁻¹' {v}) < ∑ _v : C, c / Fintype.card C :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => h v
  have h3 : ∑ _v : C, c / Fintype.card C = c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

end Access.Grove

#print axioms Access.Grove.select
#print axioms Access.Grove.share
