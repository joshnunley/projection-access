import Member

/-! A frame gives finite plans whose target laws come arbitrarily close to the output law. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

namespace Access

open Exposure

/-- Combinations of the vectors of a frame are at most as long as their coefficients. -/
lemma frame_contract {r N : ℕ} {c : ℕ → Fin r → ℝ}
    (h : ∑ k ∈ Finset.range N, vecMulVec (c k) (c k) = 1) (e : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, e k • c k) ⬝ᵥ (∑ k ∈ Finset.range N, e k • c k) ≤
      ∑ k ∈ Finset.range N, e k ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ k ∈ Finset.range N, e k • c k := ⟨_, rfl⟩
  rw [← hz]
  have h1 : z ⬝ᵥ z = ∑ k ∈ Finset.range N, e k * (z ⬝ᵥ c k) := by
    conv_lhs => rw [hz, dotProduct_sum, ← hz]
    exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) e fun k => z ⬝ᵥ c k
  rw [← h1, gram_full h] at h2
  have h3 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) h4

namespace Frame
variable {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (F : Frame r m w S)

/-- Unused coordinates have no coefficient. -/
lemma coeff_zero {k : ℕ} (hk : w ≤ k) (h : F.ψ k = 0) : F.coeff k = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h1
  have hO : F.O k i ≠ 0 := fun h => h1 (by rw [h, zero_smul])
  have hL : F.L i ≠ 0 := fun h => h1 (by rw [h, smul_zero])
  rcases F.used k i hO hL with h2 | h2
  · omega
  · exact h2 h

/-- The functions of a frame, seen on the coordinates. -/
def seen (k : ℕ) : Datum ((m + 1) * w) → ℝ := fun x => F.ψ k (F.build x)

lemma measurable_seen (k : ℕ) : Measurable (F.seen k) :=
  ((F.meas k).mono (before_le _ _ _) le_rfl).comp F.measurable_build

variable (hS : Schedule (m + 1) S)
include hS

lemma build_preserving : MeasurePreserving F.build (datum ((m + 1) * w)) (inputs (m + 1) S) :=
  ⟨F.measurable_build, F.build_law hS⟩

lemma memLp_seen (k : ℕ) : MemLp (F.seen k) 2 (datum ((m + 1) * w)) :=
  (F.mem k).comp_measurePreserving (F.build_preserving hS)

lemma integral_seen {g : Input r (m + 1) → ℝ} (hg : Measurable g) :
    ∫ x, g (F.build x) ∂(datum ((m + 1) * w)) = ∫ p, g p ∂(inputs (m + 1) S) := by
  rw [← F.build_law hS, integral_map F.measurable_build.aemeasurable hg.aestronglyMeasurable]

/-- Bounded uniformly continuous orthonormal functions close to those of the frame, with the
same dependence and the same zeros. -/
theorem smooth {η : ℝ} (hη : 0 < η) : ∃ G : ℕ → Datum ((m + 1) * w) → ℝ,
    (∀ k, Nice (fun l : Fin ((m + 1) * w) => l.1 < k / w * w ∧ (l.1 < w ∨ F.ψ l ≠ 0)) (G k)) ∧
    (∀ k, G k = 0 ∨ ∫ x, G k x ^ 2 ∂(datum ((m + 1) * w)) = 1) ∧
    (∀ k l, k ≠ l → ∫ x, G k x * G l x ∂(datum ((m + 1) * w)) = 0) ∧
    (∀ k, F.ψ k = 0 ∨ (m + 1) * w ≤ k → G k = 0) ∧
    (∀ k < (m + 1) * w, F.ψ k ≠ 0 → G k ≠ 0) ∧
    ∀ k < (m + 1) * w, ∫ x, (G k x - F.seen k x) ^ 2 ∂(datum ((m + 1) * w)) ≤ η ^ 2 := by
  classical
  have hm : ∀ k, Measurable (F.ψ k) := fun k => (F.meas k).mono (before_le _ _ _) le_rfl
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → Lp ℝ 2 (datum ((m + 1) * w)),
      ∀ k, Ψ k = (F.memLp_seen hS k).toLp _ := ⟨_, fun _ => rfl⟩
  have b1 : ∀ k, F.ψ k = 0 → Ψ k = 0 := by
    intro k h
    rw [hΨ]
    refine Lp.ext ((F.memLp_seen hS k).coeFn_toLp.trans ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 (datum ((m + 1) * w))] with x e1
    rw [e1, seen, h]
    rfl
  have b2 : ∀ k, F.ψ k ≠ 0 → ‖Ψ k‖ = 1 := by
    intro k h
    have h1 := (F.unit k).resolve_left h
    have h2 : ‖Ψ k‖ ^ 2 = 1 := by
      rw [hΨ, norm_toLp_sq, ← h1]
      exact F.integral_seen hS ((hm k).pow_const 2)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have h1 : ∀ k, Ψ k = 0 ∨ ‖Ψ k‖ = 1 := fun k => by
    by_cases h : F.ψ k = 0
    · exact Or.inl (b1 k h)
    · exact Or.inr (b2 k h)
  have h2 : ∀ k l, k ≠ l → ⟪Ψ k, Ψ l⟫_ℝ = 0 := by
    intro k l h
    rw [hΨ, hΨ, inner_toLp, ← F.orth k l h]
    exact F.integral_seen hS ((hm k).mul (hm l))
  have hV : Monotone fun k => niceSpace
      (fun l : Fin ((m + 1) * w) => l.1 < k / w * w ∧ (l.1 < w ∨ F.ψ l ≠ 0)) := by
    intro k k' h
    exact niceSpace_mono fun l hl =>
      ⟨hl.1.trans_le (Nat.mul_le_mul_right w (Nat.div_le_div_right h)), hl.2⟩
  have h3 : ∀ k, Ψ k ∈ closure (niceSpace (fun l : Fin ((m + 1) * w) =>
      l.1 < k / w * w ∧ (l.1 < w ∨ F.ψ l ≠ 0)) : Set (Lp ℝ 2 (datum ((m + 1) * w)))) := by
    intro k
    rw [hΨ]
    exact nice_dense (F.memLp_seen hS k)
      (fun s x y h => F.past k s x y fun l h1 h2 => h l ⟨h1, h2⟩) (F.measurable_seen k)
  obtain ⟨φ, a1, a2, a3, a4, a5, a6⟩ := approx_frame hV h1 h2 h3 ((m + 1) * w) η hη
  choose g hg hge using a1
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Datum ((m + 1) * w) → ℝ, ∀ k, G k = if φ k = 0 then 0 else g k :=
    ⟨_, fun _ => rfl⟩
  have c1 : ∀ k, φ k = 0 → G k = 0 := fun k h => by rw [hG, if_pos h]
  have c2 : ∀ k, φ k =ᵐ[datum ((m + 1) * w)] G k := by
    intro k
    by_cases h : φ k = 0
    · rw [c1 k h, h]; exact Lp.coeFn_zero _ _ _
    · rw [hG, if_neg h]; exact hge k
  have c3 : ∀ k, φ k ≠ 0 → G k ≠ 0 := by
    intro k h h'
    refine h (Lp.ext ?_)
    filter_upwards [c2 k, Lp.coeFn_zero ℝ 2 (datum ((m + 1) * w))] with x e1 e2
    rw [e1, h', e2]
  have c4 : ∀ k, Nice (fun l : Fin ((m + 1) * w) => l.1 < k / w * w ∧ (l.1 < w ∨ F.ψ l ≠ 0))
      (G k) := by
    intro k
    by_cases h : φ k = 0
    · rw [c1 k h]; exact nice_zero
    · rw [hG, if_neg h]; exact hg k
  have c5 : ∀ k, φ k = (c4 k).memLp.toLp _ := fun k =>
    Lp.ext ((c2 k).trans (c4 k).memLp.coeFn_toLp.symm)
  refine ⟨G, c4, fun k => ?_, fun k l h => ?_, fun k h => ?_, fun k hk h => ?_, fun k hk => ?_⟩
  · refine (a2 k).imp (c1 k) fun h => ?_
    rw [← norm_toLp_sq (c4 k).memLp, ← c5, h, one_pow]
  · rw [← inner_toLp (c4 k).memLp (c4 l).memLp, ← c5, ← c5]
    exact a3 k l h
  · exact c1 k (a4 k (h.imp_left (b1 k)))
  · refine c3 k (a5 k hk fun h' => ?_)
    have := b2 k h
    rw [h', norm_zero] at this
    exact zero_ne_one this
  · have e : φ k - Ψ k = ((c4 k).memLp.sub (F.memLp_seen hS k)).toLp _ := by
      rw [c5, hΨ]; exact (MemLp.toLp_sub _ _).symm
    have e2 := pow_le_pow_left₀ (norm_nonneg _) (a6 k hk) 2
    rw [e, norm_toLp_sq] at e2
    exact e2

end Frame

end Access

#print axioms Access.Frame.smooth
