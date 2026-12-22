import Cuts
import Energy
import Mathlib.MeasureTheory.Function.Floor

/-! Finitely many cells for the first coordinates, and small tools for the branching lemma. -/

open MeasureTheory Matrix
open scoped ENNReal

namespace Access.Grove

/-- A cell of the interval from minus one to one. -/
noncomputable def grid (G : ℕ) (x : ℝ) : Fin (2 * G + 1) :=
  ⟨min ⌊(x + 1) * G⌋₊ (2 * G), by omega⟩

lemma measurable_grid (G : ℕ) : Measurable (grid G) := by
  have h1 : Measurable fun x : ℝ => ⌊(x + 1) * G⌋₊ :=
    Nat.measurable_floor.comp (by fun_prop)
  have h2 : Measurable fun n : ℕ => (⟨min n (2 * G), by omega⟩ : Fin (2 * G + 1)) :=
    measurable_of_countable _
  exact h2.comp h1

lemma grid_close {G : ℕ} (hG : 0 < G) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : grid G x = grid G y) : |x - y| ≤ 1 / G := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  rw [abs_le] at hx hy
  have h1 : ∀ {z : ℝ}, -1 ≤ z → z ≤ 1 → ⌊(z + 1) * G⌋₊ ≤ 2 * G := fun {z} _ h3 => by
    refine Nat.floor_le_of_le ?_
    push_cast
    nlinarith
  have h2 : ⌊(x + 1) * G⌋₊ = ⌊(y + 1) * G⌋₊ := by
    have h3 := congrArg Fin.val h
    simp only [grid] at h3
    rwa [min_eq_left (h1 hx.1 hx.2), min_eq_left (h1 hy.1 hy.2)] at h3
  have a1 := Nat.floor_le (show 0 ≤ (x + 1) * G by nlinarith)
  have a2 := Nat.lt_floor_add_one ((x + 1) * G)
  have a3 := Nat.floor_le (show 0 ≤ (y + 1) * G by nlinarith)
  have a4 := Nat.lt_floor_add_one ((y + 1) * G)
  rw [h2] at a1 a2
  rw [abs_le, neg_le, neg_sub, le_div_iff₀ hG', le_div_iff₀ hG']
  constructor <;> nlinarith

variable {d : ℕ}

/-- The first `L` coordinates, with zeros when there are fewer. -/
def pad (L : ℕ) (x : Fin d → ℝ) (i : Fin L) : ℝ := if h : i.1 < d then x ⟨i.1, h⟩ else 0

lemma card_first (L : ℕ) : (Finset.univ.filter fun x : Fin d => x.1 < L).card ≤ L := by
  have h2 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun x : Fin d => x.1 < L)
    (t := Finset.range L) (fun x => x.1) (fun x hx => by simpa using hx)
    fun x _ y _ h => Fin.ext h
  simpa using h2

lemma entry_le {x : Fin d → ℝ} (hx : x ⬝ᵥ x ≤ 1) (i : Fin d) : |x i| ≤ 1 := by
  have h1 : x i * x i ≤ x ⬝ᵥ x := Finset.single_le_sum (f := fun i => x i * x i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith

/-- Overlaps of the first coordinates are close when the coordinates lie in the same cells. -/
lemma keep_close {G L : ℕ} (hG : 0 < G) {x y x' y' : Fin d → ℝ} (hx : x ⬝ᵥ x ≤ 1)
    (hy : y ⬝ᵥ y ≤ 1) (hx' : x' ⬝ᵥ x' ≤ 1) (hy' : y' ⬝ᵥ y' ≤ 1)
    (h1 : ∀ i, grid G (pad L x i) = grid G (pad L x' i))
    (h2 : ∀ i, grid G (pad L y i) = grid G (pad L y' i)) :
    |keep L x ⬝ᵥ keep L y - keep L x' ⬝ᵥ keep L y'| ≤ L * (2 / G) := by
  have e1 : ∀ u v : Fin d → ℝ, keep L u ⬝ᵥ keep L v = ∑ i with i.1 < L, u i * v i := fun u v => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold keep; split_ifs <;> simp
  rw [e1, e1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 / (G : ℝ)) ?_).trans ?_)
  · intro i hi
    have hi' : i.1 < L := by simpa using hi
    have a1 := h1 ⟨i.1, hi'⟩
    have a2 := h2 ⟨i.1, hi'⟩
    simp only [pad, i.2, dif_pos] at a1 a2
    have b1 := grid_close hG (entry_le hx i) (entry_le hx' i) a1
    have b2 := grid_close hG (entry_le hy i) (entry_le hy' i) a2
    have e2 : x i * y i - x' i * y' i = (x i - x' i) * y i + x' i * (y i - y' i) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c1 := mul_le_mul b1 (entry_le hy i) (abs_nonneg _) (by positivity)
    have c2 := mul_le_mul (entry_le hx' i) b2 (abs_nonneg _) (by positivity)
    calc _ ≤ 1 / (G : ℝ) * 1 + 1 * (1 / G) := add_le_add c1 c2
      _ = _ := by ring
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_first L) (by positivity)

/-- Markov's inequality. -/
lemma markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal A) : μ.real {x | t < f x} ≤ A / t := by
  have h1 := mul_meas_ge_le_lintegral (μ := μ) hf.ennreal_ofReal (ENNReal.ofReal t)
  have h2 : μ {x | t < f x} ≤ μ {x | ENNReal.ofReal t ≤ ENNReal.ofReal (f x)} :=
    measure_mono fun x (hx : t < f x) => ENNReal.ofReal_le_ofReal hx.le
  have h3 : ENNReal.ofReal t * μ {x | t < f x} ≤ ENNReal.ofReal A :=
    (mul_le_mul_right h2 _).trans (h1.trans h)
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hA] at h4
  rw [le_div_iff₀ ht, mul_comm]
  exact h4

/-- A positive lower bound for finitely many positive numbers. -/
lemma finite_floor {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) : ∀ K : ℕ, ∃ ε, 0 < ε ∧ ∀ k < K, ε ≤ f k
  | 0 => ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | K + 1 => by
      obtain ⟨ε, h1, h2⟩ := finite_floor hf K
      refine ⟨min ε (f K), lt_min h1 (hf K), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact (min_le_left _ _).trans (h2 k h)
      · rw [h]; exact min_le_right _ _

end Access.Grove

#print axioms Access.Grove.keep_close
#print axioms Access.Grove.markov
