import Raster

/-! The branching lemma for one path of matrices: with probability bounded below, uniformly in the
dimension, all leaves of a tree lie in a given event and in one cell, and their overlaps follow one
increasing path. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Grove

universe u

variable {E : Type u} [MeasurableSpace E] {m d r b : ℕ}

section one
variable {ν : Measure E} [IsProbabilityMeasure ν] {q a : (Fin m → E) → Fin d → Fin r → ℝ}
  {τ : ℕ → ℝ} {O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ}

/-- Squared overlap of two leaves outside the first directions. -/
def clash (O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ) (q : (Fin m → E) → Fin d → Fin r → ℝ)
    (j M : ℕ) (p : (Fin m → E) × (Fin m → E)) : ℝ :=
  ∑ k, ∑ l, (outer (O j p.1) M (col (q p.1) k) ⬝ᵥ col (q p.2) l) ^ 2

omit [IsProbabilityMeasure ν] in
lemma measurable_clash (F : Frames ν q a τ O) (hq : Measurable q) (j M : ℕ) :
    Measurable (clash O q j M) := by
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
  have h1 : ∀ y, Measurable fun p : (Fin m → E) × (Fin m → E) =>
      outer (O j p.1) M (col (q p.1) k) y := fun y =>
    ((measurable_pi_apply y).comp (measurable_outer F j M (measurable_col hq k))).comp measurable_fst
  have h2 : ∀ y, Measurable fun p : (Fin m → E) × (Fin m → E) => col (q p.2) l y := fun y =>
    ((measurable_pi_apply y).comp (measurable_col hq l)).comp measurable_snd
  have h3 : Measurable fun p : (Fin m → E) × (Fin m → E) =>
      ∑ y, outer (O j p.1) M (col (q p.1) k) y * col (q p.2) l y :=
    Finset.measurable_sum _ fun y _ => (h1 y).mul (h2 y)
  exact h3.pow_const 2

/-- Two leaves rarely have a large overlap outside the first directions. -/
lemma clash_rare (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (hq : Measurable q)
    (h1 : ∀ g k, col (q g) k ⬝ᵥ col (q g) k ≤ 1) {j : ℕ} (M : ℕ) {α γ : Leaf m b}
    (hs : Splits α γ j) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Site m b => ν).real {ω | t < clash O q j M (path ω α, path ω γ)} ≤
      r * τ M / t := by
  have mc := measurable_clash F hq j M
  have mp : Measurable fun ω : Site m b → E => (path ω α, path ω γ) :=
    (measurable_path α).prodMk (measurable_path γ)
  have mm : Measurable fun p : (Fin m → E) × (Fin m → E) => (p.1, mix j p.1 p.2) :=
    measurable_fst.prodMk (measurable_mix j)
  refine markov _ (mc.comp mp) (mul_nonneg (Nat.cast_nonneg r) (hτ M)) ht ?_
  have h2 : ∫⁻ ω, ENNReal.ofReal (clash O q j M (path ω α, path ω γ))
      ∂(Measure.pi fun _ : Site m b => ν) = ∫⁻ g, ∫⁻ s, ENNReal.ofReal
        (clash O q j M (g, mix j g s)) ∂(Measure.pi fun _ : Fin m => ν)
          ∂(Measure.pi fun _ : Fin m => ν) := by
    rw [← lintegral_map (f := fun p => ENNReal.ofReal (clash O q j M p)) mc.ennreal_ofReal mp,
      pair_law ν hs, lintegral_map mc.ennreal_ofReal mm]
    exact lintegral_prod _ (mc.ennreal_ofReal.comp mm).aemeasurable
  refine h2.le.trans ((lintegral_mono fun g => leak_pair F hτ hq h1 j M g).trans ?_)
  rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg r),
    ENNReal.ofReal_natCast]

/-- Total energy of the first coordinates along the path. -/
noncomputable def energy (O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ)
    (q : (Fin m → E) → Fin d → Fin r → ℝ) (L : ℕ) (g : Fin m → E) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (sketch (O j g) L (q g)).trace

omit [IsProbabilityMeasure ν] in
lemma measurable_turned (F : Frames ν q a τ O) (hq : Measurable q) (j : ℕ) (k : Fin r)
    (i : Fin d) : Measurable fun g => turned (O j g) (col (q g) k) i := by
  have h1 : Measurable fun g => ∑ x, O j g x i * q g x k := Finset.measurable_sum _ fun x _ =>
    ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp (F.meas j))).mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp hq))
  exact h1

omit [IsProbabilityMeasure ν] in
lemma measurable_energy (F : Frames ν q a τ O) (hq : Measurable q) (L : ℕ) :
    Measurable (energy O q L) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  simp only [sketch_trace, keep_sum]
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
    (measurable_turned F hq j k i).pow_const 2

omit [MeasurableSpace E] in
lemma energy_nonneg (L : ℕ) (g : Fin m → E) : 0 ≤ energy O q L g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => len_nonneg _

omit [IsProbabilityMeasure ν] in
lemma energy_le (F : Frames ν q a τ O) (h1 : ∀ g k, col (q g) k ⬝ᵥ col (q g) k ≤ 1) (L : ℕ)
    (g : Fin m → E) : energy O q L g ≤ (m + 1) * r := by
  refine (Finset.sum_le_card_nsmul _ _ (r : ℝ) fun j _ =>
    sketch_trace_le (F.right j g) (h1 g) L).trans ?_
  simp

omit [MeasurableSpace E] in
/-- A small total change of energy bounds the change for each node and column. -/
lemma energy_part {L M : ℕ} (hLM : L ≤ M) {g : Fin m → E} {ε : ℝ}
    (h : energy O q M g - energy O q L g ≤ ε) {j : ℕ} (hj : j ≤ m) (k : Fin r) :
    keep M (turned (O j g) (col (q g) k)) ⬝ᵥ keep M (turned (O j g) (col (q g) k)) -
      keep L (turned (O j g) (col (q g) k)) ⬝ᵥ keep L (turned (O j g) (col (q g) k)) ≤ ε := by
  refine le_trans ?_ h
  unfold energy
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ j ∈ Finset.range (m + 1),
      0 ≤ (sketch (O j g) M (q g)).trace - (sketch (O j g) L (q g)).trace := fun j _ => by
    rw [sketch_trace, sketch_trace, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ => sub_nonneg.2 (keep_mono hLM _)
  refine le_trans ?_ (Finset.single_le_sum h1 (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  rw [sketch_trace, sketch_trace, ← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun k => keep M (turned (O j g) (col (q g) k)) ⬝ᵥ
    keep M (turned (O j g) (col (q g) k)) - keep L (turned (O j g) (col (q g) k)) ⬝ᵥ
      keep L (turned (O j g) (col (q g) k))) (fun k _ => sub_nonneg.2 (keep_mono hLM _))
    (Finset.mem_univ k)

/-- At the end of the path the first coordinates carry the whole matrix. -/
lemma last_node (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M) (M : ℕ) (g : Fin m → E) (k : Fin r) :
    cut M (turned (O m g) (col (q g) k)) ⬝ᵥ cut M (turned (O m g) (col (q g) k)) ≤ τ M := by
  set x := cut M (turned (O m g) (col (q g) k)) with hx
  have h1 := F.tail_fst m g M x (cut_zero M _)
  have h2 : ∀ s, mix m g s = g := fun s => by funext i; simp [mix, i.2]
  simp only [h2, lintegral_const, measure_univ, mul_one] at h1
  have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hτ M) (len_nonneg x))).1 h1
  have h4 : (Matrix.of (O m g) *ᵥ x) ⬝ᵥ col (q g) k = x ⬝ᵥ x := by
    rw [dot_turned, hx, cut_dot]
  have h5 : (x ⬝ᵥ x) ^ 2 ≤ τ M * (x ⬝ᵥ x) := by
    refine le_trans ?_ h3
    rw [← h4]
    exact Finset.single_le_sum (f := fun k => ((Matrix.of (O m g) *ᵥ x) ⬝ᵥ col (q g) k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  rcases (len_nonneg x).eq_or_lt with h6 | h6
  · rw [← h6]; exact hτ M
  · rw [sq] at h5
    exact le_of_mul_le_mul_right h5 h6

end one

end Access.Grove

#print axioms Access.Grove.clash_rare
#print axioms Access.Grove.last_node
