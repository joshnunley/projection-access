import Timing

/-! The mean of `|Z| W` split at the first time of a grid at which the weight becomes likely. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Access.Timing

/-- Summation by parts. -/
lemma parts (s n : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, s i * (n i - n (i + 1)) + s k * n k =
      s 0 * n 0 + ∑ i ∈ Finset.range k, (s (i + 1) - s i) * n (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih

lemma parts_linear (s : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (s (i + 1) - s i) * (i * c) =
      s k * (k * c) - c * ∑ i ∈ Finset.range k, s (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

/-- The mean square root of the first time, from lower bounds on its distribution function. -/
lemma mean_root {k : ℕ} (hk : 0 < k) {n : ℕ → ℝ} {p b : ℝ} (hp : 0 ≤ p)
    (h : ∀ i < k, n (i + 1) ≤ p * (1 + b - i / k)) :
    ∑ i ∈ Finset.range k, √((i : ℝ) / k) * (n i - n (i + 1)) + n k ≤
      p * (2 / 3 + 1 / k + b) := by
  have h0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := parts (fun i => √((i : ℝ) / k)) n k
  have h2 := parts_linear (fun i => √((i : ℝ) / k)) (k : ℝ)⁻¹ k
  simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, zero_add, div_self h0.ne',
    Real.sqrt_one, one_mul, mul_inv_cancel₀ h0.ne'] at h1 h2
  rw [h1]
  have h3 : ∀ i ∈ Finset.range k, (√(((i + 1 : ℕ) : ℝ) / k) - √((i : ℝ) / k)) * n (i + 1) ≤
      (√(((i + 1 : ℕ) : ℝ) / k) - √((i : ℝ) / k)) * (p * (1 + b)) -
        p * ((√(((i + 1 : ℕ) : ℝ) / k) - √((i : ℝ) / k)) * (i * (k : ℝ)⁻¹)) := by
    intro i hi
    have h4 : 0 ≤ √(((i + 1 : ℕ) : ℝ) / k) - √((i : ℝ) / k) :=
      sub_nonneg.2 (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by push_cast; linarith) h0.le))
    have h5 := mul_le_mul_of_nonneg_left (h i (Finset.mem_range.1 hi)) h4
    rw [div_eq_mul_inv (i : ℝ)] at h5
    refine h5.trans (le_of_eq ?_)
    rw [← div_eq_mul_inv]; ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h2,
    Finset.sum_range_sub (fun i : ℕ => √((i : ℝ) / k))]
  have h6 := Peak.grid_le hk
  simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, div_self h0.ne', Real.sqrt_one, sub_zero,
    one_mul, Nat.cast_add, Nat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_left h6 hp]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The bound on the mean of `|Z| W` when `W` can only be known in time. -/
theorem hitting {W : Ω → ℝ} (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) {p : ℝ} (h0 : 0 < p)
    (hp : ∫ x, W x ∂P = p) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {β : ℕ → Ω → ℝ}
    (hβ : ∀ i, MemLp (β i) 2 P) {G : ℕ → MeasurableSpace Ω} (hG : ∀ i, G i ≤ m0)
    (mono : Monotone G) {k : ℕ} (hk : 0 < k) {a q : ℝ} (ha : 0 ≤ a)
    (hq : ∀ i < k, ∫ x, (max (|β i x| - a * √((i : ℝ) / k)) 0) ^ 2 ∂P ≤ q)
    (hqZ : ∫ x, (max (|Z x| - a) 0) ^ 2 ∂P ≤ q)
    (rest : ∀ i < k, ∀ T, MeasurableSet[G i] T → ∫ x in T, (Z x - β i x) ^ 2 ∂P ≤ P.real T)
    {δ e : ℝ} (hδ : 0 < δ)
    (known : ∀ i < k, p * ((i : ℝ) / k - e) ≤ ∫ x, W x * (P[W | G i]) x ∂P) :
    ∫ x, |Z x| * W x ∂P ≤
      a * (p * (2 / 3 + 1 / k + (δ + e))) + (k + 1) * (√q * √p) + p / √δ := by
  set M : ℕ → Ω → ℝ := fun i => P[W | G i] with hM
  have mW : MemLp W 2 P := weight_memLp hW h
  have iW : Integrable W P := integrable_weight hW.aestronglyMeasurable h
  have iZ : Integrable (fun x => |Z x| * W x) P := int_mul (mem_abs hZ) mW
  let N : ℕ → Set Ω := fun i => {x | ∀ l < i, M l x < δ}
  let A : ℕ → Set Ω := fun i => {x | M i x < δ}
  have mA : ∀ i, MeasurableSet[G i] (A i) := fun i =>
    (stronglyMeasurable_condExp (f := W) (μ := P) (m := G i)).measurable measurableSet_Iio
  have mA0 : ∀ i, MeasurableSet (A i) := fun i => hG i _ (mA i)
  have hN0 : N 0 = Set.univ := by ext x; simp [N]
  have hNs : ∀ i, N (i + 1) = N i ∩ A i := by
    intro i; ext x
    simp only [N, A, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun hx => ⟨fun l hl => hx l (by omega), hx i (by omega)⟩, fun hx l hl => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h1 | rfl
      · exact hx.1 l h1
      · exact hx.2⟩
  have mN : ∀ i j, i ≤ j → MeasurableSet[G j] (N i) := by
    intro i
    induction i with
    | zero => intro j _; rw [hN0]; exact MeasurableSet.univ
    | succ i ih =>
      intro j hj
      rw [hNs]
      exact (ih j (by omega)).inter (mono (show i ≤ j by omega) _ (mA i))
  have mN0 : ∀ i, MeasurableSet (N i) := fun i => hG i _ (mN i i le_rfl)
  let n : ℕ → ℝ := fun i => ∫ x in N i, W x ∂P
  have hn0 : n 0 = p := by simp only [n, hN0, setIntegral_univ, hp]
  have hnn : ∀ i, 0 ≤ n i := fun i => integral_nonneg fun x => (h x).1
  have split : ∀ (f : Ω → ℝ), Integrable f P → ∀ i,
      ∫ x in N i, f x ∂P = ∫ x in N (i + 1), f x ∂P + ∫ x in N i \ A i, f x ∂P := by
    intro f hf i
    rw [hNs, integral_inter_add_sdiff (mA0 i) hf.integrableOn]
  have hnd : ∀ i, ∫ x in N i \ A i, W x ∂P = n i - n (i + 1) := fun i => by
    have := split W iW i
    simp only [n]; linarith
  -- each term
  have term : ∀ i < k, ∫ x in N i \ A i, |Z x| * W x ∂P ≤
      a * (√((i : ℝ) / k) * (n i - n (i + 1))) + √q * √p + (n i - n (i + 1)) / √δ := by
    intro i hi
    have mT : MeasurableSet[G i] (N i \ A i) := (mN i i le_rfl).diff (mA i)
    have h1 := piece hW h hp hZ (hβ i) (N i \ A i) (hq i hi)
    rw [hnd] at h1
    have h2 : δ * P.real (N i \ A i) ≤ n i - n (i + 1) := by
      rw [← hnd, ← setIntegral_condExp (hG i) iW mT, mul_comm, ← smul_eq_mul,
        ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        integrable_condExp.integrableOn (hG i _ mT) fun x hx => ?_
      exact not_lt.1 hx.2
    have h3 : 0 ≤ n i - n (i + 1) := by rw [← hnd]; exact integral_nonneg fun x => (h x).1
    have h4 : √(∫ x in N i \ A i, (Z x - β i x) ^ 2 ∂P) ≤ √((n i - n (i + 1)) / δ) := by
      refine Real.sqrt_le_sqrt ((rest i hi _ mT).trans ?_)
      rw [le_div_iff₀ hδ]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (n i - n (i + 1)))
    have h6 : √((n i - n (i + 1)) / δ) * √(n i - n (i + 1)) = (n i - n (i + 1)) / √δ := by
      rw [Real.sqrt_div h3, div_mul_eq_mul_div, Real.mul_self_sqrt h3]
    rw [h6] at h5
    linarith
  have final : ∫ x in N k, |Z x| * W x ∂P ≤ a * n k + √q * √p := by
    have h1 := piece hW h hp hZ hZ (N k) hqZ
    simpa using h1
  have total : ∀ j ≤ k, ∫ x, |Z x| * W x ∂P ≤
      ∑ i ∈ Finset.range j, (a * (√((i : ℝ) / k) * (n i - n (i + 1))) + √q * √p +
        (n i - n (i + 1)) / √δ) + ∫ x in N j, |Z x| * W x ∂P := by
    intro j
    induction j with
    | zero => intro _; rw [hN0, setIntegral_univ]; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [split _ iZ j] at h1
      rw [Finset.sum_range_succ]
      linarith [term j (by omega)]
  have h1 := total k le_rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn0] at h1
  -- the distribution of the first time
  have dist : ∀ i < k, n (i + 1) ≤ p * (1 + (δ + e) - i / k) := by
    intro i hi
    have mM : Integrable (fun x => W x * M i x) P := int_mul mW (mW.condExp (by norm_num))
    have h2 := integral_add_compl (mN0 (i + 1)) mM
    have h3 : ∫ x in N (i + 1), W x * M i x ∂P ≤ δ * p := by
      have h4 : ∫ x in N (i + 1), W x * M i x ∂P ≤ ∫ x in N (i + 1), δ * W x ∂P := by
        refine setIntegral_mono_on mM.integrableOn (iW.const_mul δ).integrableOn (mN0 _)
          fun x hx => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hx i (Nat.lt_succ_self i)).le (h x).1
      rw [integral_const_mul] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
      rw [← hp]
      exact setIntegral_le_integral iW (Filter.Eventually.of_forall fun x => (h x).1)
    have h4 : ∫ x in (N (i + 1))ᶜ, W x * M i x ∂P ≤ p - n (i + 1) := by
      have h5 := integral_add_compl (mN0 (i + 1)) iW
      rw [hp] at h5
      have h6 : ∫ x in (N (i + 1))ᶜ, W x * M i x ∂P ≤ ∫ x in (N (i + 1))ᶜ, W x ∂P := by
        refine setIntegral_mono_ae mM.integrableOn iW.integrableOn ?_
        have h7 := condExp_mono (m := G i) iW (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun x => (h x).2)
        rw [condExp_const (hG i)] at h7
        filter_upwards [h7] with x hx
        exact mul_le_of_le_one_right (h x).1 hx
      simp only [n]
      linarith
    have h5 := known i hi
    linarith
  have h2 := mean_root hk h0.le dist
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  have h4 : (p - n k) / √δ ≤ p / √δ :=
    div_le_div_of_nonneg_right (by linarith [hnn k]) (Real.sqrt_nonneg δ)
  linarith

end Access.Timing

#print axioms Access.Timing.hitting
