import Approx

/-! An exact orthonormal form of a displacement, and the Gaussian coordinates that realize
its increments. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

/-- A function measurable for the information in `f` takes equal values where `f` does. -/
lemma eq_of_comap {α β : Type*} [MeasurableSpace β] {f : α → β} {g : α → ℝ}
    (hg : Measurable[MeasurableSpace.comap f inferInstance] g) {x y : α} (h : f x = f y) :
    g x = g y := by
  obtain ⟨s, -, hs⟩ := hg (measurableSet_singleton (g x))
  have h1 : x ∈ f ⁻¹' s := by rw [hs]; exact rfl
  have h2 : y ∈ f ⁻¹' s := by change f y ∈ s; rw [← h]; exact h1
  rw [hs] at h2
  exact h2.symm

/-- Symmetric matrices with the same quadratic form are equal. -/
lemma eq_of_quad {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : ∀ a, a ⬝ᵥ A *ᵥ a = a ⬝ᵥ B *ᵥ a) : A = B := by
  have key : ∀ C : Matrix (Fin r) (Fin r) ℝ, Cᵀ = C → ∀ i j,
      (Pi.single i 1 + Pi.single j 1) ⬝ᵥ C *ᵥ (Pi.single i 1 + Pi.single j 1) =
        Pi.single i 1 ⬝ᵥ C *ᵥ Pi.single i 1 + Pi.single j 1 ⬝ᵥ C *ᵥ Pi.single j 1 +
          2 * C i j := by
    intro C hC i j
    have e : C j i = C i j := by rw [← transpose_apply C i j, hC]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_one_dotProduct,
      col_apply, e]
    ring
  ext i j
  have h1 := key A hA i j
  have h2 := key B hB i j
  rw [h, h, h] at h1
  linarith

/-- Rows `L` whose blocks of `w` give the increments of the schedule, coefficients `O` with
orthonormal columns that only use earlier or current blocks, and orthonormal functions `ψ`,
each available before its block. -/
structure Frame (r m w : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) where
  L : ℕ → Fin r → ℝ
  O : ℕ → ℕ → ℝ
  ψ : ℕ → Input r (m + 1) → ℝ
  width : 0 < w
  gram : ∀ j ≤ m, ∑ i ∈ Finset.Ico (j * w) ((j + 1) * w), vecMulVec (L i) (L i) = S (j + 1) - S j
  ortho : ∀ i < (m + 1) * w, ∀ i' < (m + 1) * w, L i ≠ 0 → L i' ≠ 0 →
    ∑ k ∈ Finset.range ((m + 1) * w), O k i * O k i' = if i = i' then 1 else 0
  meas : ∀ k, Measurable[before r (m + 1) (k / w)] (ψ k)
  mem : ∀ k, MemLp (ψ k) 2 (inputs (m + 1) S)
  first : ∀ k < w, ψ k = 0
  small : ∀ k, r ≤ k % w → ψ k = 0
  lower : ∀ k i, O k i ≠ 0 → L i ≠ 0 → k / w ≤ i / w
  used : ∀ k i, O k i ≠ 0 → L i ≠ 0 → k < w ∨ ψ k ≠ 0
  orth : ∀ k l, k ≠ l → ∫ x, ψ k x * ψ l x ∂(inputs (m + 1) S) = 0
  unit : ∀ k, ψ k = 0 ∨ ∫ x, ψ k x ^ 2 ∂(inputs (m + 1) S) = 1

namespace Frame
variable {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (F : Frame r m w S)

/-- Contribution of coordinate `k` to increment `j`. -/
def part (j k : ℕ) : Fin r → ℝ :=
  ∑ i ∈ Finset.Ico (j * w) ((j + 1) * w), F.O k i • F.L i

/-- Contribution of coordinate `k` to the sum of all increments. -/
def coeff (k : ℕ) : Fin r → ℝ := ∑ i ∈ Finset.range ((m + 1) * w), F.O k i • F.L i

lemma cuts_mono (w : ℕ) : Monotone fun j : ℕ => j * w := fun _ _ h => Nat.mul_le_mul_right w h

lemma sum_part (k : ℕ) : ∑ j : Fin (m + 1), F.part j k = F.coeff k :=
  blocks_all (p := fun j => j * w) (cuts_mono w) (zero_mul w) fun i => F.O k i • F.L i

/-- The increments built from independent coordinates. -/
def build (x : Datum ((m + 1) * w)) : Input r (m + 1) :=
  (x.1, fun j => ∑ k : Fin ((m + 1) * w), x.2 k • F.part j k)

lemma measurable_build : Measurable F.build := by
  unfold build; fun_prop

lemma sum_build (x : Datum ((m + 1) * w)) :
    ∑ j, (F.build x).2 j = ∑ k : Fin ((m + 1) * w), x.2 k • F.coeff k := by
  simp only [build]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.smul_sum, sum_part]

/-- Sums weighted by the coefficients preserve length. -/
lemma ortho_sq (s : ℕ → ℝ) (hs : ∀ i, F.L i = 0 → s i = 0) :
    ∑ k ∈ Finset.range ((m + 1) * w), (∑ i ∈ Finset.range ((m + 1) * w), F.O k i * s i) ^ 2 =
      ∑ i ∈ Finset.range ((m + 1) * w), s i ^ 2 := by
  have h1 : ∀ k, (∑ i ∈ Finset.range ((m + 1) * w), F.O k i * s i) ^ 2 =
      ∑ i ∈ Finset.range ((m + 1) * w), ∑ i' ∈ Finset.range ((m + 1) * w),
        s i * s i' * (F.O k i * F.O k i') := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [← Finset.mul_sum]
    by_cases h : F.L i = 0
    · rw [hs i h]; ring
    · rw [F.ortho i (Finset.mem_range.1 hi) i (Finset.mem_range.1 hi) h h, if_pos rfl]; ring
  · intro i' hi' hne
    rw [← Finset.mul_sum]
    by_cases h : F.L i = 0
    · rw [hs i h]; ring
    by_cases h' : F.L i' = 0
    · rw [hs i' h']; ring
    rw [F.ortho i (Finset.mem_range.1 hi) i' (Finset.mem_range.1 hi') h h', if_neg hne.symm,
      mul_zero]
  · exact fun h => absurd hi h

/-- The built increments have the law of the prediction problem. -/
theorem build_law (hS : Schedule (m + 1) S) :
    (datum ((m + 1) * w)).map F.build = inputs (m + 1) S := by
  let γ : (Fin ((m + 1) * w) → ℝ) → Fin (m + 1) → Fin r → ℝ :=
    fun x j => ∑ k : Fin ((m + 1) * w), x k • F.part j k
  have hγ : Measurable γ := by unfold γ; fun_prop
  have h1 : (gv (Fin ((m + 1) * w))).map γ =
      Measure.pi fun j : Fin (m + 1) => gauss (S (j + 1) - S j) := by
    have := Measure.isProbabilityMeasure_map (μ := gv (Fin ((m + 1) * w))) hγ.aemeasurable
    refine ext_char fun a => ?_
    rw [integral_map hγ.aemeasurable (continuous_char a).aestronglyMeasurable]
    let s : ℕ → ℝ := coef (fun j => j * w) a F.L
    have hs : ∀ i, F.L i = 0 → s i = 0 := by
      intro i hi
      simp only [s, coef, hi, dotProduct_zero, ite_self, Finset.sum_const_zero]
    have h2 : ∀ x, ∑ j, γ x j ⬝ᵥ a j = x ⬝ᵥ fun k : Fin ((m + 1) * w) =>
        ∑ i ∈ Finset.range ((m + 1) * w), F.O k i * s i := by
      intro x
      have e : ∀ j : Fin (m + 1), γ x j ⬝ᵥ a j =
          ∑ k : Fin ((m + 1) * w), x k * (F.part j k ⬝ᵥ a j) := by
        intro j
        simp only [γ]
        rw [sum_dotProduct]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_dotProduct, smul_eq_mul]
      simp only [e]
      rw [Finset.sum_comm, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have e2 := blocks_all (J := m + 1) (p := fun j => j * w) (cuts_mono w) (zero_mul w)
        fun i => F.O k i * s i
      refine Eq.trans ?_ e2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [part, sum_dotProduct]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_dotProduct, smul_eq_mul]
      congr 1
      rw [dotProduct_comm]
      exact (coef_eq (cuts_mono w) a F.L hi).symm
    simp only [h2]
    rw [char_gv]
    have h3 : (fun k : Fin ((m + 1) * w) => ∑ i ∈ Finset.range ((m + 1) * w), F.O k i * s i) ⬝ᵥ
        (fun k : Fin ((m + 1) * w) => ∑ i ∈ Finset.range ((m + 1) * w), F.O k i * s i) =
        ∑ j : Fin (m + 1), a j ⬝ᵥ (S (j + 1) - S j) *ᵥ a j := by
      rw [dotProduct]
      simp only [← sq]
      rw [← Finset.sum_range fun k => (∑ i ∈ Finset.range ((m + 1) * w), F.O k i * s i) ^ 2,
        F.ortho_sq s hs]
      have e2 := blocks_all (J := m + 1) (p := fun j => j * w) (cuts_mono w) (zero_mul w)
        fun i => s i ^ 2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← F.gram j (Nat.lt_succ_iff.1 j.2), quad_gram]
      exact Finset.sum_congr rfl fun i hi => by
        rw [show s i = a j ⬝ᵥ F.L i from coef_eq (cuts_mono w) a F.L hi]
    rw [h3]
    have h4 : ∀ X : Fin (m + 1) → Fin r → ℝ,
        Complex.exp ((∑ j, X j ⬝ᵥ a j : ℝ) * Complex.I) =
          ∏ j, Complex.exp ((X j ⬝ᵥ a j : ℝ) * Complex.I) := by
      intro X
      rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
    simp only [h4]
    rw [integral_fintype_prod_eq_prod (f := fun (j : Fin (m + 1)) (x : Fin r → ℝ) =>
      Complex.exp ((x ⬝ᵥ a j : ℝ) * Complex.I))]
    rw [Finset.prod_congr rfl fun (j : Fin (m + 1)) _ => char_gauss (hS.mono j.1 j.2) (a j),
      ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  have h5 : F.build = Prod.map id γ := rfl
  rw [h5, datum, ← Measure.map_prod_map _ _ measurable_id hγ, Measure.map_id, h1]
  rfl

/-- Coordinates of later blocks do not contribute to an increment. -/
lemma part_lower {j l : ℕ} (h : F.part j l ≠ 0) : l / w ≤ j ∧ (l < w ∨ F.ψ l ≠ 0) := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hO : F.O l i ≠ 0 := fun h => hne (by rw [h, zero_smul])
  have hL : F.L i ≠ 0 := fun h => hne (by rw [h, smul_zero])
  rw [Finset.mem_Ico] at hi
  have h1 : i / w = j := Nat.div_eq_of_lt_le hi.1 hi.2
  exact ⟨h1 ▸ F.lower l i hO hL, F.used l i hO hL⟩

/-- The increments of the first `t` blocks only depend on the used coordinates of these blocks. -/
lemma build_past {t : ℕ} {s : unitInterval} {x y : Fin ((m + 1) * w) → ℝ}
    (h : ∀ l : Fin ((m + 1) * w), l.1 < t * w → l.1 < w ∨ F.ψ l ≠ 0 → x l = y l)
    (j : Fin (m + 1)) (hj : j.1 < t) : (F.build (s, x)).2 j = (F.build (s, y)).2 j := by
  change ∑ l : Fin ((m + 1) * w), x l • F.part j.1 l = ∑ l : Fin ((m + 1) * w), y l • F.part j.1 l
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hp : F.part j.1 l = 0
  · rw [hp, smul_zero, smul_zero]
  · have h1 := F.part_lower hp
    rw [h l ((Nat.div_lt_iff_lt_mul F.width).1 (h1.1.trans_lt hj)) h1.2]

/-- The coefficients of all coordinates form a frame. -/
lemma coeff_frame (hS : Schedule (m + 1) S) :
    ∑ k ∈ Finset.range ((m + 1) * w), vecMulVec (F.coeff k) (F.coeff k) = 1 := by
  have h1 : ∀ a : Fin r → ℝ, a ⬝ᵥ (∑ k ∈ Finset.range ((m + 1) * w),
      vecMulVec (F.coeff k) (F.coeff k)) *ᵥ a = a ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ a := by
    intro a
    have h2 : ∀ k, a ⬝ᵥ F.coeff k =
        ∑ i ∈ Finset.range ((m + 1) * w), F.O k i * (a ⬝ᵥ F.L i) := by
      intro k
      rw [coeff, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
    rw [quad_gram]
    simp only [h2]
    rw [F.ortho_sq (fun i => a ⬝ᵥ F.L i) fun i hi => by rw [hi, dotProduct_zero], ← quad_gram]
    congr 2
    rw [← blocks_all (J := m + 1) (p := fun j => j * w) (cuts_mono w) (zero_mul w),
      Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => F.gram j.1 (Nat.lt_succ_iff.1 j.2),
      Fin.sum_univ_eq_sum_range (fun j => S (j + 1) - S j), Finset.sum_range_sub, hS.one, hS.zero,
      sub_zero]
  have hsym : (∑ k ∈ Finset.range ((m + 1) * w), vecMulVec (F.coeff k) (F.coeff k))ᵀ =
      ∑ k ∈ Finset.range ((m + 1) * w), vecMulVec (F.coeff k) (F.coeff k) := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun k _ => transpose_vecMulVec _ _
  exact eq_of_quad hsym transpose_one h1

end Frame

end Access

#print axioms Access.Frame.build_law
#print axioms Access.Frame.coeff_frame
