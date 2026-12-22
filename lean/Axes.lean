import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! A measurable choice of coordinates in which a second moment matrix has small tails. -/

open MeasureTheory Matrix

namespace Access.Axes

variable {d : ℕ}

/-- Tails of `Oᵀ K O` beyond the first `L` coordinates are bounded by the trace. -/
def Tidy (ε : ℝ) (K O : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (L : ℕ) (x : Fin d → ℝ), (∀ i, i.1 < L → x i = 0) →
    x ⬝ᵥ (Oᵀ * K * O) *ᵥ x ≤ (K.trace / (L + 1) + ε) * (x ⬝ᵥ x)

lemma trace_turn {K O : Matrix (Fin d) (Fin d) ℝ} (h : O * Oᵀ = 1) :
    (Oᵀ * K * O).trace = K.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The eigenbasis in decreasing order has this property without an error. -/
lemma exists_exact {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) :
    ∃ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ Tidy 0 K O := by
  classical
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  let T := Matrix.toEuclideanLin K
  have ht : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.2 hK.isHermitian
  let b := ht.eigenvectorBasis hr
  let l := ht.eigenvalues hr
  let O : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (b j).ofLp i
  have hb : ∀ j, K *ᵥ (b j).ofLp = l j • (b j).ofLp := fun j => by
    have h1 : T (b j) = l j • b j := ht.apply_eigenvectorBasis hr j
    exact congrArg WithLp.ofLp h1
  have hin : ∀ i j, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := fun i j => by
    have h1 := orthonormal_iff_ite.1 b.orthonormal i j
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h1 : Oᵀ * O = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hin]
    rfl
  have h2 : O * Oᵀ = 1 := mul_eq_one_comm.1 h1
  have h3 : Oᵀ * K * O = Matrix.diagonal l := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
    have h4 : ∀ k, (K * O) k j = l j * (b j).ofLp k := fun k => by
      have := congrFun (hb j) k
      simpa [Matrix.mul_apply, mulVec, dotProduct, O] using this
    simp_rw [h4]
    have h5 : ∑ k, Oᵀ i k * (l j * (b j).ofLp k) = l j * ((b i).ofLp ⬝ᵥ (b j).ofLp) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        change (b i).ofLp k * (l j * (b j).ofLp k) = _
        ring
    rw [h5, hin]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  have h4 : ∀ j, 0 ≤ l j := fun j => by
    have h5 := (hK.conjTranspose_mul_mul_same O).diag_nonneg (i := j)
    rwa [conjTranspose_eq_transpose_of_trivial, h3, Matrix.diagonal_apply_eq] at h5
  have h5 : ∑ j, l j = K.trace := by
    rw [← trace_turn h2, h3, Matrix.trace_diagonal]
  have anti : Antitone l := ht.eigenvalues_antitone hr
  have h6 : ∀ (L : ℕ) (i : Fin d), L ≤ i.1 → l i ≤ K.trace / (L + 1) := fun L i hi => by
    rw [le_div_iff₀ (by positivity), ← h5]
    have h7 : ∑ j ∈ Finset.Iic i, l i ≤ ∑ j ∈ Finset.Iic i, l j :=
      Finset.sum_le_sum fun j hj => anti (Finset.mem_Iic.1 hj)
    rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul] at h7
    have h8 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic i))
      fun j _ _ => h4 j
    have h9 : (L : ℝ) + 1 ≤ ((i.1 + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast Nat.succ_le_succ hi
    nlinarith [mul_le_mul_of_nonneg_left h9 (h4 i)]
  refine ⟨O, h1, h2, fun L x hx => ?_⟩
  rw [h3, add_zero, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  by_cases hi : i.1 < L
  · rw [hx i hi]; simp
  · nlinarith [mul_le_mul_of_nonneg_right (h6 L i (not_lt.1 hi)) (mul_self_nonneg (x i))]

lemma form_le (D : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ D *ᵥ x ≤ (∑ i, ∑ j, |D i j|) * (x ⬝ᵥ x) := by
  have hx : ∀ i, |x i| ^ 2 ≤ x ⬝ᵥ x := fun i => by
    rw [sq_abs, sq]
    exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Finset.sum_mul, dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |x i| * |x j| ≤ x ⬝ᵥ x := by nlinarith [hx i, hx j, sq_nonneg (|x i| - |x j|)]
  calc _ = |D i j| * (|x i| * |x j|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Orthogonal matrices. -/
abbrev Turn (d : ℕ) := {O : Matrix (Fin d) (Fin d) ℝ // Oᵀ * O = 1 ∧ O * Oᵀ = 1}

instance : Nonempty (Turn d) := ⟨⟨1, by simp, by simp⟩⟩

instance : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

instance : TopologicalSpace.SeparableSpace (Turn d) := by
  have : SecondCountableTopology (Turn d) := TopologicalSpace.Subtype.secondCountableTopology _
  infer_instance

/-- A dense sequence of orthogonal matrices. -/
noncomputable def turn (d k : ℕ) : Turn d := TopologicalSpace.denseSeq (Turn d) k

lemma exists_turn {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, Tidy ε K (turn d k).1 := by
  obtain ⟨O, h1, h2, h3⟩ := exists_exact hK
  let f : Turn d → ℝ := fun P => ∑ i, ∑ j, |(P.1ᵀ * K * P.1 - Oᵀ * K * O) i j|
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have h4 : Continuous fun P : Turn d => P.1ᵀ * K * P.1 - Oᵀ * K * O := by fun_prop
    exact (h4.matrix_elem i j).abs
  have h4 : IsOpen {P | f P < ε} := isOpen_lt hf continuous_const
  have h5 : ({P | f P < ε} : Set (Turn d)).Nonempty :=
    ⟨⟨O, h1, h2⟩, by simp only [Set.mem_ofPred_eq, f, sub_self]; simpa using hε⟩
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Turn d)).exists_mem_open h4 h5
  refine ⟨k, fun L x hx => ?_⟩
  have h6 := form_le ((turn d k).1ᵀ * K * (turn d k).1 - Oᵀ * K * O) x
  rw [sub_mulVec, dotProduct_sub] at h6
  have h7 := h3 L x hx
  have h8 : f (turn d k) < ε := hk
  have h9 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h10 := mul_le_mul_of_nonneg_right h8.le h9
  simp only [f] at h10
  linarith

lemma measurableSet_tidy (ε : ℝ) (O : Matrix (Fin d) (Fin d) ℝ) :
    MeasurableSet {K : Fin d → Fin d → ℝ | Tidy ε (Matrix.of K) O} := by
  refine IsClosed.measurableSet ?_
  have h1 : {K : Fin d → Fin d → ℝ | Tidy ε (Matrix.of K) O} =
      ⋂ (L : ℕ) (x : Fin d → ℝ) (_ : ∀ i, i.1 < L → x i = 0),
        {K | x ⬝ᵥ (Oᵀ * Matrix.of K * O) *ᵥ x ≤
          ((Matrix.of K).trace / (L + 1) + ε) * (x ⬝ᵥ x)} := by
    ext K; simp only [Tidy, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h1]
  refine isClosed_iInter fun L => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  have h2 : Continuous fun K : Fin d → Fin d → ℝ => (Matrix.of K : Matrix (Fin d) (Fin d) ℝ) :=
    continuous_id
  refine isClosed_le ?_ ?_
  · exact continuous_const.dotProduct
      (((continuous_const.matrix_mul h2).matrix_mul continuous_const).matrix_mulVec
        continuous_const)
  · exact ((h2.matrix_trace.div_const _).add_const ε).mul_const _

/-- **Coordinates.** There is a measurable choice of an orthogonal matrix for each matrix, with
small tails when the matrix is positive semidefinite. -/
theorem exists_choice (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (Fin d → Fin d → ℝ) → Fin d → Fin d → ℝ, Measurable f ∧
      (∀ K, (Matrix.of (f K))ᵀ * Matrix.of (f K) = 1 ∧ Matrix.of (f K) * (Matrix.of (f K))ᵀ = 1) ∧
      ∀ K, (Matrix.of K).PosSemidef → Tidy ε (Matrix.of K) (Matrix.of (f K)) := by
  classical
  let p : ℕ → (Fin d → Fin d → ℝ) → Prop := fun k K =>
    Tidy ε (Matrix.of K) (turn d k).1 ∨ ∀ k, ¬Tidy ε (Matrix.of K) (turn d k).1
  have hp : ∀ K, ∃ k, p k K := fun K => by
    by_cases h : ∃ k, Tidy ε (Matrix.of K) (turn d k).1
    · exact ⟨h.choose, Or.inl h.choose_spec⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have mp : ∀ k, MeasurableSet {K | p k K} := fun k => by
    have h1 : {K | p k K} = {K | Tidy ε (Matrix.of K) (turn d k).1} ∪
        ⋂ k, {K | Tidy ε (Matrix.of K) (turn d k).1}ᶜ := by
      ext K; simp [p]
    rw [h1]
    exact (measurableSet_tidy ε _).union
      (MeasurableSet.iInter fun k => (measurableSet_tidy ε _).compl)
  refine ⟨fun K => (turn d (Nat.find (hp K))).1,
    Measurable.find (f := fun k _ => (turn d k).1) (fun k => measurable_const) mp hp,
    fun K => (turn d _).2, fun K hK => ?_⟩
  rcases Nat.find_spec (hp K) with h | h
  · exact h
  · obtain ⟨k, hk⟩ := exists_turn hK hε
    exact absurd hk (h k)

end Access.Axes

#print axioms Access.Axes.exists_choice
