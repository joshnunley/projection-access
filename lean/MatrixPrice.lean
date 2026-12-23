import StieltjesSum
import CoarseView

-- Copied from the empty-bands companion, commit 454d7fe, lean/MatrixPrice.lean.

/-! Prices for one schedule, as in Section 8 of the paper on stable projections. A continuous
schedule is a continuous increasing path of matrices from zero to the identity, and a price is a
continuous increasing path of positive definite matrices. Integrals against matrix increments use
the trace pairing, entry by entry. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band

local notation "I" => unitInterval

variable {r : ℕ}

/-- The trace pairing of two matrices. -/
def tracePair (A B : Matrix (Fin r) (Fin r) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- A continuous path of matrices that increases in matrix order. Only its values on `[0, 1]`
matter. -/
structure MatrixPath (r : ℕ) where
  val : ℝ → Matrix (Fin r) (Fin r) ℝ
  cont : Continuous val
  mono : ∀ s t, s ≤ t → (val t - val s).PosSemidef

/-- A continuous schedule. -/
structure PathSchedule (r : ℕ) extends MatrixPath r where
  zero : val 0 = 0
  one : val 1 = 1

/-- A price. -/
structure PathPrice (r : ℕ) extends MatrixPath r where
  pos : ∀ t, (val t).PosDef

lemma form_cont {A : ℝ → Matrix (Fin r) (Fin r) ℝ} (h : Continuous A) (a : Fin r → ℝ) :
    Continuous fun t => a ⬝ᵥ A t *ᵥ a :=
  continuous_const.dotProduct (h.matrix_mulVec continuous_const)

/-- The quadratic form of a path in one direction, a continuous nondecreasing function. -/
def MatrixPath.form (A : MatrixPath r) (a : Fin r → ℝ) : StieltjesFunction ℝ where
  toFun t := a ⬝ᵥ A.val t *ᵥ a
  mono' s t hst := by
    have h := form_nonneg (A.mono s t hst) a
    rw [form_sub] at h
    exact sub_nonneg.1 h
  right_continuous' _ := (form_cont A.cont a).continuousWithinAt

/-- The Stieltjes integral of a function against one entry of a path. For a symmetric matrix the
entry `i j` is half the form at `eᵢ + eⱼ` minus the forms at `eᵢ` and `eⱼ`. -/
def MatrixPath.entry (A : MatrixPath r) (g : ℝ → ℝ) (i j : Fin r) : ℝ :=
  (∫ t in Ioc (0 : ℝ) 1, g t ∂(A.form (Pi.single i 1 + Pi.single j 1)).measure -
    ∫ t in Ioc (0 : ℝ) 1, g t ∂(A.form (Pi.single i 1)).measure -
    ∫ t in Ioc (0 : ℝ) 1, g t ∂(A.form (Pi.single j 1)).measure) / 2

/-- The integral of the trace pairing with the increments of a path. -/
def MatrixPath.integral (A : MatrixPath r) (g : ℝ → Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ i, ∑ j, A.entry (fun t => g t i j) i j

/-- The number `V(S, K)` of the paper. -/
def PathSchedule.budget (S : PathSchedule r) (K : PathPrice r) : ℝ := S.integral K.val

/-! ### Sums over grids -/

lemma entry_of_forms {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef) (i j : Fin r) :
    B i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ B *ᵥ (Pi.single i 1 + Pi.single j 1) -
      Pi.single i 1 ⬝ᵥ B *ᵥ Pi.single i 1 - Pi.single j 1 ⬝ᵥ B *ᵥ Pi.single j 1) / 2 := by
  have h : B j i = B i j := by simpa using hB.isHermitian.apply i j
  simp only [mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
    mulVec_single_one, col_apply]
  rw [h]; ring

/-- A function whose entries are bounded and have countably many jumps. -/
structure Gentle (g : ℝ → Matrix (Fin r) (Fin r) ℝ) : Prop where
  bound : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |g t i j| ≤ C
  jumps : ∀ i j, {t | ¬ ContinuousAt (fun t => g t i j) t}.Countable

/-- **The integral is the limit of sums over uniform grids**, with values taken at any fixed
relative position in the cells. -/
theorem MatrixPath.integral_tendsto (A : MatrixPath r) {g : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hg : Gentle g) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun N : ℕ => ∑ l ∈ Finset.range (N + 1), tracePair (g (((l : ℝ) + θ) / ((N : ℝ) + 1)))
      (A.val (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - A.val ((l : ℝ) / ((N : ℝ) + 1)))) atTop
      (𝓝 (A.integral g)) := by
  obtain ⟨C, hC⟩ := hg.bound
  have h2 : ∀ i j, ∀ a : Fin r → ℝ, Tendsto (fun N : ℕ => ∑ l ∈ Finset.range (N + 1),
      g (((l : ℝ) + θ) / ((N : ℝ) + 1)) i j * (A.form a (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) -
        A.form a ((l : ℝ) / ((N : ℝ) + 1)))) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, g t i j ∂(A.form a).measure)) := fun i j a =>
    stieltjes_lim (f := A.form a) (form_cont A.cont a) (fun t ht => hC t ht i j) (hg.jumps i j)
      h0 h1
  have h3 : Tendsto (fun N : ℕ => ∑ i, ∑ j, ((∑ l ∈ Finset.range (N + 1),
      g (((l : ℝ) + θ) / ((N : ℝ) + 1)) i j * (A.form (Pi.single i 1 + Pi.single j 1)
        (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - A.form (Pi.single i 1 + Pi.single j 1)
        ((l : ℝ) / ((N : ℝ) + 1))) -
      ∑ l ∈ Finset.range (N + 1), g (((l : ℝ) + θ) / ((N : ℝ) + 1)) i j *
        (A.form (Pi.single i 1) (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) -
          A.form (Pi.single i 1) ((l : ℝ) / ((N : ℝ) + 1))) -
      ∑ l ∈ Finset.range (N + 1), g (((l : ℝ) + θ) / ((N : ℝ) + 1)) i j *
        (A.form (Pi.single j 1) (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) -
          A.form (Pi.single j 1) ((l : ℝ) / ((N : ℝ) + 1)))) / 2)) atTop (𝓝 (A.integral g)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (((h2 i j _).sub (h2 i j _)).sub (h2 i j _)).div_const 2
  refine h3.congr fun N => ?_
  simp only [tracePair]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib _ _, ← Finset.sum_sub_distrib _ _, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hle : (l : ℝ) / ((N : ℝ) + 1) ≤ ((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  rw [entry_of_forms (A.mono _ _ hle) i j]
  simp only [form_sub]
  simp only [MatrixPath.form]
  ring

end Band

#print axioms Band.MatrixPath.integral_tendsto
