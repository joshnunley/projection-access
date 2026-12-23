import PathLimit
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.CStarAlgebra.Matrix

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathVectors.lean.

/-! Vectors in a Hilbert space whose inner products are the values of an increasing matrix path at
the smaller of two times. They come from the reproducing kernel of the path. -/

noncomputable section
open Set Matrix
open scoped RealInnerProductSpace
namespace Band

variable {r : ℕ}

/-- The kernel of an increasing path is positive semidefinite. -/
lemma min_kernel (v : ℝ → Fin r → ℝ) (s : Finset ℝ) :
    ∀ G : ℝ → Matrix (Fin r) (Fin r) ℝ, (∀ x ∈ s, (G x).PosSemidef) →
      (∀ x y, x ≤ y → (G y - G x).PosSemidef) →
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, v x ⬝ᵥ G (min x y) *ᵥ v y := by
  classical
  induction s using Finset.induction_on_min with
  | empty => intro G _ _; simp
  | insert a s ha ih =>
    intro G h0 hm
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 := ih (fun x => G x - G a) (fun x hx => hm a x (ha x hx).le)
      (fun x y hxy => by rw [sub_sub_sub_cancel_right]; exact hm x y hxy)
    have h2 := form_nonneg (h0 a (Finset.mem_insert_self a s)) (v a + ∑ x ∈ s, v x)
    have e1 : ∀ y ∈ s, min a y = a := fun y hy => min_eq_left (ha y hy).le
    have e2 : ∀ y ∈ s, min y a = a := fun y hy => min_eq_right (ha y hy).le
    have e3 : ∑ y ∈ insert a s, v a ⬝ᵥ G (min a y) *ᵥ v y =
        v a ⬝ᵥ G a *ᵥ v a + ∑ y ∈ s, v a ⬝ᵥ G a *ᵥ v y := by
      rw [Finset.sum_insert hn, min_self]
      congr 1
      exact Finset.sum_congr rfl fun y hy => by rw [e1 y hy]
    have e4 : ∑ x ∈ s, ∑ y ∈ insert a s, v x ⬝ᵥ G (min x y) *ᵥ v y =
        ∑ x ∈ s, v x ⬝ᵥ G a *ᵥ v a + ∑ x ∈ s, ∑ y ∈ s, v x ⬝ᵥ G (min x y) *ᵥ v y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => by rw [Finset.sum_insert hn, e2 x hx]
    rw [Finset.sum_insert hn, e3, e4]
    simp only [sub_mulVec, dotProduct_sub, Finset.sum_sub_distrib] at h1
    simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_sum, sum_dotProduct,
      dotProduct_sum, Finset.sum_add_distrib] at h2
    have e5 : ∑ x ∈ s, ∑ y ∈ s, v y ⬝ᵥ G a *ᵥ v x = ∑ x ∈ s, ∑ y ∈ s, v x ⬝ᵥ G a *ᵥ v y :=
      Finset.sum_comm
    linarith

/-- The kernel as a matrix of operators. -/
def pathKernel (S : PathSchedule r) :
    Matrix ℝ ℝ (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
  Matrix.of fun s t => toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (S.val (clip (min s t)))

lemma pathKernel_psd (S : PathSchedule r) : (pathKernel S).PosSemidef := by
  have key := (RKHS.posSemidef_tfae (K := pathKernel S)).out 0 2
  refine key.2 ⟨?_, fun vv => ?_⟩
  · ext1 s t
    rw [conjTranspose_apply, pathKernel, Matrix.of_apply, Matrix.of_apply, min_comm, ← map_star]
    congr 1
    exact (S.psd (clip_mem _).1).isHermitian
  · have h := min_kernel (fun x => (vv x).ofLp) vv.support (fun x => S.val (clip x))
      (fun x _ => S.psd (clip_mem x).1) fun x y hxy => S.mono _ _ (clip_mono hxy)
    refine h.trans_eq ?_
    simp only [Finsupp.sum, RCLike.re_to_real]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_comm, pathKernel, Matrix.of_apply, inner_toEuclideanCLM, min_comm y x]
    have hs := (S.psd (clip_mem (min x y)).1).isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hs
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

/-- **Vectors with the inner products of a schedule.** -/
theorem path_vectors (S : PathSchedule r) : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (φ : ℝ → Fin r → H),
    ∀ s t a b, ⟪φ s a, φ t b⟫ = S.val (clip (min s t)) a b := by
  have hf : Fact (pathKernel S).PosSemidef := ⟨pathKernel_psd S⟩
  refine ⟨RKHS.OfKernel (pathKernel S), inferInstance, inferInstance, inferInstance,
    fun t a => RKHS.kerFun (RKHS.OfKernel (pathKernel S)) t (EuclideanSpace.single a 1),
    fun s t a b => ?_⟩
  rw [real_inner_comm, ← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel, real_inner_comm,
    pathKernel, Matrix.of_apply, inner_toEuclideanCLM]
  simp

end Band

#print axioms Band.path_vectors
