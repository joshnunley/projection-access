import Hermitian

/-! A fixed finite list suffices on a compact exceptional set. The
number of rows of the realization may depend on the cross Gram. -/
namespace Access.Rotation
noncomputable section
open Matrix
variable {s : Type} [Fintype s]

def compatible (K B : M s s) : Prop :=
  ∃ (d : ℕ) (Q R : M (Fin d) s), Qᵀ*Q = K ∧ Rᵀ*R = K ∧ Qᵀ*R = B

structure Probe (s : Type) where
  x : s → ℝ
  y : s → ℝ
  n : ℕ
  pos : 0 < n
  margin : ℝ
  strict : 0 < margin

def fails (a : Probe s) (B : M s s) :=
  (test B a.x a.y ^ a.n).re < -a.margin

theorem witness {K B : M s s} (h : compatible K B)
    (bad : ¬(B.PosSemidef ∧ (K-B).PosSemidef)) : ∃ a, fails a B := by
  obtain ⟨_,Q,R,hq,hr,hb⟩ := h
  have e : ¬ ∀ x y, ∀ n : ℕ, 0 ≤ (test B x y ^ n).re :=
    fun t => bad (interval hq hr hb t)
  push Not at e
  obtain ⟨x,y,n,hn⟩ := e
  have hp : 0 < n := by
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero h
    norm_num [this] at hn
  refine ⟨⟨x,y,n,hp,-(test B x y ^ n).re/2,by linarith⟩,?_⟩
  simp only [fails]
  linarith

theorem finite_tests {K : M s s} {C : Set (M s s)} (hc : IsCompact C)
    (grams : ∀ B ∈ C, compatible K B)
    (bad : ∀ B ∈ C, ¬(B.PosSemidef ∧ (K-B).PosSemidef)) :
    ∃ p : Finset (Probe s), ∀ B ∈ C, ∃ a ∈ p, fails a B := by
  let U (a : Probe s) := {B : M s s | fails a B}
  have op (a) : IsOpen (U a) :=
    isOpen_lt (test_continuous a.x a.y a.n) continuous_const
  have cov : C ⊆ ⋃ a, U a :=
    fun B hB => Set.mem_iUnion.mpr (witness (grams B hB) (bad B hB))
  obtain ⟨p,hp⟩ := hc.elim_finite_subcover U op cov
  refine ⟨p,fun _ hB => ?_⟩
  obtain ⟨i,hi,e⟩ := Set.mem_iUnion₂.mp (hp hB)
  exact ⟨i,hi,e⟩

end
end Access.Rotation
#print axioms Access.Rotation.witness
#print axioms Access.Rotation.finite_tests
