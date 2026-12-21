import Select

/-! Orthogonal decomposition with a delay. The total Gram of the augmented
displacement is specified by the row weights. The projected residual bound
is precisely the amount still outstanding after the current row. -/
namespace Access.Design
noncomputable section
open Finset Submodule
variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : ℕ → Submodule ℝ H} [∀ i, (A i).HasOrthogonalProjection]
  {D : X →ₗ[ℝ] H} {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ} {v : ℕ → H}

omit [FiniteDimensional ℝ X] [∀ i, (A i).HasOrthogonalProjection] in
theorem Selection.append (s : Selection A D l n v) {w : H} (hw : w ∈ A n)
    (nn : ‖w‖ = 1) (ort : ∀ i < n, inner ℝ (v i) w = 0)
    (cross : ∀ x, inner ℝ w (D x) = l n x) :
    Selection A D l (n+1) (Function.update v n w) := by
  constructor
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simpa using hw
    rw [Function.update_of_ne lt.ne]
    exact s.available i lt
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simpa using nn
    rw [Function.update_of_ne lt.ne]
    exact s.unit i lt
  · intro i hi j hj hne
    by_cases eq : i = n
    · subst i
      rw [Function.update_self, Function.update_of_ne hne.symm, real_inner_comm]
      exact ort j (by omega)
    rw [Function.update_of_ne eq]
    by_cases ej : j = n
    · subst j
      rw [Function.update_self]
      exact ort i (by omega)
    rw [Function.update_of_ne ej]
    exact s.orth i (by omega) j (by omega) hne
  · intro i hi x
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simpa using cross x
    rw [Function.update_of_ne lt.ne]
    exact s.cross i lt x

theorem construct (mon : Monotone A) (space : ¬FiniteDimensional ℝ (A 0))
    (cover : ∀ i < n, ∀ x, (∑ k ∈ range (i+1), (l k x)^2) ≤
      ‖(A i).starProjection (D x)‖^2) :
    ∃ v, Selection A D l n v := by
  induction n with
  | zero => exact ⟨fun _ => 0, by constructor <;> simp⟩
  | succ n ih =>
    obtain ⟨v,sel⟩ := ih (fun i hi => cover i (Nat.lt_succ_of_lt hi))
    obtain ⟨w,hw,hn,ho,hx⟩ := sel.next mon space (cover n (by omega))
    exact ⟨_,sel.append hw hn ho hx⟩

omit [FiniteDimensional ℝ X] [∀ i, (A i).HasOrthogonalProjection] in
theorem Selection.exhaust (s : Selection A D l n v)
    (total : ∀ x, ‖D x‖^2 = ∑ i ∈ range n, (l i x)^2) (x : X) :
    D x = ∑ i ∈ range n, l i x • v i := by
  have h := s.loss x (D x) (fun i hi => s.cross i hi x)
  rw [total, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, spent_apply] at h
  exact h

theorem decomposition (mon : Monotone A) (space : ¬FiniteDimensional ℝ (A 0))
    (total : ∀ x, ‖D x‖^2 = ∑ i ∈ range n, (l i x)^2)
    (delay : ∀ i < n, ∀ x, ‖D x - (A i).starProjection (D x)‖^2 ≤
      (∑ k ∈ range n, (l k x)^2) - ∑ k ∈ range (i+1), (l k x)^2) :
    ∃ v, Selection A D l n v ∧ ∀ x, D x = ∑ i ∈ range n, l i x • v i := by
  have h (i) (hi : i < n) (x : X) :
      (∑ k ∈ range (i+1), (l k x)^2) ≤ ‖(A i).starProjection (D x)‖^2 := by
    have e := delay i hi x
    have hm : (A i).starProjection (D x) ∈ A i :=
      ((A i).orthogonalProjectionOnto (D x)).property
    have hh := project hm (D x)
    rw [real_inner_self_eq_norm_sq, real_inner_comm] at hh
    rw [norm_sub_sq_real, total] at e
    linarith
  obtain ⟨v,sel⟩ := construct mon space h
  exact ⟨v,sel,sel.exhaust total⟩
end
end Access.Design
#print axioms Access.Design.Selection.append
#print axioms Access.Design.construct
#print axioms Access.Design.Selection.exhaust
#print axioms Access.Design.decomposition
