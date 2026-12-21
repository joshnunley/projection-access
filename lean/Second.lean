import Compensate

/-! Sum the joint bounds over the second support and its relative signs.
Divide by count U S and average over the first signed support to obtain
the bound for the second moment of the successful fraction. -/
namespace Access.Sparse
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def majorant (S T : Finset ι) (σ : ι → Bool) (d s t : ℝ) :=
  (if #S*t ≤ |signed (S ∩ T) σ| then (1:ℝ) else 0) * exp (-d * pair s (t^2))

theorem cover (S T : Finset ι) (σ : ι → Bool) (d s : ℝ) (hk : 0 < #S) :
    exp (-d * pair s ((absolute S T σ)^2)) ≤
      ∑ j ∈ range (#S+1), majorant S T σ d s ((j:ℝ)/#S) := by
  obtain ⟨j,hj,he⟩ := discrete S T σ
  have h : (#S : ℝ) * absolute S T σ = |signed (S ∩ T) σ| := by
    unfold absolute
    field_simp
  refine le_trans ?_ (single_le_sum (f := fun j : ℕ => majorant S T σ d s (j/#S))
    (fun _ _ => by unfold majorant; split <;> positivity) hj)
  rw [← he, majorant, if_pos h.le, one_mul]

theorem second {U S : Finset ι} {q L d s : ℝ} (sub : S ⊆ U) (hk : 0 < #S)
    (hq : (#S : ℝ) = q*#U) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hL : 0 ≤ L) (hlog : q*exp L ≤ 1)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (slack : d*s^2/4 ≤ #S*(L-1))
    (J : Finset ι → (ι → Bool) → ℝ)
    (joint : ∀ T ∈ family U (#S), ∀ σ, J T σ ≤ exp (-d * pair s ((absolute S T σ)^2))) :
    (∑ T ∈ family U (#S), ∑ σ, J T σ) ≤
      count U S * (2 * ((#S:ℝ)+1) * exp (-2*d*single s)) := by
  let w := fun (j : ℕ) (T : Finset ι) (σ : ι → Bool) =>
    majorant S T σ d s (j/#S)
  have e (j : ℕ) : (∑ T ∈ family U (#S), ∑ σ, w j T σ) ≤
      2*count U S * exp (-2*d*single s) := by
    have h := compensate sub hq h0 h1 hL hlog (t := (j:ℝ)/#S) (by positivity)
      hd hs hs' slack
    simpa only [hits, sum_mul, w, majorant] using h
  calc
    _ ≤ ∑ T ∈ family U (#S), ∑ σ, ∑ j ∈ range (#S+1), w j T σ :=
      sum_le_sum fun T hT => sum_le_sum fun σ _ =>
        (joint T hT σ).trans (cover S T σ d s hk)
    _ = ∑ j ∈ range (#S+1), ∑ T ∈ family U (#S), ∑ σ, w j T σ := by
      rw [sum_comm (s := range (#S+1))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _j ∈ range (#S+1), 2*count U S * exp (-2*d*single s) := sum_le_sum fun j _ => e j
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

end
end Access.Sparse
#print axioms Access.Sparse.cover
#print axioms Access.Sparse.second
