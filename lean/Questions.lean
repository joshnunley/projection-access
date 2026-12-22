import Simulation
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Reduce.lean (first part).

/-! A procedure which asks few scalar questions and returns a frame can be run with few matrix
products on a coupled matrix which is close in operator norm. -/

open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Access (Procedure Reply)
open Access.Exposure
variable {r : ℕ}

/-- A procedure that returns another frame, computed from the seed and the replies. -/
def reframe {Ω : Type*} [MeasurableSpace Ω] {n d w r r' : ℕ} (P : Procedure Ω n d w r') {F : Ω × Access.Reply n d w → Matrix (Fin d) (Fin r) ℝ} (hF : Measurable F)
    (ho : ∀ x, (F x)ᵀ * F x = 1) : Procedure Ω n d w r where
  forward := P.forward
  backward := P.backward
  frame := F
  forward_meas := P.forward_meas
  backward_meas := P.backward_meas
  frame_meas := hF
  orth := ho

theorem reframe_output {Ω : Type*} [MeasurableSpace Ω] {n d w r r' : ℕ} (P : Procedure Ω n d w r') {F : Ω × Access.Reply n d w → Matrix (Fin d) (Fin r) ℝ} (hF : Measurable F)
    (ho : ∀ x, (F x)ᵀ * F x = 1) (m : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : (reframe P hF ho).output m ω X = F (ω, P.replies ω X m) := by
  have h : (reframe P hF ho).replies ω X m = P.replies ω X m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Procedure.replies, ih]; rfl
  rw [Procedure.output, h]; rfl

/-- **Few scalar questions can be replaced by few matrix products, for procedures that return frames.** -/
theorem survey_by_products {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) : ∃ κ > 0, ∃ a > 0, ∃ N₀ : ℕ, ∀ N n d r k : ℕ, N₀ ≤ N → (n : ℝ) + d ≤ C₀ * N → (k : ℝ) ≤ κ * (N : ℝ) ^ 2 →
    ∀ S : Survey Unit n d r, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (m : ℕ) (P : Procedure Ω n d 1 r)
      (Γ : Measure (Matrix (Fin n) (Fin d) ℝ × (Ω × Matrix (Fin n) (Fin d) ℝ))),
      (m : ℝ) ≤ ε * N ∧ Γ.map Prod.fst = gmat (Fin n) (Fin d) ∧ Γ.map Prod.snd = ν.prod (gmat (Fin n) (Fin d)) ∧
      (∀ᵐ x ∂Γ, S.output k () x.1 = P.output m x.2.1 x.2.2) ∧ Γ {x | ¬ Simulate.Big (ε * √N) (x.1 - x.2.2)} ≤ ENNReal.ofReal (Real.exp (-(a * N))) := by
  obtain ⟨κ, hκ, a, ha, N₀, H⟩ := Simulate.questions_by_products hC₀ hε
  refine ⟨κ, hκ, a, ha, N₀, fun N n d r k hN hnd hk S => ?_⟩
  obtain ⟨Ω, mΩ, ν, hν, m, P, D, Γ, hD, g1, g2, g3, g4, g5⟩ := H N n d k hN hnd hk S.ask S.ask_meas
  refine ⟨Ω, mΩ, ν, hν, m, reframe P (F := fun x => S.frame ((), D x)) (S.frame_meas.comp (measurable_const.prodMk hD)) (fun _ => S.orth _), Γ, g1, g2, g3, ?_, g5⟩
  filter_upwards [g4] with x hx
  rw [reframe_output, Survey.output, hx]

end Multi
#print axioms Multi.survey_by_products
