import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The signed-subset estimate in Proposition "Explicit unrestricted fits".
The units here are per ambient coordinate. To obtain the rates per
observation multiply both by d/n. -/

noncomputable section
namespace Access.Sparse
open Real

def single (s : ℝ) := (s - log (1+s))/2
def tilt (s z : ℝ) := s / ((1+s)*(1+z))
def pair (s z : ℝ) :=
  tilt s z * (1+s) + log (1-tilt s z) +
    log (1-z*(tilt s z)^2/(1-tilt s z)^2)/2

theorem small_tilt {s z r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hz : 0 ≤ z) (hr : r ≤ 1) : 0 ≤ tilt s z ∧ tilt s z * (1+r) < 1 := by
  unfold tilt
  constructor
  · positivity
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hr), mul_nonneg hs hz]

theorem single_defect {x : ℝ} (hx : 0 ≤ x) :
    x - log (1+x) ≤ x^2/2 := by
  have h := le_log_one_add_of_nonneg hx
  have h' : x - x^2/2 ≤ 2*x/(x+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hx 3]
  linarith

theorem log_loss {y : ℝ} (hy : y < 1) :
    -log (1-y) ≤ y/(1-y) := by
  have hp : 0 < 1-y := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  refine h.trans ?_
  exact le_of_eq (by field_simp; ring)

def xterm (s z : ℝ) := s*z/(1+z)
def yterm (s z : ℝ) := z*s^2/(1+z+z*s)^2

theorem saving_identity {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) :
    2*single s - pair s z =
      xterm s z - log (1+xterm s z) - log (1-yterm s z)/2 := by
  have ha : 1 - tilt s z = (1+xterm s z)/(1+s) := by
    unfold tilt xterm
    field_simp
    ring
  have hb : z * tilt s z ^ 2 / (1 - tilt s z) ^ 2 = yterm s z := by
    rw [ha]
    unfold tilt xterm yterm
    have hc : 1+s*z/(1+z) = (1+z+z*s)/(1+z) := by field_simp
    rw [hc]
    field_simp
  have hc : s - tilt s z*(1+s) = xterm s z := by
    unfold tilt xterm
    field_simp
    ring
  have hx : 0 ≤ xterm s z := by unfold xterm; positivity
  unfold single pair
  rw [hb, ha, log_div (by positivity) (by positivity)]
  linarith

theorem yterm_bound {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hz : 0 ≤ z) :
    yterm s z < 1 ∧ yterm s z / (1-yterm s z) ≤ z*s^2/(1+z)^2 := by
  have h : (1+z)^2 ≤ (1+z+z*s)^2 - z*s^2 := by
    have h' : 0 ≤ z*s*(2*(1+z)-s+z*s) :=
      mul_nonneg (by positivity) (by nlinarith [mul_nonneg hz hs])
    linarith
  have h1 : 0 < (1+z+z*s)^2 - z*s^2 :=
    lt_of_lt_of_le (by positivity) h
  unfold yterm
  have h2 : z*s^2 / (1+z+z*s)^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨h2, ?_⟩
  calc
    _ = z*s^2 / ((1+z+z*s)^2 - z*s^2) := by
      have h3 : 0 < 1 - z*s^2 / (1+z+z*s)^2 := sub_pos.mpr h2
      rw [div_eq_div_iff h3.ne' h1.ne']
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) h

theorem saving {s z : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hz : 0 ≤ z) :
    2*single s - pair s z ≤ s^2*z/(2*(1+z)) := by
  obtain ⟨h1,h2⟩ := yterm_bound hs hs' hz
  rw [saving_identity hs hz]
  have h3 : 0 ≤ xterm s z := by unfold xterm; positivity
  calc
    _ ≤ (xterm s z)^2/2 + (z*s^2/(1+z)^2)/2 := by
      linarith [log_loss h1, single_defect h3]
    _ = _ := by unfold xterm; field_simp; ring

end Access.Sparse

#print axioms Access.Sparse.small_tilt
#print axioms Access.Sparse.single_defect
#print axioms Access.Sparse.log_loss
#print axioms Access.Sparse.saving_identity
#print axioms Access.Sparse.yterm_bound
#print axioms Access.Sparse.saving
