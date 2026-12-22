import Fields
import Gibbs
import Hermitian
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! **One small step of the interpolation.** A block of the field on the data side is traded for
an independent block that no longer sees the state, and a block is added on the other side. The
expected log of the partition sum can only drop by terms of second order that are under control:
the first order terms cancel by equality of laws, and the second order terms have a sign because
the two gradients have the same Gram matrix. -/

open MeasureTheory ProbabilityTheory Real Matrix Access.Exposure Access.Gibbs Access.Rotation
open scoped ENNReal Topology

namespace Access.Hull

section logs

variable {S : Type} [Fintype S] (ω x : S → ℝ)

/-- The logarithm of an average of exponentials to second order. -/
lemma log_taylor (p0 : ∀ σ, 0 ≤ ω σ) (p1 : ∑ σ, ω σ = 1) {b : ℝ} (hx : ∀ σ, |x σ| ≤ b) :
    |Real.log (∑ σ, ω σ * rexp (x σ)) - ∑ σ, ω σ * x σ -
      (∑ σ, ω σ * x σ ^ 2 - (∑ σ, ω σ * x σ) ^ 2) / 2| ≤ 40 * b ^ 3 := by
  have ne : Nonempty S := by
    by_contra h
    have := not_nonempty_iff.1 h
    simp at p1
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hx ne.some)
  have avg : ∀ (f : S → ℝ) (B : ℝ), (∀ σ, |f σ| ≤ B) → |∑ σ, ω σ * f σ| ≤ B := by
    intro f B h
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun σ => ω σ * B) fun σ _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, p1, one_mul])
    rw [abs_mul, abs_of_nonneg (p0 σ)]
    exact mul_le_mul_of_nonneg_left (h σ) (p0 σ)
  set μ1 := ∑ σ, ω σ * x σ with h1
  set μ2 := ∑ σ, ω σ * x σ ^ 2 with h2
  have m1 : |μ1| ≤ b := avg x b hx
  have m2 : |μ2| ≤ b ^ 2 := avg _ _ fun σ => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx σ) 2
  have m20 : 0 ≤ μ2 := Finset.sum_nonneg fun σ _ => mul_nonneg (p0 σ) (sq_nonneg _)
  rcases le_or_gt b (1 / 4) with small | big
  · set r : S → ℝ := fun σ => rexp (x σ) - 1 - x σ - x σ ^ 2 / 2 with hr
    have rb : ∀ σ, |r σ| ≤ 2 / 9 * b ^ 3 := fun σ => by
      have h := Real.exp_bound (x := x σ) (by linarith [hx σ]) (n := 3) (by norm_num)
      have e : ∑ m ∈ Finset.range 3, x σ ^ m / (m.factorial : ℝ) = 1 + x σ + x σ ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num [Nat.factorial]
      have e2 : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) = 2 / 9 := by
        norm_num [Nat.factorial]
      rw [e, e2] at h
      have : r σ = rexp (x σ) - (1 + x σ + x σ ^ 2 / 2) := by
        simp only [hr]
        ring
      rw [this]
      refine h.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hx σ) 3) (by norm_num)
    set ρ := ∑ σ, ω σ * r σ with hρ
    have ρb : |ρ| ≤ 2 / 9 * b ^ 3 := avg r _ rb
    have total : ∑ σ, ω σ * rexp (x σ) = 1 + (μ1 + μ2 / 2 + ρ) := by
      have e : ∀ σ, ω σ * rexp (x σ) =
          ω σ + (ω σ * x σ + ω σ * x σ ^ 2 / 2 + ω σ * r σ) := fun σ => by
        simp only [hr]
        ring
      simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, p1, ← h1, ← h2, ← hρ]
    set u := μ1 + μ2 / 2 + ρ with hu
    have b2 : b ^ 2 ≤ b / 4 := by nlinarith
    have b3 : b ^ 3 ≤ b ^ 2 / 4 := by nlinarith [sq_nonneg b]
    have ub : |u| ≤ 2 * b := by
      have a1 := abs_add_le (μ1 + μ2 / 2) ρ
      have a2 := abs_add_le μ1 (μ2 / 2)
      rw [abs_div, abs_two] at a2
      rw [← hu] at a1
      linarith
    have u1 : |-u| < 1 := by
      rw [abs_neg]
      linarith
    have lg := Real.abs_log_sub_add_sum_range_le u1 2
    have e : ∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1) = -u + u ^ 2 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [e, sub_neg_eq_add, abs_neg] at lg
    have lg2 : |-u + u ^ 2 / 2 + Real.log (1 + u)| ≤ 16 * b ^ 3 := by
      refine lg.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have c := pow_le_pow_left₀ (abs_nonneg u) ub 3
      have d : (0 : ℝ) ≤ b ^ 3 := pow_nonneg b0 3
      have e1 : (2 * b) ^ 3 = 8 * b ^ 3 := by ring
      have e2 : (0 : ℝ) ≤ b ^ 3 * (1 / 2 - |u|) := mul_nonneg d (by linarith)
      have e3 : (2 : ℕ) + 1 = 3 := rfl
      rw [e3]
      nlinarith
    have rest : |u - u ^ 2 / 2 - μ1 - (μ2 - μ1 ^ 2) / 2| ≤ 2 * b ^ 3 := by
      have e : u - u ^ 2 / 2 - μ1 - (μ2 - μ1 ^ 2) / 2 =
          ρ - (μ2 / 2 + ρ) * (2 * μ1 + μ2 / 2 + ρ) / 2 := by
        rw [hu]
        ring
      have c1 : |μ2 / 2 + ρ| ≤ b ^ 2 := by
        have := abs_add_le (μ2 / 2) ρ
        rw [abs_div, abs_two] at this
        nlinarith [sq_nonneg b]
      have c2 : |2 * μ1 + μ2 / 2 + ρ| ≤ 3 * b := by
        have a1 := abs_add_le (2 * μ1 + μ2 / 2) ρ
        have a2 := abs_add_le (2 * μ1) (μ2 / 2)
        rw [abs_div, abs_mul, abs_two] at a2
        linarith
      have c3 := mul_le_mul c1 c2 (abs_nonneg _) (sq_nonneg b)
      rw [← abs_mul] at c3
      have c4 := abs_sub ρ ((μ2 / 2 + ρ) * (2 * μ1 + μ2 / 2 + ρ) / 2)
      rw [abs_div, abs_two] at c4
      rw [e]
      have : b ^ 2 * (3 * b) = 3 * b ^ 3 := by ring
      have : (0 : ℝ) ≤ b ^ 3 := pow_nonneg b0 3
      linarith
    rw [total]
    have split : Real.log (1 + u) - μ1 - (μ2 - μ1 ^ 2) / 2 =
        (-u + u ^ 2 / 2 + Real.log (1 + u)) + (u - u ^ 2 / 2 - μ1 - (μ2 - μ1 ^ 2) / 2) := by ring
    rw [split]
    have : (0 : ℝ) ≤ b ^ 3 := pow_nonneg b0 3
    exact (abs_add_le _ _).trans (by linarith)
  · have lo : ∀ σ, rexp (-b) ≤ rexp (x σ) := fun σ =>
      Real.exp_le_exp.2 (abs_le.1 (hx σ)).1
    have hi : ∀ σ, rexp (x σ) ≤ rexp b := fun σ => Real.exp_le_exp.2 (abs_le.1 (hx σ)).2
    have lo' : rexp (-b) ≤ ∑ σ, ω σ * rexp (x σ) := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (lo σ) (p0 σ))
      rw [← Finset.sum_mul, p1, one_mul]
    have hi' : ∑ σ, ω σ * rexp (x σ) ≤ rexp b := by
      refine (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hi σ) (p0 σ)).trans_eq ?_
      rw [← Finset.sum_mul, p1, one_mul]
    have pos := (Real.exp_pos (-b)).trans_le lo'
    have l1 := Real.log_le_log (Real.exp_pos _) lo'
    have l2 := Real.log_le_log pos hi'
    rw [Real.log_exp] at l1 l2
    have var1 : μ1 ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) m1 2
    have var0 : 0 ≤ μ2 - μ1 ^ 2 := by
      have e : ∑ σ, ω σ * (x σ - μ1) ^ 2 = μ2 - μ1 ^ 2 := by
        have e1 : ∀ σ, ω σ * (x σ - μ1) ^ 2 =
            ω σ * x σ ^ 2 - 2 * μ1 * (ω σ * x σ) + μ1 ^ 2 * ω σ := fun σ => by ring
        simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p1,
          ← h1, ← h2]
        ring
      rw [← e]
      exact Finset.sum_nonneg fun σ _ => mul_nonneg (p0 σ) (sq_nonneg _)
    have v2 : μ2 ≤ b ^ 2 := (le_abs_self _).trans m2
    have m1' := abs_le.1 m1
    have c : 2 * b + b ^ 2 / 2 ≤ 40 * b ^ 3 := by
      have : 2 + b / 2 ≤ 40 * b ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this b0
      nlinarith
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [m1'.1, m1'.2, sq_nonneg μ1]

variable [Nonempty S]

lemma log_total_add (a x : S → ℝ) :
    Real.log (total (fun _ => 1) fun σ => a σ + x σ) - Real.log (total (fun _ => 1) a) =
      Real.log (∑ σ, pr (fun _ => 1) a σ * rexp (x σ)) := by
  have w : ∀ σ : S, (0 : ℝ) < (fun _ => 1) σ := fun _ => one_pos
  have p := total_pos a w
  have e : total (fun _ => 1) (fun σ => a σ + x σ) =
      total (fun _ => 1) a * ∑ σ, pr (fun _ => 1) a σ * rexp (x σ) := by
    unfold pr
    rw [Finset.mul_sum]
    unfold total at p ⊢
    exact Finset.sum_congr rfl fun σ _ => by
      rw [Real.exp_add]
      field_simp
  have q : 0 < ∑ σ, pr (fun _ => 1) a σ * rexp (x σ) := by
    refine Finset.sum_pos (fun σ _ => mul_pos ?_ (Real.exp_pos _)) Finset.univ_nonempty
    exact div_pos (mul_pos one_pos (Real.exp_pos _)) p
  rw [e, Real.log_mul p.ne' q.ne']
  ring

/-- Tilting by bounded amounts moves the weights little. -/
lemma pr_dist (a x : S → ℝ) {b : ℝ} (hx : ∀ σ, |x σ| ≤ b) :
    ∑ σ, |pr (fun _ => 1) (fun τ => a τ + x τ) σ - pr (fun _ => 1) a σ| ≤ 4 * b := by
  have w : ∀ σ : S, (0 : ℝ) < (fun _ => 1) σ := fun _ => one_pos
  have p0 := pr_nonneg a w
  have q0 := pr_nonneg (fun τ => a τ + x τ) w
  have b0 : 0 ≤ b := (abs_nonneg _).trans (hx (Classical.arbitrary S))
  rcases le_or_gt b (1 / 2) with small | big
  swap
  · refine (Finset.sum_le_sum (g := fun σ =>
      pr (fun _ => 1) (fun τ => a τ + x τ) σ + pr (fun _ => 1) a σ) fun σ _ => ?_).trans ?_
    · refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (q0 σ), abs_of_nonneg (p0 σ)]
    · rw [Finset.sum_add_distrib, pr_sum _ w, pr_sum _ w]
      linarith
  set Z := ∑ σ, pr (fun _ => 1) a σ * rexp (x σ) with hZ
  have lo : rexp (-b) ≤ Z := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hx σ)).1) (p0 σ))
    rw [← Finset.sum_mul, pr_sum _ w, one_mul]
  have hi : Z ≤ rexp b := by
    refine (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hx σ)).2) (p0 σ)).trans_eq ?_
    rw [← Finset.sum_mul, pr_sum _ w, one_mul]
  have Z0 := (Real.exp_pos (-b)).trans_le lo
  have new : ∀ σ, pr (fun _ => 1) (fun τ => a τ + x τ) σ =
      pr (fun _ => 1) a σ * (rexp (x σ) / Z) := fun σ => by
    have p := total_pos a w
    have e : total (fun _ => 1) (fun τ => a τ + x τ) = total (fun _ => 1) a * Z := by
      rw [hZ]
      unfold pr
      rw [Finset.mul_sum]
      unfold total at p ⊢
      exact Finset.sum_congr rfl fun τ _ => by
        rw [Real.exp_add]
        field_simp
    unfold pr
    rw [e, Real.exp_add]
    field_simp
  have each : ∀ σ, |rexp (x σ) / Z - 1| ≤ 4 * b := fun σ => by
    have h1 : rexp (-(2 * b)) ≤ rexp (x σ) / Z := by
      rw [le_div_iff₀ Z0]
      refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hx σ)).1])
    have h2 : rexp (x σ) / Z ≤ rexp (2 * b) := by
      rw [div_le_iff₀ Z0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hx σ)).2])
    have u := Real.abs_exp_sub_one_le (x := 2 * b) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have v := Real.abs_exp_sub_one_le (x := -(2 * b))
      (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * b)] at u
    rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * b)] at v
    have u' := abs_le.1 u
    have v' := abs_le.1 v
    exact abs_le.2 ⟨by linarith [v'.1], by linarith [u'.2]⟩
  refine (Finset.sum_le_sum (g := fun σ => pr (fun _ => 1) a σ * (4 * b)) fun σ _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, pr_sum _ w, one_mul])
  rw [new σ, ← mul_sub_one, abs_mul, abs_of_nonneg (p0 σ)]
  exact mul_le_mul_of_nonneg_left (each σ) (p0 σ)

end logs

/-! ### The partition sum -/

variable {S m d s : Type} [Fintype S] [Nonempty S] [Fintype m] [Fintype d] [Fintype s]
  [DecidableEq s]

/-- The exponent of a state. -/
noncomputable def height (β : ℝ) (T : S → ℝ) (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ)
    (σ : S) : ℝ := -β * energy (A σ) (D σ) + T σ

/-- The log of the partition sum. -/
noncomputable def lz (β : ℝ) (T : S → ℝ) (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ) : ℝ :=
  Real.log (total (fun _ => 1) (height β T A D))

/-- The weights of the states. -/
noncomputable def gib (β : ℝ) (T : S → ℝ) (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ) :
    S → ℝ := pr (fun _ => 1) (height β T A D)

/-- The largest squared norm among the states. -/
noncomputable def top (A : S → Matrix m s ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ => sqn (A σ)

omit [Fintype d] [DecidableEq s] in
lemma le_top (A : S → Matrix m s ℝ) (σ : S) : sqn (A σ) ≤ top A :=
  Finset.le_sup' (fun σ => sqn (A σ)) (Finset.mem_univ σ)

omit [Fintype d] [DecidableEq s] in
lemma top_nonneg (A : S → Matrix m s ℝ) : 0 ≤ top A :=
  (sqn_nonneg _).trans (le_top A (Classical.arbitrary S))

/-- The chance that two independent states are far apart. -/
noncomputable def apart (ω : S → ℝ) (far : S → S → Prop) [DecidableRel far] : ℝ :=
  ∑ σ, ∑ τ, ω σ * ω τ * if far σ τ then 1 else 0

omit [Fintype S] [Nonempty S] [Fintype d] in
lemma continuous_height {X : Type*} [TopologicalSpace X] (β : ℝ) (T : S → ℝ)
    {A : X → S → Matrix m s ℝ} {D : X → S → Matrix s s ℝ}
    (hA : ∀ σ, Continuous fun x => A x σ) (hD : ∀ σ, Continuous fun x => D x σ) (σ : S) :
    Continuous fun x => height β T (A x) (D x) σ :=
  (continuous_const.mul (continuous_energy.comp ((hA σ).prodMk (hD σ)))).add continuous_const

lemma continuous_lz {X : Type*} [TopologicalSpace X] (β : ℝ) (T : S → ℝ)
    {A : X → S → Matrix m s ℝ} {D : X → S → Matrix s s ℝ}
    (hA : ∀ σ, Continuous fun x => A x σ) (hD : ∀ σ, Continuous fun x => D x σ) :
    Continuous fun x => lz β T (A x) (D x) := by
  unfold lz total
  refine Continuous.log ?_ fun x => ?_
  · exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_height β T hA hD σ).rexp
  · exact (total_pos (height β T (A x) (D x)) fun _ => one_pos).ne'

lemma continuous_gib {X : Type*} [TopologicalSpace X] (β : ℝ) (T : S → ℝ)
    {A : X → S → Matrix m s ℝ} {D : X → S → Matrix s s ℝ}
    (hA : ∀ σ, Continuous fun x => A x σ) (hD : ∀ σ, Continuous fun x => D x σ) (σ : S) :
    Continuous fun x => gib β T (A x) (D x) σ := by
  unfold gib pr total
  refine Continuous.div ?_ ?_ fun x => ?_
  · exact continuous_const.mul (continuous_height β T hA hD σ).rexp
  · exact continuous_finsetSum _ fun τ _ => continuous_const.mul
      (continuous_height β T hA hD τ).rexp
  · exact (total_pos (height β T (A x) (D x)) fun _ => one_pos).ne'

/-- The log of the partition sum is squeezed between the extreme exponents. -/
lemma lz_bounds (β : ℝ) (T : S → ℝ) (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ) {t : ℝ}
    (ht : ∀ σ, |T σ| ≤ t) {e : ℝ} (he : ∀ σ, e ≤ energy (A σ) (D σ))
    {σ₀ : S} {e₀ : ℝ} (h0 : energy (A σ₀) (D σ₀) ≤ e₀) {β0 : 0 ≤ β} :
    -β * e₀ - t ≤ lz β T A D ∧ lz β T A D ≤ Real.log (Fintype.card S) - β * e + t := by
  have p := total_pos (height β T A D) (w := fun _ => 1) fun _ => one_pos
  constructor
  · have h1 : rexp (height β T A D σ₀) ≤ total (fun _ => 1) (height β T A D) := by
      unfold total
      refine le_trans (le_of_eq (one_mul _).symm) ?_
      exact Finset.single_le_sum (f := fun σ => 1 * rexp (height β T A D σ))
        (fun _ _ => mul_nonneg zero_le_one (Real.exp_pos _).le) (Finset.mem_univ σ₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    refine le_trans ?_ h2
    unfold height
    have := mul_le_mul_of_nonneg_left h0 β0
    have := (abs_le.1 (ht σ₀)).1
    linarith
  · have h1 : total (fun _ => 1) (height β T A D) ≤ Fintype.card S * rexp (-β * e + t) := by
      unfold total
      rw [← Finset.card_univ, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_
      rw [one_mul]
      refine Real.exp_le_exp.2 ?_
      unfold height
      have := mul_le_mul_of_nonneg_left (he σ) β0
      have := (abs_le.1 (ht σ)).2
      linarith
    have h2 := Real.log_le_log p h1
    have c : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    rw [Real.log_mul c.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    unfold lz
    linarith

lemma abs_lz_le {β : ℝ} (β0 : 0 ≤ β) (T : S → ℝ) (A : S → Matrix m s ℝ)
    (D : S → Matrix s s ℝ) :
    |lz β T A D| ≤ Real.log (Fintype.card S) + β / 2 * (∑ σ, sqn (A σ)) + ∑ σ, |T σ| := by
  have ht : ∀ σ, |T σ| ≤ ∑ τ, |T τ| := fun σ =>
    Finset.single_le_sum (f := fun τ => |T τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  set σ₀ : S := Classical.arbitrary S
  have h0 : energy (A σ₀) (D σ₀) ≤ (∑ σ, sqn (A σ)) / 2 :=
    (energy_le_self _ _).trans (div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun σ => sqn (A σ)) (fun _ _ => sqn_nonneg _)
        (Finset.mem_univ σ₀)) zero_le_two)
  have h := lz_bounds β T A D ht (e := 0) (fun σ => energy_nonneg _ _) h0 (β0 := β0)
  have c : 0 ≤ Real.log (Fintype.card S) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have sq0 : 0 ≤ β / 2 * (∑ σ, sqn (A σ)) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sqn_nonneg _)
  have e : -β * ((∑ σ, sqn (A σ)) / 2) = -(β / 2 * (∑ σ, sqn (A σ))) := by ring
  rw [e] at h
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### Small facts on the pieces -/

lemma size_mul_le {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (A : Matrix a b ℝ)
    (B : Matrix b c ℝ) : size (A * B) ≤ size A * size B := by
  unfold size
  have h : ∀ i j, |(A * B) i j| ≤ ∑ k, |A i k| * |B k j| := fun i j => by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun k _ => abs_mul _ _
  have col : ∀ k, ∑ j, |B k j| ≤ ∑ k, ∑ j, |B k j| := fun k =>
    Finset.single_le_sum (f := fun k => ∑ j, |B k j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.sum_le_sum fun j _ => h i j).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (col k) (abs_nonneg _)

lemma size_transpose {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    size Aᵀ = size A := by
  unfold size
  rw [Finset.sum_comm]
  rfl

lemma sqn_transpose {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    sqn Aᵀ = sqn A := by
  unfold sqn
  rw [Finset.sum_comm]
  rfl

lemma sqn_mul_le_sqn {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (A : Matrix a b ℝ)
    (B : Matrix b c ℝ) : sqn (A * B) ≤ sqn A * sqn B := by
  unfold sqn
  have h : ∀ i j, (A * B) i j ^ 2 ≤ (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  rw [Finset.sum_comm (f := fun k j => B k j ^ 2), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma pairing_eq_dot {a b : Type} [Fintype a] [Fintype b] (P : Matrix b b ℝ)
    (A B : Matrix a b ℝ) : pairing P A B = dot (A * Pᵀ) B := by
  unfold pairing
  rw [dot_eq_trace, transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma abs_pairing_le {a b : Type} [Fintype a] [Fintype b] (P : Matrix b b ℝ)
    (A B : Matrix a b ℝ) : |pairing P A B| ≤ √(sqn P) * √(sqn A) * √(sqn B) := by
  rw [pairing_eq_dot]
  refine (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  rw [mul_comm, ← sqrt_mul (sqn_nonneg A)]
  refine sqrt_le_sqrt ((sqn_mul_le_sqn _ _).trans_eq ?_)
  rw [sqn_transpose]

lemma pairing_sub_left {a b : Type} [Fintype a] [Fintype b] (P Q : Matrix b b ℝ)
    (A B : Matrix a b ℝ) : pairing (P - Q) A B = pairing P A B - pairing Q A B := by
  unfold pairing
  rw [Matrix.sub_mul, trace_sub]

lemma pairing_split {a b : Type} [Fintype a] [Fintype b] (P : Matrix b b ℝ)
    (A A' B B' : Matrix a b ℝ) :
    pairing P A' B' - pairing P A B = pairing P (A' - A) B' + pairing P A (B' - B) := by
  unfold pairing
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, trace_sub,
    trace_sub]
  ring

/-! ### Laws of the three increments -/

omit [DecidableEq s] in
lemma dot_rmul {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (V : Matrix a c ℝ)
    (Z : Matrix a b ℝ) (M : Matrix b c ℝ) : dot V (Z * M) = dot (V * Mᵀ) Z := by
  rw [dot_eq_trace, dot_eq_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc]

omit [DecidableEq s] in
/-- The covariance of two linear readings of the same Gaussian block. -/
lemma integral_dot_rmul {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (V V' : Matrix a c ℝ)
    (M M' : Matrix b c ℝ) :
    ∫ Z, dot V (Z * M) * dot V' (Z * M') ∂(gmat a b) = pairing (M'ᵀ * M) V V' := by
  simp only [dot_rmul]
  rw [integral_dot_mul]
  unfold pairing
  rw [dot_eq_trace, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc (M * Vᵀ) V' M'ᵀ, trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq s] in
lemma dot_tmul {a b : Type} [Fintype a] [Fintype b] (W : Matrix b b ℝ) (H : Matrix a b ℝ)
    (Q : Matrix a b ℝ) : dot W (Hᵀ * Q) = dot (Q * Wᵀ) H := by
  rw [dot_eq_trace, dot_eq_trace, transpose_mul, transpose_transpose, ← trace_transpose]
  simp only [transpose_mul, transpose_transpose]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq s] in
lemma integral_dot_tmul {a b : Type} [Fintype a] [Fintype b] (W W' : Matrix b b ℝ)
    (Q Q' : Matrix a b ℝ) :
    ∫ H, dot W (Hᵀ * Q) * dot W' (Hᵀ * Q') ∂(gmat a b) = pairing (Qᵀ * Q') W' W := by
  simp only [dot_tmul]
  rw [integral_dot_mul]
  unfold pairing
  have e : Qᵀ * Q' * (W'ᵀ * W) = Qᵀ * Q' * W'ᵀ * W := (Matrix.mul_assoc _ _ _).symm
  rw [dot_eq_trace, transpose_mul, transpose_transpose, e,
    trace_mul_comm (Qᵀ * Q' * W'ᵀ) W]
  simp only [Matrix.mul_assoc]

lemma integral_sqn_tmul {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (Q : Matrix a b ℝ) :
    Integrable (fun H => sqn (Hᵀ * Q)) (gmat a b) ∧
      ∫ H, sqn (Hᵀ * Q) ∂(gmat a b) = Fintype.card b * sqn Q := by
  set P : b → b → Matrix a b ℝ := fun x y => Matrix.of fun i j => if j = x then Q i y else 0
    with hP
  have entry : ∀ (H : Matrix a b ℝ) x y, (Hᵀ * Q) x y = dot (P x y) H := fun H x y => by
    unfold dot
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hP, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Matrix.transpose_apply]
    ring
  have e : ∀ H : Matrix a b ℝ, sqn (Hᵀ * Q) = ∑ x, ∑ y, dot (P x y) H ^ 2 := fun H =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [entry]
  have i : ∀ x y, Integrable (fun H => dot (P x y) H ^ 2) (gmat a b) := fun x y => by
    simpa only [sq] using integrable_dot_mul (P x y) (P x y)
  have i2 : ∀ x, Integrable (fun H => ∑ y, dot (P x y) H ^ 2) (gmat a b) := fun x =>
    integrable_finsetSum _ fun y _ => i x y
  simp only [e]
  refine ⟨integrable_finsetSum _ fun x _ => i2 x, ?_⟩
  rw [integral_finsetSum _ fun x _ => i2 x]
  have row : ∀ x, ∫ H, ∑ y, dot (P x y) H ^ 2 ∂(gmat a b) = sqn Q := fun x => by
    rw [integral_finsetSum _ fun y _ => i x y]
    simp only [integral_dot_sq]
    have v : ∀ y, sqn (P x y) = ∑ i, Q i y ^ 2 := fun y => by
      unfold sqn
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hP, Matrix.of_apply, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [v]
    unfold sqn
    rw [Finset.sum_comm]
  simp only [row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Four ingredients of the step -/

attribute [local irreducible] energy resid turn best

lemma avg_abs {S : Type} [Fintype S] {p : S → ℝ} (p0 : ∀ σ, 0 ≤ p σ) (p1 : ∑ σ, p σ = 1)
    {f : S → ℝ} {B : ℝ} (hf : ∀ σ, |f σ| ≤ B) : |∑ σ, p σ * f σ| ≤ B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun σ => p σ * B) fun σ _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, p1, one_mul])
  rw [abs_mul, abs_of_nonneg (p0 σ)]
  exact mul_le_mul_of_nonneg_left (hf σ) (p0 σ)

lemma sqn_of_gram {a b : Type} [Fintype a] [Fintype b] {Q : Matrix a b ℝ} {K : Matrix b b ℝ}
    (h : Qᵀ * Q = K) : sqn Q = trace K := by
  have : sqn Q = dot Q Q := by
    unfold sqn dot
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  rw [this, dot_eq_trace, h]

lemma mom6 (a b : Type) [Fintype a] [Fintype b] :
    Integrable (fun Z : Matrix a b ℝ => (1 + size Z) ^ 6) (gmat a b) := by
  have h : MemLp (fun Z : Matrix a b ℝ => 1 + size Z) 6 (gmat a b) := by
    have := memLp_size (m := a) (t := b) 6
    rw [ENNReal.coe_ofNat] at this
    exact (memLp_const (1 : ℝ)).add this
  have := h.integrable_norm_pow (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun Z => ?_)
  simp only [Real.norm_of_nonneg (by linarith [size_nonneg Z] : (0 : ℝ) ≤ 1 + size Z)]

lemma size6 (a b : Type) [Fintype a] [Fintype b] :
    Integrable (fun Z : Matrix a b ℝ => size Z ^ 6) (gmat a b) := by
  have := memLp_size (m := a) (t := b) 6
  rw [ENNReal.coe_ofNat] at this
  refine (this.integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun Z => ?_)
  simp only [Real.norm_of_nonneg (size_nonneg Z)]

/-- Trading a little data, to second order. -/
lemma trade {β η u h : ℝ} (β0 : 0 ≤ β) (η0 : 0 ≤ η) (η1 : η ≤ 1) (u1 : 1 ≤ u) (hu : h ≤ u)
    (a M : S → Matrix m s ℝ) (D : S → Matrix s s ℝ) (T : S → ℝ)
    (ah : ∀ σ, size (a σ) ≤ h) (hM : ∀ σ, size (M σ) ≤ η * u) :
    (∀ σ, |-β * (energy (a σ + M σ) (D σ) - energy (a σ) (D σ))| ≤ 2 * β * η * u ^ 2) ∧
    |lz β T (fun σ => a σ + M σ) D - lz β T a D -
        (-β * (∑ σ, gib β T a D σ * (energy (a σ + M σ) (D σ) - energy (a σ) (D σ))) +
          β ^ 2 / 2 * (∑ σ, gib β T a D σ * dot (resid (a σ) (D σ)) (M σ) ^ 2 -
            (∑ σ, gib β T a D σ * dot (resid (a σ) (D σ)) (M σ)) ^ 2))| ≤
      (320 * β ^ 3 + 3 / 2 * β ^ 2) * η ^ 3 * u ^ 6 := by
  have u0 : 0 ≤ u := by linarith
  obtain ⟨p, hp⟩ : ∃ p : S → ℝ, p = gib β T a D := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : S → ℝ, l = fun σ => dot (resid (a σ) (D σ)) (M σ) := ⟨_, rfl⟩
  have le : ∀ σ, dot (resid (a σ) (D σ)) (M σ) = l σ := fun σ => by rw [hl]
  simp only [le, ← hp]
  have w : ∀ σ : S, (0 : ℝ) < (fun _ => 1) σ := fun _ => one_pos
  have p0 : ∀ σ, 0 ≤ p σ := by
    rw [hp]
    exact pr_nonneg _ w
  have p1 : ∑ σ, p σ = 1 := by
    rw [hp]
    exact pr_sum _ w
  have Msq : ∀ σ, √(sqn (M σ)) ≤ η * u := fun σ => (sqrt_sqn_le_size _).trans (hM σ)
  have lb : ∀ σ, |l σ| ≤ η * u ^ 2 := fun σ => by
    rw [← le]
    have Vh : √(sqn (resid (a σ) (D σ))) ≤ u :=
      (((sqrt_le_sqrt (sqn_resid_le _ _)).trans (sqrt_sqn_le_size _)).trans (ah σ)).trans hu
    refine (abs_dot_le _ _).trans ?_
    refine (mul_le_mul Vh (Msq σ) (sqrt_nonneg _) u0).trans_eq ?_
    ring
  obtain ⟨r, hr⟩ : ∃ r : S → ℝ,
      r = fun σ => energy (a σ + M σ) (D σ) - energy (a σ) (D σ) - l σ := ⟨_, rfl⟩
  have diff : ∀ σ, energy (a σ + M σ) (D σ) - energy (a σ) (D σ) = l σ + r σ := fun σ => by
    simp only [hr]
    ring
  have r0 : ∀ σ, 0 ≤ r σ := fun σ => by
    have h1 := energy_lower (a σ) (M σ) (D σ)
    rw [le] at h1
    have h2 := diff σ
    linarith
  have rb : ∀ σ, r σ ≤ η ^ 2 * u ^ 2 / 2 := fun σ => by
    have h1 := energy_upper (a σ) (M σ) (D σ)
    rw [le] at h1
    have h2 : sqn (M σ) ≤ (η * u) ^ 2 :=
      (sqn_le_size _).trans (pow_le_pow_left₀ (size_nonneg _) (hM σ) 2)
    have h3 := diff σ
    have e : (η * u) ^ 2 = η ^ 2 * u ^ 2 := by ring
    linarith
  have η2 : η ^ 2 ≤ η := by nlinarith
  have xb : ∀ σ, |-β * (energy (a σ + M σ) (D σ) - energy (a σ) (D σ))| ≤
      2 * β * η * u ^ 2 := fun σ => by
    rw [diff, abs_mul, abs_neg, abs_of_nonneg β0]
    have h1 : |l σ + r σ| ≤ 2 * η * u ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (r0 σ)]
      have := mul_le_mul_of_nonneg_right η2 (sq_nonneg u)
      have := mul_nonneg η0 (sq_nonneg u)
      linarith [lb σ, rb σ]
    exact (mul_le_mul_of_nonneg_left h1 β0).trans_eq (by ring)
  refine ⟨xb, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : S → ℝ, x = fun σ => -β * (l σ + r σ) := ⟨_, rfl⟩
  have xv : ∀ σ, x σ = -β * (l σ + r σ) := fun σ => by rw [hx]
  have xb' : ∀ σ, |x σ| ≤ 2 * β * η * u ^ 2 := fun σ => by
    rw [xv, ← diff]
    exact xb σ
  have e : lz β T (fun σ => a σ + M σ) D - lz β T a D =
      Real.log (∑ σ, p σ * rexp (x σ)) := by
    have : height β T (fun σ => a σ + M σ) D = fun σ => height β T a D σ + x σ := by
      funext σ
      have h1 := diff σ
      simp only [height, xv]
      linear_combination (-β) * h1
    unfold lz
    rw [this, hp]
    exact log_total_add _ _
  have t := log_taylor p x p0 p1 xb'
  have mean : ∑ σ, p σ * x σ =
      -β * ∑ σ, p σ * (energy (a σ + M σ) (D σ) - energy (a σ) (D σ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [diff, xv]
      ring
  obtain ⟨L1, hL1⟩ : ∃ z, z = ∑ σ, p σ * l σ := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ z, z = ∑ σ, p σ * r σ := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ z, z = ∑ σ, p σ * l σ ^ 2 := ⟨_, rfl⟩
  obtain ⟨LR, hLR⟩ : ∃ z, z = ∑ σ, p σ * (l σ * r σ) := ⟨_, rfl⟩
  obtain ⟨RR, hRR⟩ : ∃ z, z = ∑ σ, p σ * r σ ^ 2 := ⟨_, rfl⟩
  rw [← hL1, ← hLL]
  have var : ∑ σ, p σ * x σ ^ 2 - (∑ σ, p σ * x σ) ^ 2 =
      β ^ 2 * ((LL - L1 ^ 2) + 2 * (LR - L1 * R1) + (RR - R1 ^ 2)) := by
    have e1 : ∑ σ, p σ * x σ = -β * (L1 + R1) := by
      rw [hL1, hR1, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [xv]
        ring
    have e2 : ∑ σ, p σ * x σ ^ 2 = β ^ 2 * (LL + 2 * LR + RR) := by
      rw [hLL, hLR, hRR, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [xv]
        ring
    rw [e1, e2]
    ring
  have rbs : ∀ σ, |r σ| ≤ η ^ 2 * u ^ 2 / 2 := fun σ => by
    rw [abs_of_nonneg (r0 σ)]
    exact rb σ
  have bL : |L1| ≤ η * u ^ 2 := hL1 ▸ avg_abs p0 p1 lb
  have bR : |R1| ≤ η ^ 2 * u ^ 2 / 2 := hR1 ▸ avg_abs p0 p1 rbs
  have bLR : |LR| ≤ η * u ^ 2 * (η ^ 2 * u ^ 2 / 2) := hLR ▸ avg_abs p0 p1
    (f := fun σ => l σ * r σ) fun σ => by
      rw [abs_mul]
      exact mul_le_mul (lb σ) (rbs σ) (abs_nonneg _) (mul_nonneg η0 (sq_nonneg _))
  have bRR : |RR| ≤ (η ^ 2 * u ^ 2 / 2) ^ 2 := hRR ▸ avg_abs p0 p1
    (f := fun σ => r σ ^ 2) fun σ => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (rbs σ) 2
  have RR0 : 0 ≤ RR := hRR ▸ Finset.sum_nonneg fun σ _ => mul_nonneg (p0 σ) (sq_nonneg _)
  have corr : |2 * (LR - L1 * R1) + (RR - R1 ^ 2)| ≤ 3 * η ^ 3 * u ^ 4 := by
    have cov : |LR - L1 * R1| ≤ η ^ 3 * u ^ 4 := by
      refine (abs_sub _ _).trans ?_
      have h1 := mul_le_mul bL bR (abs_nonneg _) (mul_nonneg η0 (sq_nonneg u))
      rw [← abs_mul] at h1
      have e : η * u ^ 2 * (η ^ 2 * u ^ 2 / 2) = η ^ 3 * u ^ 4 / 2 := by ring
      rw [e] at h1 bLR
      linarith
    have vr : |RR - R1 ^ 2| ≤ η ^ 3 * u ^ 4 := by
      have s1 : R1 ^ 2 ≤ (η ^ 2 * u ^ 2 / 2) ^ 2 := by
        rw [← sq_abs R1]
        exact pow_le_pow_left₀ (abs_nonneg _) bR 2
      have s3 := (le_abs_self _).trans bRR
      have s4 : (η ^ 2 * u ^ 2 / 2) ^ 2 ≤ η ^ 3 * u ^ 4 := by
        have e : (η ^ 2 * u ^ 2 / 2) ^ 2 = η ^ 4 * u ^ 4 / 4 := by ring
        have f : η ^ 4 ≤ η ^ 3 := pow_le_pow_of_le_one η0 η1 (by norm_num)
        have g := mul_le_mul_of_nonneg_right f (pow_nonneg u0 4)
        have k : 0 ≤ η ^ 3 * u ^ 4 := mul_nonneg (pow_nonneg η0 3) (pow_nonneg u0 4)
        rw [e]
        linarith
      exact abs_le.2 ⟨by linarith [sq_nonneg R1], by linarith [sq_nonneg R1]⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  rw [← e, var, mean] at t
  have u46 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ u1 (by norm_num)
  obtain ⟨F, hF⟩ : ∃ z, z = lz β T (fun σ => a σ + M σ) D - lz β T a D := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ z, z = ∑ σ, p σ * (energy (a σ + M σ) (D σ) - energy (a σ) (D σ)) :=
    ⟨_, rfl⟩
  rw [← hF, ← hG] at t ⊢
  have split : F - (-β * G + β ^ 2 / 2 * (LL - L1 ^ 2)) =
      (F - -β * G - β ^ 2 * ((LL - L1 ^ 2) + 2 * (LR - L1 * R1) + (RR - R1 ^ 2)) / 2) +
        β ^ 2 / 2 * (2 * (LR - L1 * R1) + (RR - R1 ^ 2)) := by ring
  have key : |F - (-β * G + β ^ 2 / 2 * (LL - L1 ^ 2))| ≤
      40 * (2 * β * η * u ^ 2) ^ 3 + β ^ 2 / 2 * (3 * η ^ 3 * u ^ 4) := by
    rw [split]
    refine (abs_add_le _ _).trans (add_le_add t ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left corr (by positivity)
  refine key.trans ?_
  have e1 : 40 * (2 * β * η * u ^ 2) ^ 3 = 320 * β ^ 3 * (η ^ 3 * u ^ 6) := by ring
  have f := mul_le_mul_of_nonneg_left u46 (show 0 ≤ β ^ 2 / 2 * 3 * η ^ 3 by positivity)
  rw [e1]
  linarith

omit [Fintype S] [Nonempty S] [Fintype d] [DecidableEq s] in
/-- The variance of the reading of a Gaussian block by the fitted directions. -/
lemma variance_block [Fintype S] {b : Type} [Fintype b] (p : S → ℝ) (V : S → Matrix m s ℝ)
    (M : S → Matrix b s ℝ) (η : ℝ) :
    Integrable (fun Z => ∑ σ, p σ * dot (V σ) (η • (Z * M σ)) ^ 2 -
        (∑ σ, p σ * dot (V σ) (η • (Z * M σ))) ^ 2) (gmat m b) ∧
      ∫ Z, (∑ σ, p σ * dot (V σ) (η • (Z * M σ)) ^ 2 -
        (∑ σ, p σ * dot (V σ) (η • (Z * M σ))) ^ 2) ∂(gmat m b) =
        η ^ 2 * (∑ σ, p σ * pairing ((M σ)ᵀ * M σ) (V σ) (V σ) -
          ∑ σ, ∑ τ, p σ * p τ * pairing ((M τ)ᵀ * M σ) (V σ) (V τ)) := by
  have prod : ∀ σ τ, Integrable (fun Z : Matrix m b ℝ =>
      dot (V σ) (Z * M σ) * dot (V τ) (Z * M τ)) (gmat m b) := fun σ τ => by
    simp only [dot_rmul]
    exact integrable_dot_mul _ _
  have e : ∀ Z : Matrix m b ℝ, ∑ σ, p σ * dot (V σ) (η • (Z * M σ)) ^ 2 -
      (∑ σ, p σ * dot (V σ) (η • (Z * M σ))) ^ 2 =
      η ^ 2 * (∑ σ, p σ * (dot (V σ) (Z * M σ) * dot (V σ) (Z * M σ)) -
        ∑ σ, ∑ τ, p σ * p τ * (dot (V σ) (Z * M σ) * dot (V τ) (Z * M τ))) := fun Z => by
    simp only [dot_smul_right]
    rw [mul_sub, sq (∑ σ, p σ * (η * dot (V σ) (Z * M σ))), Finset.sum_mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun σ _ => by ring
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
  have i1 : Integrable (fun Z => ∑ σ, p σ *
      (dot (V σ) (Z * M σ) * dot (V σ) (Z * M σ))) (gmat m b) :=
    integrable_finsetSum _ fun σ _ => (prod σ σ).const_mul _
  have i2 : ∀ σ, Integrable (fun Z => ∑ τ, p σ * p τ *
      (dot (V σ) (Z * M σ) * dot (V τ) (Z * M τ))) (gmat m b) := fun σ =>
    integrable_finsetSum _ fun τ _ => (prod σ τ).const_mul _
  have i3 : Integrable (fun Z => ∑ σ, ∑ τ, p σ * p τ *
      (dot (V σ) (Z * M σ) * dot (V τ) (Z * M τ))) (gmat m b) :=
    integrable_finsetSum _ fun σ _ => i2 σ
  have i4 : Integrable (fun Z => ∑ σ, p σ * (dot (V σ) (Z * M σ) * dot (V σ) (Z * M σ)) -
      ∑ σ, ∑ τ, p σ * p τ * (dot (V σ) (Z * M σ) * dot (V τ) (Z * M τ))) (gmat m b) :=
    i1.sub i3
  refine ⟨(i4.const_mul (η ^ 2)).congr (Filter.Eventually.of_forall fun Z => (e Z).symm), ?_⟩
  simp only [e]
  rw [integral_const_mul, integral_sub i1 i3,
    integral_finsetSum _ fun σ _ => (prod σ σ).const_mul _, integral_finsetSum _ fun σ _ => i2 σ]
  congr 2
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_dot_rmul]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ fun τ _ => (prod σ τ).const_mul _]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, integral_dot_rmul]

omit [Fintype d] [DecidableEq s] in
/-- **The second order terms have a sign.** -/
lemma second_order [Fintype d] {β γ η u t : ℝ} (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (η0 : 0 ≤ η)
    (u1 : 1 ≤ u) (K : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (hQ : ∀ σ, (Q σ)ᵀ * Q σ = K)
    (far : S → S → Prop) [DecidableRel far]
    (near : ∀ σ τ, ¬far σ τ → ∃ B : Matrix s s ℝ, B.PosSemidef ∧ (K - B).PosSemidef ∧
      sqn ((Q σ)ᵀ * Q τ - B) ≤ γ ^ 2)
    (p q : S → ℝ) (p0 : ∀ σ, 0 ≤ p σ) (p1 : ∑ σ, p σ = 1) (q0 : ∀ σ, 0 ≤ q σ)
    (q1 : ∑ σ, q σ = 1) (pq : ∑ σ, |q σ - p σ| ≤ 8 * β * η * u ^ 2)
    (V V1 : S → Matrix m s ℝ) (W : S → Matrix s s ℝ)
    (gW : ∀ σ, (W σ)ᵀ * W σ = (V1 σ)ᵀ * V1 σ) (Wb : ∀ σ, sqn (W σ) ≤ sqn (V1 σ))
    (Vb : ∀ σ, √(sqn (V σ)) ≤ u) (V1b : ∀ σ, √(sqn (V1 σ)) ≤ 2 * u)
    (dV : ∀ σ, √(sqn (V1 σ - V σ)) ≤ η * u) (t0 : 0 ≤ t) (V1t : ∀ σ, sqn (V1 σ) ≤ t) :
    (∑ σ, ∑ τ, p σ * p τ * pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V τ)) -
        (93 * trace K + 84 * β * trace K) * η * u ^ 4 -
        t * (2 * γ + 3 * trace K * apart q far) ≤
      (∑ σ, q σ * pairing K (W σ) (W σ)) -
        ∑ σ, ∑ τ, q σ * q τ * pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ) := by
  set σ₀ : S := Classical.arbitrary S
  have u0 : 0 ≤ u := by linarith
  obtain ⟨τK, hτ⟩ : ∃ z, z = trace K := ⟨_, rfl⟩
  rw [← hτ]
  have sqnQ : ∀ σ, sqn (Q σ) = τK := fun σ => by rw [hτ, sqn_of_gram (hQ σ)]
  have τ0 : 0 ≤ τK := (sqnQ σ₀) ▸ sqn_nonneg _
  have gramB : ∀ (σ τ : S), √(sqn ((Q σ)ᵀ * Q τ)) ≤ τK := fun σ τ => by
    refine (sqrt_le_sqrt (sqn_mul_le_sqn _ _)).trans_eq ?_
    rw [sqn_transpose, sqnQ, sqnQ, sqrt_mul_self τ0]
  have normKB : ∀ σ τ, √(sqn (K - (Q τ)ᵀ * Q σ)) ≤ 2 * τK := fun σ τ => by
    have tri : ∀ A B : Matrix s s ℝ, √(sqn (A - B)) ≤ √(sqn A) + √(sqn B) := fun A B => by
      rw [sqrt_le_left (by positivity), sqn_sub, add_sq, sq_sqrt (sqn_nonneg _),
        sq_sqrt (sqn_nonneg _)]
      have h1 := (neg_le_abs _).trans (abs_dot_le A B)
      linarith
    refine (tri _ _).trans ?_
    have h1 : √(sqn K) ≤ τK := by
      have h2 := gramB σ₀ σ₀
      rwa [hQ] at h2
    linarith [gramB τ σ]
  have p0b : ∀ σ τ, |pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V τ)| ≤ 2 * τK * u ^ 2 := fun σ τ => by
    refine (abs_pairing_le _ _ _).trans ?_
    refine (mul_le_mul (mul_le_mul (normKB σ τ) (Vb σ) (sqrt_nonneg _) (by positivity))
      (Vb τ) (sqrt_nonneg _) (mul_nonneg (by positivity) u0)).trans_eq ?_
    ring
  have p10 : ∀ σ τ, |pairing (K - (Q τ)ᵀ * Q σ) (V1 σ) (V1 τ) -
      pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V τ)| ≤ 6 * τK * η * u ^ 2 := fun σ τ => by
    rw [pairing_split]
    refine (abs_add_le _ _).trans ?_
    have e1 : |pairing (K - (Q τ)ᵀ * Q σ) (V1 σ - V σ) (V1 τ)| ≤
        2 * τK * (η * u) * (2 * u) := by
      refine (abs_pairing_le _ _ _).trans ?_
      exact mul_le_mul (mul_le_mul (normKB σ τ) (dV σ) (sqrt_nonneg _) (by positivity))
        (V1b τ) (sqrt_nonneg _) (mul_nonneg (by positivity) (mul_nonneg η0 u0))
    have e2 : |pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V1 τ - V τ)| ≤
        2 * τK * u * (η * u) := by
      refine (abs_pairing_le _ _ _).trans ?_
      exact mul_le_mul (mul_le_mul (normKB σ τ) (Vb σ) (sqrt_nonneg _) (by positivity))
        (dV τ) (sqrt_nonneg _) (mul_nonneg (by positivity) u0)
    refine (add_le_add e1 e2).trans_eq ?_
    ring
  obtain ⟨f, hf⟩ : ∃ f : S → S → ℝ,
      f = fun σ τ => pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V τ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : S → S → ℝ,
      g = fun σ τ => pairing (K - (Q τ)ᵀ * Q σ) (V1 σ) (V1 τ) := ⟨_, rfl⟩
  have fv : ∀ σ τ, pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V τ) = f σ τ := fun σ τ => by rw [hf]
  have gv' : ∀ σ τ, pairing (K - (Q τ)ᵀ * Q σ) (V1 σ) (V1 τ) = g σ τ := fun σ τ => by rw [hg]
  simp only [fv, gv'] at p0b p10
  simp only [fv]
  have move : ∑ σ, ∑ τ, p σ * p τ * f σ τ ≤ (∑ σ, ∑ τ, q σ * q τ * g σ τ) +
      (2 * τK * u ^ 2 * (2 * (8 * β * η * u ^ 2)) + 6 * τK * η * u ^ 2) := by
    have split : ∀ σ τ, p σ * p τ * f σ τ - q σ * q τ * g σ τ ≤
        (|q σ - p σ| * q τ + p σ * |q τ - p τ|) * (2 * τK * u ^ 2) +
          q σ * q τ * (6 * τK * η * u ^ 2) := by
      intro σ τ
      have e : p σ * p τ * f σ τ - q σ * q τ * g σ τ =
          ((p σ - q σ) * q τ + p σ * (p τ - q τ)) * f σ τ + q σ * q τ * (f σ τ - g σ τ) := by
        ring
      rw [e]
      refine add_le_add ?_ ?_
      · refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (p0b σ τ) (abs_nonneg _) ?_
        · refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (q0 τ), abs_of_nonneg (p0 σ),
            abs_sub_comm (p σ), abs_sub_comm (p τ)]
        · exact add_nonneg (mul_nonneg (abs_nonneg _) (q0 τ)) (mul_nonneg (p0 σ) (abs_nonneg _))
      · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (q0 σ) (q0 τ))
        refine (le_abs_self _).trans ?_
        rw [abs_sub_comm]
        exact p10 σ τ
    have total := Finset.sum_le_sum (s := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
      Finset.sum_le_sum (s := Finset.univ) fun τ (_ : τ ∈ Finset.univ) => split σ τ
    have lhs : ∑ σ, ∑ τ, (p σ * p τ * f σ τ - q σ * q τ * g σ τ) =
        (∑ σ, ∑ τ, p σ * p τ * f σ τ) - ∑ σ, ∑ τ, q σ * q τ * g σ τ := by
      simp only [Finset.sum_sub_distrib]
    have rhs : ∑ σ, ∑ τ, ((|q σ - p σ| * q τ + p σ * |q τ - p τ|) * (2 * τK * u ^ 2) +
          q σ * q τ * (6 * τK * η * u ^ 2)) =
        2 * (∑ σ, |q σ - p σ|) * (2 * τK * u ^ 2) + 6 * τK * η * u ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, q1, p1,
        mul_one, one_mul]
      ring
    rw [lhs, rhs] at total
    have h1 := mul_le_mul_of_nonneg_right
      (show 2 * (∑ σ, |q σ - p σ|) ≤ 2 * (8 * β * η * u ^ 2) by linarith)
      (show 0 ≤ 2 * τK * u ^ 2 by positivity)
    linarith
  have W1b : ∀ σ, √(sqn (W σ)) ≤ √(sqn (V1 σ)) := fun σ => sqrt_le_sqrt (Wb σ)
  have KPSD : K.PosSemidef := by
    rw [← hQ σ₀]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (Q σ₀)
  have sign_pt : ∀ σ τ,
      -(t * (2 * γ + 3 * τK * if far σ τ then 1 else 0)) ≤
        (pairing K (W σ) (W σ) + pairing K (W τ) (W τ)) / 2 - g σ τ -
          pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ) := by
    intro σ τ
    have VT : √(sqn (V1 σ)) * √(sqn (V1 τ)) ≤ t := by
      have e : ∀ σ, √(sqn (V1 σ)) ≤ √t := fun σ => sqrt_le_sqrt (V1t σ)
      exact (mul_le_mul (e σ) (e τ) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt t0)
    have pb : ∀ (P A B : Matrix s s ℝ) (k z : ℝ), √(sqn P) ≤ k →
        √(sqn A) * √(sqn B) ≤ z → 0 ≤ k → |pairing P A B| ≤ k * z := by
      intro P A B k z hk hz k0
      refine (abs_pairing_le _ _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul hk hz (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) k0
    have pbV : ∀ (P : Matrix s s ℝ) (k : ℝ), √(sqn P) ≤ k → 0 ≤ k →
        |pairing P (V1 σ) (V1 τ)| ≤ k * t := fun P k hk k0 => by
      refine (abs_pairing_le _ _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul hk VT (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) k0
    have WT : √(sqn (W τ)) * √(sqn (W σ)) ≤ t := by
      refine (mul_le_mul (W1b τ) (W1b σ) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
      rw [mul_comm]
      exact VT
    by_cases hfar : far σ τ
    · rw [if_pos hfar, mul_one]
      have KWW : ∀ σ, 0 ≤ pairing K (W σ) (W σ) := fun σ => Access.Rotation.nonnegative KPSD _
      have a1 := (le_abs_self _).trans (pbV (K - (Q τ)ᵀ * Q σ) (2 * τK) (normKB σ τ)
        (by positivity))
      rw [gv'] at a1
      have a2 := (le_abs_self _).trans (pb ((Q σ)ᵀ * Q τ) (W τ) (W σ) τK t (gramB σ τ) WT τ0)
      have h1 := KWW σ
      have h2 := KWW τ
      have h3 := mul_nonneg γ0 t0
      have e : t * (2 * γ + 3 * τK) = 2 * (γ * t) + 3 * (τK * t) := by ring
      have e1 : 2 * τK * t = 2 * (τK * t) := by ring
      linarith
    · rw [if_neg hfar, mul_zero, add_zero]
      obtain ⟨B, hB, hKB, close⟩ := near σ τ hfar
      have Bsymm : Bᵀ = B := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
      have sg := Access.Rotation.sign (K := K) (B := B) hB hKB
        (V₁ := V1 τ) (V₂ := V1 σ) (W₁ := W τ) (W₂ := W σ) (gW τ) (gW σ)
      rw [Access.Rotation.cross hKB (V1 τ) (V1 σ)] at sg
      have d1 : √(sqn ((Q σ)ᵀ * Q τ - B)) ≤ γ := by
        rw [sqrt_le_left γ0]
        exact close
      have d2 : √(sqn ((Q τ)ᵀ * Q σ - B)) ≤ γ := by
        have e : (Q τ)ᵀ * Q σ - B = ((Q σ)ᵀ * Q τ - B)ᵀ := by
          rw [transpose_sub, transpose_mul, transpose_transpose, Bsymm]
        rw [e, sqn_transpose]
        exact d1
      have d3 : √(sqn (B - (Q σ)ᵀ * Q τ)) ≤ γ := by
        rw [← neg_sub, sqn_neg]
        exact d1
      have a1 := (abs_le.1 (pbV ((Q τ)ᵀ * Q σ - B) γ d2 γ0)).1
      have a2 := (abs_le.1 (pb (B - (Q σ)ᵀ * Q τ) (W τ) (W σ) γ t d3 WT γ0)).1
      have e1 : pairing ((Q τ)ᵀ * Q σ - B) (V1 σ) (V1 τ) =
          pairing (K - B) (V1 σ) (V1 τ) - g σ τ := by
        rw [← gv']
        simp only [pairing_sub_left]
        ring
      have e2 : pairing (B - (Q σ)ᵀ * Q τ) (W τ) (W σ) =
          pairing B (W τ) (W σ) - pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ) :=
        pairing_sub_left _ _ _ _
      have e3 : t * (2 * γ) = γ * t + γ * t := by ring
      linarith
  have summed := Finset.sum_le_sum (s := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun τ (_ : τ ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (sign_pt σ τ) (mul_nonneg (q0 σ) (q0 τ))
  have left : ∑ σ, ∑ τ, q σ * q τ * -(t * (2 * γ + 3 * τK * if far σ τ then 1 else 0)) =
      -(t * (2 * γ + 3 * τK * apart q far)) := by
    have e : ∀ σ τ, q σ * q τ * -(t * (2 * γ + 3 * τK * if far σ τ then 1 else 0)) =
        -(t * (2 * γ)) * (q σ * q τ) +
          -(t * (3 * τK)) * (q σ * q τ * if far σ τ then 1 else 0) := fun σ τ => by ring
    have all : ∑ σ, ∑ τ, q σ * q τ = 1 := by
      rw [← Finset.sum_mul_sum, q1, one_mul]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := -(t * (2 * γ))),
      ← Finset.mul_sum (s := Finset.univ) (a := -(t * (3 * τK)))]
    rw [all]
    unfold apart
    ring
  have right : ∑ σ, ∑ τ, q σ * q τ *
      ((pairing K (W σ) (W σ) + pairing K (W τ) (W τ)) / 2 - g σ τ -
        pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ)) =
      ((∑ σ, q σ * pairing K (W σ) (W σ)) -
        ∑ σ, ∑ τ, q σ * q τ * pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ)) -
        ∑ σ, ∑ τ, q σ * q τ * g σ τ := by
    have e : ∀ σ τ, q σ * q τ *
        ((pairing K (W σ) (W σ) + pairing K (W τ) (W τ)) / 2 - g σ τ -
          pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ)) =
        (q σ * pairing K (W σ) (W σ) * q τ / 2 +
          q σ * (q τ * pairing K (W τ) (W τ)) / 2) - q σ * q τ * g σ τ -
          q σ * q τ * pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ) := fun σ τ => by ring
    have s1 : ∑ σ, ∑ τ, q σ * pairing K (W σ) (W σ) * q τ / 2 =
        (∑ σ, q σ * pairing K (W σ) (W σ)) / 2 := by
      simp only [← Finset.sum_div]
      rw [← Finset.sum_mul_sum, q1, mul_one]
    have s2 : ∑ σ, ∑ τ, q σ * (q τ * pairing K (W τ) (W τ)) / 2 =
        (∑ σ, q σ * pairing K (W σ) (W σ)) / 2 := by
      simp only [← Finset.sum_div]
      rw [← Finset.sum_mul_sum, q1, one_mul]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, s1, s2]
    ring
  rw [left, right] at summed
  have u24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ u1 (by norm_num)
  have err : 2 * τK * u ^ 2 * (2 * (8 * β * η * u ^ 2)) + 6 * τK * η * u ^ 2 ≤
      (93 * τK + 84 * β * τK) * η * u ^ 4 := by
    have e1 : 2 * τK * u ^ 2 * (2 * (8 * β * η * u ^ 2)) = 32 * τK * β * η * u ^ 4 := by ring
    have e2 := mul_le_mul_of_nonneg_left u24 (show 0 ≤ 6 * τK * η by positivity)
    have e3 : 0 ≤ τK * β * η * u ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg τ0 β0) η0) (pow_nonneg u0 4)
    have e4 : 0 ≤ τK * η * u ^ 4 := mul_nonneg (mul_nonneg τ0 η0) (pow_nonneg u0 4)
    rw [e1]
    linarith
  linarith

lemma measurable_lz {a b : Type} [Fintype a] [Fintype b] (β : ℝ) (T : S → ℝ)
    (A : Matrix a b ℝ → S → Matrix m s ℝ) (D : Matrix a b ℝ → S → Matrix s s ℝ)
    (hA : ∀ σ, Continuous fun Z => A Z σ) (hD : ∀ σ, Continuous fun Z => D Z σ) :
    Measurable fun Z => lz β T (A Z) (D Z) :=
  measurable_of_continuous_matrix (continuous_lz β T hA hD)

/-- **The block added on the fitted side**, for one value of the data. -/
lemma added_block {β η v w : ℝ} (β0 : 0 ≤ β) (η0 : 0 ≤ η) (η1 : η ≤ 1) (w1 : 1 ≤ w)
    (wv : w ≤ v) (K : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (hQ : ∀ σ, (Q σ)ᵀ * Q σ = K)
    (a : S → Matrix m s ℝ) (D : S → Matrix s s ℝ) (T : S → ℝ)
    (ha : ∀ σ, size (a σ) ≤ 2 * v) (hQs : ∀ σ, size (Q σ) ≤ w) :
    lz β T a D - η ^ 2 * β * Fintype.card s * trace K / 2 +
        β ^ 2 * η ^ 2 / 2 *
          ((∑ σ, gib β T a D σ * pairing K (turn (a σ) (D σ)) (turn (a σ) (D σ))) -
            ∑ σ, ∑ τ, gib β T a D σ * gib β T a D τ *
              pairing ((Q σ)ᵀ * Q τ) (turn (a τ) (D τ)) (turn (a σ) (D σ))) -
        (2 * β ^ 2 + 1080 * β ^ 3) * η ^ 3 *
          (32 * (v ^ 6 + w ^ 6 * ∫ H, size H ^ 6 ∂(gmat d s))) ≤
      ∫ H, lz β T a (fun σ => D σ + η • (Hᵀ * Q σ)) ∂(gmat d s) := by
  obtain ⟨q, hq⟩ : ∃ q : S → ℝ, q = gib β T a D := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : S → Matrix s s ℝ, W = fun σ => turn (a σ) (D σ) := ⟨_, rfl⟩
  have We : ∀ σ, turn (a σ) (D σ) = W σ := fun σ => by rw [hW]
  simp only [We, ← hq]
  have wpos : ∀ σ : S, (0 : ℝ) < (fun _ => 1) σ := fun _ => one_pos
  have q0 : ∀ σ, 0 ≤ q σ := by
    rw [hq]
    exact pr_nonneg _ wpos
  have q1 : ∑ σ, q σ = 1 := by
    rw [hq]
    exact pr_sum _ wpos
  have v1 : 1 ≤ v := w1.trans wv
  have v0 : 0 ≤ v := by linarith
  have w0 : 0 ≤ w := by linarith
  have Wb : ∀ σ, √(sqn (W σ)) ≤ 2 * v := fun σ => by
    rw [← We]
    exact ((sqrt_le_sqrt ((sqn_turn_le _ _).trans (sqn_resid_le _ _))).trans
      (sqrt_sqn_le_size _)).trans (ha σ)
  obtain ⟨z, hz⟩ : ∃ z : Matrix d s ℝ → ℝ, z = fun H => v + w * size H := ⟨_, rfl⟩
  have zv : ∀ H, z H = v + w * size H := fun H => by rw [hz]
  have vz : ∀ H, v ≤ z H := fun H => by
    rw [zv]
    have := mul_nonneg w0 (size_nonneg H)
    linarith
  have z1 : ∀ H, 1 ≤ z H := fun H => v1.trans (vz H)
  obtain ⟨l, hl⟩ : ∃ l : Matrix d s ℝ → S → ℝ,
      l = fun H σ => dot (W σ) (η • (Hᵀ * Q σ)) := ⟨_, rfl⟩
  have lv : ∀ H σ, l H σ = dot (W σ) (η • (Hᵀ * Q σ)) := fun H σ => by rw [hl]
  obtain ⟨r, hr⟩ : ∃ r : Matrix d s ℝ → S → ℝ,
      r = fun H σ => sqn (η • (Hᵀ * Q σ)) / 2 := ⟨_, rfl⟩
  have rv : ∀ H σ, r H σ = sqn (η • (Hᵀ * Q σ)) / 2 := fun H σ => by rw [hr]
  obtain ⟨vH, hvH⟩ : ∃ vH : Matrix d s ℝ → ℝ,
      vH = fun H => ∑ σ, q σ * l H σ ^ 2 - (∑ σ, q σ * l H σ) ^ 2 := ⟨_, rfl⟩
  have vv : ∀ H, vH H = ∑ σ, q σ * l H σ ^ 2 - (∑ σ, q σ * l H σ) ^ 2 := fun H => by rw [hvH]
  obtain ⟨A2, hA2⟩ : ∃ z, z = 2 * β ^ 2 + 1080 * β ^ 3 := ⟨_, rfl⟩
  rw [← hA2]
  have A20 : 0 ≤ A2 := by
    rw [hA2]
    positivity
  have point : ∀ H, lz β T a D - β * (∑ σ, q σ * l H σ) - β * (∑ σ, q σ * r H σ) +
      β ^ 2 / 2 * vH H - A2 * η ^ 3 * z H ^ 6 ≤
        lz β T a (fun σ => D σ + η • (Hᵀ * Q σ)) := by
    intro H
    have u1 := z1 H
    have u0 : 0 ≤ z H := by linarith
    have Esize : ∀ σ, size (η • (Hᵀ * Q σ)) ≤ η * z H := fun σ => by
      rw [size_smul, abs_of_nonneg η0]
      refine mul_le_mul_of_nonneg_left ?_ η0
      refine (size_mul_le _ _).trans ?_
      rw [size_transpose]
      refine (mul_le_mul_of_nonneg_left (hQs σ) (size_nonneg H)).trans ?_
      rw [zv, mul_comm]
      linarith
    have Esq : ∀ σ, √(sqn (η • (Hᵀ * Q σ))) ≤ η * z H := fun σ =>
      (sqrt_sqn_le_size _).trans (Esize σ)
    have lb : ∀ σ, |l H σ| ≤ 2 * η * z H ^ 2 := fun σ => by
      rw [lv]
      refine (abs_dot_le _ _).trans ?_
      have e1 : √(sqn (W σ)) ≤ 2 * z H := (Wb σ).trans (by linarith [vz H])
      refine (mul_le_mul e1 (Esq σ) (sqrt_nonneg _) (by linarith)).trans_eq ?_
      ring
    have r0 : ∀ σ, 0 ≤ r H σ := fun σ => by
      rw [rv]
      exact div_nonneg (sqn_nonneg _) zero_le_two
    have rb : ∀ σ, r H σ ≤ η ^ 2 * z H ^ 2 / 2 := fun σ => by
      have h2 : sqn (η • (Hᵀ * Q σ)) ≤ (η * z H) ^ 2 :=
        (sqn_le_size _).trans (pow_le_pow_left₀ (size_nonneg _) (Esize σ) 2)
      have e : (η * z H) ^ 2 = η ^ 2 * z H ^ 2 := by ring
      rw [rv]
      linarith
    obtain ⟨y, hy⟩ : ∃ y : S → ℝ, y = fun σ => -β * (l H σ + r H σ) := ⟨_, rfl⟩
    have yv : ∀ σ, y σ = -β * (l H σ + r H σ) := fun σ => by rw [hy]
    have η2 : η ^ 2 ≤ η := by nlinarith
    have yb : ∀ σ, |y σ| ≤ 3 * β * η * z H ^ 2 := fun σ => by
      rw [yv, abs_mul, abs_neg, abs_of_nonneg β0]
      have h1 : |l H σ + r H σ| ≤ 3 * η * z H ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (r0 σ)]
        have := mul_le_mul_of_nonneg_right η2 (sq_nonneg (z H))
        have := mul_nonneg η0 (sq_nonneg (z H))
        linarith [lb σ, rb σ]
      exact (mul_le_mul_of_nonneg_left h1 β0).trans_eq (by ring)
    have mono : lz β T a D + Real.log (∑ σ, q σ * rexp (y σ)) ≤
        lz β T a (fun σ => D σ + η • (Hᵀ * Q σ)) := by
      have e := log_total_add (height β T a D) y
      have mon : total (fun _ => 1) (fun σ => height β T a D σ + y σ) ≤
          total (fun _ => 1) (height β T a fun σ => D σ + η • (Hᵀ * Q σ)) := by
        unfold total
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) zero_le_one
        have s1 := energy_semi (a σ) (D σ) (η • (Hᵀ * Q σ))
        rw [We] at s1
        have s2 := mul_le_mul_of_nonneg_left s1 β0
        simp only [height, yv, lv, rv]
        linarith
      have l2 := Real.log_le_log (total_pos (w := fun _ => (1 : ℝ)) _ wpos) mon
      have e' : Real.log (∑ σ, q σ * rexp (y σ)) =
          Real.log (total (fun _ => 1) fun σ => height β T a D σ + y σ) - lz β T a D := by
        rw [hq]
        exact e.symm
      unfold lz at e' ⊢
      linarith
    have t := (abs_le.1 (log_taylor q y q0 q1 yb)).1
    obtain ⟨L1, hL1⟩ : ∃ z, z = ∑ σ, q σ * l H σ := ⟨_, rfl⟩
    obtain ⟨R1, hR1⟩ : ∃ z, z = ∑ σ, q σ * r H σ := ⟨_, rfl⟩
    obtain ⟨LL, hLL⟩ : ∃ z, z = ∑ σ, q σ * l H σ ^ 2 := ⟨_, rfl⟩
    obtain ⟨LR, hLR⟩ : ∃ z, z = ∑ σ, q σ * (l H σ * r H σ) := ⟨_, rfl⟩
    obtain ⟨RR, hRR⟩ : ∃ z, z = ∑ σ, q σ * r H σ ^ 2 := ⟨_, rfl⟩
    have e1 : ∑ σ, q σ * y σ = -β * (L1 + R1) := by
      rw [hL1, hR1, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [yv]
        ring
    have e2 : ∑ σ, q σ * y σ ^ 2 = β ^ 2 * (LL + 2 * LR + RR) := by
      rw [hLL, hLR, hRR, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [yv]
        ring
    have rbs : ∀ σ, |r H σ| ≤ η ^ 2 * z H ^ 2 / 2 := fun σ => by
      rw [abs_of_nonneg (r0 σ)]
      exact rb σ
    have bL : |L1| ≤ 2 * η * z H ^ 2 := hL1 ▸ avg_abs q0 q1 lb
    have bR : |R1| ≤ η ^ 2 * z H ^ 2 / 2 := hR1 ▸ avg_abs q0 q1 rbs
    have bLR : |LR| ≤ 2 * η * z H ^ 2 * (η ^ 2 * z H ^ 2 / 2) := hLR ▸ avg_abs q0 q1
      (f := fun σ => l H σ * r H σ) fun σ => by
        rw [abs_mul]
        exact mul_le_mul (lb σ) (rbs σ) (abs_nonneg _)
          (mul_nonneg (by linarith) (sq_nonneg _))
    have cov : -(2 * η ^ 3 * z H ^ 4) ≤ LR - L1 * R1 := by
      have m1 := mul_le_mul bL bR (abs_nonneg _)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * η) (sq_nonneg (z H)))
      rw [← abs_mul] at m1
      have e : 2 * η * z H ^ 2 * (η ^ 2 * z H ^ 2 / 2) = η ^ 3 * z H ^ 4 := by ring
      rw [e] at m1 bLR
      linarith [(abs_le.1 m1).2, (abs_le.1 bLR).1]
    have vr : 0 ≤ RR - R1 ^ 2 := by
      have e : ∑ σ, q σ * (r H σ - R1) ^ 2 = RR - R1 ^ 2 := by
        have e1 : ∀ σ, q σ * (r H σ - R1) ^ 2 =
            q σ * r H σ ^ 2 - 2 * R1 * (q σ * r H σ) + R1 ^ 2 * q σ := fun σ => by ring
        simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, q1,
          ← hR1, ← hRR]
        ring
      rw [← e]
      exact Finset.sum_nonneg fun σ _ => mul_nonneg (q0 σ) (sq_nonneg _)
    have var : β ^ 2 * (LL - L1 ^ 2) - β ^ 2 * (4 * η ^ 3 * z H ^ 4) ≤
        (∑ σ, q σ * y σ ^ 2) - (∑ σ, q σ * y σ) ^ 2 := by
      have e : (∑ σ, q σ * y σ ^ 2) - (∑ σ, q σ * y σ) ^ 2 =
          β ^ 2 * ((LL - L1 ^ 2) + 2 * (LR - L1 * R1) + (RR - R1 ^ 2)) := by
        rw [e1, e2]
        ring
      rw [e, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
    have u46 : z H ^ 4 ≤ z H ^ 6 := pow_le_pow_right₀ u1 (by norm_num)
    have err : β ^ 2 / 2 * (4 * η ^ 3 * z H ^ 4) + 40 * (3 * β * η * z H ^ 2) ^ 3 ≤
        A2 * η ^ 3 * z H ^ 6 := by
      have e : 40 * (3 * β * η * z H ^ 2) ^ 3 = 1080 * β ^ 3 * (η ^ 3 * z H ^ 6) := by ring
      have f := mul_le_mul_of_nonneg_left u46 (show 0 ≤ β ^ 2 / 2 * 4 * η ^ 3 by positivity)
      rw [e, hA2]
      linarith
    rw [vv, ← hL1, ← hR1, ← hLL]
    rw [e1] at t var
    linarith
  -- integrate over the added block
  have lterm : ∀ σ (H : Matrix d s ℝ), l H σ = η * dot (Q σ * (W σ)ᵀ) H := fun σ H => by
    rw [lv, dot_smul_right, dot_tmul]
  have il : ∀ σ, Integrable (fun H => l H σ) (gmat d s) := fun σ => by
    simp only [lterm]
    exact (integrable_dot _).const_mul _
  have il0 : ∀ σ, ∫ H, l H σ ∂(gmat d s) = 0 := fun σ => by
    simp only [lterm]
    rw [integral_const_mul, integral_dot, mul_zero]
  have rterm : ∀ σ (H : Matrix d s ℝ), r H σ = η ^ 2 / 2 * sqn (Hᵀ * Q σ) := fun σ H => by
    rw [rv, sqn_smul]
    ring
  have ir : ∀ σ, Integrable (fun H => r H σ) (gmat d s) := fun σ => by
    simp only [rterm]
    exact (integral_sqn_tmul (Q σ)).1.const_mul _
  have ir0 : ∀ σ, ∫ H, r H σ ∂(gmat d s) = η ^ 2 / 2 * (Fintype.card s * trace K) := fun σ => by
    simp only [rterm]
    rw [integral_const_mul, (integral_sqn_tmul (Q σ)).2, sqn_of_gram (hQ σ)]
  have prodl : ∀ σ τ, Integrable (fun H => l H σ * l H τ) (gmat d s) := fun σ τ => by
    have h1 := (integrable_dot_mul (Q σ * (W σ)ᵀ) (Q τ * (W τ)ᵀ)).const_mul (η ^ 2)
    refine h1.congr (Filter.Eventually.of_forall fun H => ?_)
    simp only [lterm]
    ring
  have prodl0 : ∀ σ τ, ∫ H, l H σ * l H τ ∂(gmat d s) =
      η ^ 2 * pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ) := fun σ τ => by
    have e : ∀ H : Matrix d s ℝ, l H σ * l H τ =
        η ^ 2 * (dot (W σ) (Hᵀ * Q σ) * dot (W τ) (Hᵀ * Q τ)) := fun H => by
      rw [lv, lv, dot_smul_right, dot_smul_right]
      ring
    simp only [e]
    rw [integral_const_mul, integral_dot_tmul]
  have vHe : ∀ H, vH H = (∑ σ, q σ * (l H σ * l H σ)) -
      ∑ σ, ∑ τ, q σ * q τ * (l H σ * l H τ) := fun H => by
    rw [vv, sq (∑ σ, q σ * l H σ), Finset.sum_mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun σ _ => by ring
    · exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  have j1 : Integrable (fun H => ∑ σ, q σ * (l H σ * l H σ)) (gmat d s) :=
    integrable_finsetSum _ fun σ _ => (prodl σ σ).const_mul _
  have j2 : ∀ σ, Integrable (fun H => ∑ τ, q σ * q τ * (l H σ * l H τ)) (gmat d s) :=
    fun σ => integrable_finsetSum _ fun τ _ => (prodl σ τ).const_mul _
  have j3 : Integrable (fun H => ∑ σ, ∑ τ, q σ * q τ * (l H σ * l H τ)) (gmat d s) :=
    integrable_finsetSum _ fun σ _ => j2 σ
  have j4 : Integrable (fun H => (∑ σ, q σ * (l H σ * l H σ)) -
      ∑ σ, ∑ τ, q σ * q τ * (l H σ * l H τ)) (gmat d s) := j1.sub j3
  have ivH : Integrable vH (gmat d s) :=
    j4.congr (Filter.Eventually.of_forall fun H => (vHe H).symm)
  have ivH0 : ∫ H, vH H ∂(gmat d s) = η ^ 2 * ((∑ σ, q σ * pairing K (W σ) (W σ)) -
      ∑ σ, ∑ τ, q σ * q τ * pairing ((Q σ)ᵀ * Q τ) (W τ) (W σ)) := by
    simp only [vHe]
    rw [integral_sub j1 j3, integral_finsetSum _ fun σ _ => (prodl σ σ).const_mul _,
      integral_finsetSum _ fun σ _ => j2 σ, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_const_mul, prodl0, hQ]
      ring
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_finsetSum _ fun τ _ => (prodl σ τ).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul, prodl0]
      ring
  have iz : Integrable (fun H : Matrix d s ℝ => z H ^ 6) (gmat d s) := by
    have h6 := memLp_size (m := d) (t := s) 6
    rw [ENNReal.coe_ofNat] at h6
    have h7 : MemLp z 6 (gmat d s) := by
      rw [hz]
      exact (memLp_const v).add (h6.const_mul w)
    refine (h7.integrable_norm_pow (by norm_num)).congr
      (Filter.Eventually.of_forall fun H => ?_)
    simp only [Real.norm_of_nonneg (le_trans zero_le_one (z1 H))]
  have zint : ∫ H, z H ^ 6 ∂(gmat d s) ≤
      32 * (v ^ 6 + w ^ 6 * ∫ H, size H ^ 6 ∂(gmat d s)) := by
    have pt : ∀ H : Matrix d s ℝ, z H ^ 6 ≤ 32 * (v ^ 6 + w ^ 6 * size H ^ 6) := fun H => by
      have h1 := add_pow_le v0 (mul_nonneg w0 (size_nonneg H)) 6
      have e : (2 : ℝ) ^ (6 - 1) = 32 := by norm_num
      rw [e, mul_pow] at h1
      rw [zv]
      exact h1
    have i6 := (size6 d s).const_mul (w ^ 6)
    have ig : Integrable (fun H : Matrix d s ℝ => 32 * (v ^ 6 + w ^ 6 * size H ^ 6))
        (gmat d s) := ((integrable_const _).add i6).const_mul _
    refine (integral_mono iz ig pt).trans_eq ?_
    rw [integral_const_mul, integral_add (integrable_const _) i6, integral_const, probReal_univ,
      one_smul, integral_const_mul]
  have iL : Integrable (fun H => ∑ σ, q σ * l H σ) (gmat d s) :=
    integrable_finsetSum _ fun σ _ => (il σ).const_mul _
  have iR : Integrable (fun H => ∑ σ, q σ * r H σ) (gmat d s) :=
    integrable_finsetSum _ fun σ _ => (ir σ).const_mul _
  have iL0 : ∫ H, ∑ σ, q σ * l H σ ∂(gmat d s) = 0 := by
    rw [integral_finsetSum _ fun σ _ => (il σ).const_mul _]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [integral_const_mul, il0, mul_zero]
  have iR0 : ∫ H, ∑ σ, q σ * r H σ ∂(gmat d s) =
      η ^ 2 / 2 * (Fintype.card s * trace K) := by
    rw [integral_finsetSum _ fun σ _ => (ir σ).const_mul _]
    simp only [integral_const_mul, ir0]
    rw [← Finset.sum_mul, q1, one_mul]
  have ilz : Integrable (fun H => lz β T a (fun σ => D σ + η • (Hᵀ * Q σ))) (gmat d s) := by
    refine Integrable.mono' (g := fun _ => Real.log (Fintype.card S) +
      β / 2 * (∑ σ, sqn (a σ)) + ∑ σ, |T σ|) (integrable_const _)
      (measurable_lz β T (fun _ => a) (fun H σ => D σ + η • (Hᵀ * Q σ))
        (fun _ => continuous_const) fun σ => continuous_const.add
          ((continuous_id.matrix_transpose.matrix_mul continuous_const).const_smul η)
        ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun H => ?_)
    rw [Real.norm_eq_abs]
    exact abs_lz_le β0 _ _ _
  have k1 : Integrable (fun H => lz β T a D - β * (∑ σ, q σ * l H σ)) (gmat d s) :=
    (integrable_const _).sub (iL.const_mul _)
  have k2 : Integrable (fun H => lz β T a D - β * (∑ σ, q σ * l H σ) -
      β * (∑ σ, q σ * r H σ)) (gmat d s) := k1.sub (iR.const_mul _)
  have k3 : Integrable (fun H => lz β T a D - β * (∑ σ, q σ * l H σ) -
      β * (∑ σ, q σ * r H σ) + β ^ 2 / 2 * vH H) (gmat d s) := k2.add (ivH.const_mul _)
  have k4 : Integrable (fun H => lz β T a D - β * (∑ σ, q σ * l H σ) -
      β * (∑ σ, q σ * r H σ) + β ^ 2 / 2 * vH H - A2 * η ^ 3 * z H ^ 6) (gmat d s) :=
    k3.sub (iz.const_mul _)
  have main := integral_mono k4 ilz point
  rw [integral_sub k3 (iz.const_mul _), integral_add k2 (ivH.const_mul _),
    integral_sub k1 (iR.const_mul _), integral_sub (integrable_const _) (iL.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, iL0, iR0, ivH0] at main
  have h1 := mul_le_mul_of_nonneg_left zint (mul_nonneg A20 (pow_nonneg η0 3))
  linarith

/-! ### The step -/

set_option maxHeartbeats 800000 in
-- the step combines the four ingredients and many integrals
/-- **One step of the interpolation.** -/
theorem stride {β γ : ℝ} (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (K R : Matrix s s ℝ)
    (Q : S → Matrix d s ℝ) (hQ : ∀ σ, (Q σ)ᵀ * Q σ = K) (hR : Rᵀ * R = K)
    (far : S → S → Prop) [DecidableRel far]
    (near : ∀ σ τ, ¬far σ τ → ∃ B : Matrix s s ℝ, B.PosSemidef ∧ (K - B).PosSemidef ∧
      sqn ((Q σ)ᵀ * Q τ - B) ≤ γ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ), 0 ≤ η → η ≤ 1 → ∀ (a : S → Matrix m s ℝ)
      (D : S → Matrix s s ℝ) (T : S → ℝ), (∀ σ, IsUnit (D σ).det) →
      -(η ^ 2 * β * Fintype.card s * trace K / 2) -
          β ^ 2 * η ^ 2 / 2 * (∫ G, top (fun σ => a σ + η • (G * R)) *
            (2 * γ + 3 * trace K * apart (gib β T (fun σ => a σ + η • (G * R)) D) far)
              ∂(gmat m s)) -
          C * η ^ 3 * (1 + ∑ σ, size (a σ)) ^ 6 ≤
        (∫ G, ∫ H, lz β T (fun σ => a σ + η • (G * R)) (fun σ => D σ + η • (Hᵀ * Q σ))
            ∂(gmat d s) ∂(gmat m s)) -
          ∫ X, lz β T (fun σ => a σ + η • (X * Q σ)) D ∂(gmat m d) := by
  obtain ⟨c, hc⟩ : ∃ z, z = 1 + size R + ∑ σ, size (Q σ) := ⟨_, rfl⟩
  have sQ0 : 0 ≤ ∑ σ, size (Q σ) := Finset.sum_nonneg fun _ _ => size_nonneg _
  have c1 : 1 ≤ c := by linarith [size_nonneg R]
  have c0 : 0 ≤ c := by linarith
  have Qc : ∀ σ, size (Q σ) ≤ c := fun σ => by
    have := size_nonneg R
    have := Finset.single_le_sum (f := fun σ => size (Q σ)) (fun _ _ => size_nonneg _)
      (Finset.mem_univ σ)
    linarith
  have Rc : size R ≤ c := by linarith
  obtain ⟨MG, hMG⟩ : ∃ z, z = ∫ Z, (1 + size Z) ^ 6 ∂(gmat m s) := ⟨_, rfl⟩
  obtain ⟨MX, hMX⟩ : ∃ z, z = ∫ Z, (1 + size Z) ^ 6 ∂(gmat m d) := ⟨_, rfl⟩
  obtain ⟨MH, hMH⟩ : ∃ z, z = ∫ Z, size Z ^ 6 ∂(gmat d s) := ⟨_, rfl⟩
  have MG0 : 0 ≤ MG := hMG ▸ integral_nonneg fun Z =>
    pow_nonneg (by linarith [size_nonneg Z]) _
  have MX0 : 0 ≤ MX := hMX ▸ integral_nonneg fun Z =>
    pow_nonneg (by linarith [size_nonneg Z]) _
  have MH0 : 0 ≤ MH := hMH ▸ integral_nonneg fun Z => pow_nonneg (size_nonneg Z) _
  have τ0 : 0 ≤ trace K := by
    rw [← sqn_of_gram (hQ (Classical.arbitrary S))]
    exact sqn_nonneg _
  obtain ⟨A1, hA1⟩ : ∃ z, z = 320 * β ^ 3 + 3 / 2 * β ^ 2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ z, z = 2 * β ^ 2 + 1080 * β ^ 3 := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ z, z = β ^ 2 / 2 * (93 * trace K + 84 * β * trace K) := ⟨_, rfl⟩
  have A10 : 0 ≤ A1 := by
    rw [hA1]
    positivity
  have A20 : 0 ≤ A2 := by
    rw [hA2]
    positivity
  have A30 : 0 ≤ A3 := by
    rw [hA3]
    positivity
  obtain ⟨C, hC⟩ : ∃ z, z = c ^ 6 * ((A1 + A3 + 32 * A2) * MG + 32 * A2 * MH + A1 * MX) :=
    ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    rw [hC]
    positivity
  refine ⟨C, C0, fun η η0 η1 a D T hD => ?_⟩
  obtain ⟨h, hh⟩ : ∃ z, z = 1 + ∑ σ, size (a σ) := ⟨_, rfl⟩
  rw [← hh]
  have h1 : 1 ≤ h := by
    have : 0 ≤ ∑ σ, size (a σ) := Finset.sum_nonneg fun _ _ => size_nonneg _
    linarith
  have ah : ∀ σ, size (a σ) ≤ h := fun σ => by
    have := Finset.single_le_sum (f := fun σ => size (a σ)) (fun _ _ => size_nonneg _)
      (Finset.mem_univ σ)
    linarith
  obtain ⟨w, hw⟩ : ∃ z, z = h * c := ⟨_, rfl⟩
  have w1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le h1 c1
  have w0 : 0 ≤ w := by linarith
  have hw' : h ≤ w := hw ▸ le_mul_of_one_le_right (by linarith) c1
  have cw : c ≤ w := hw ▸ le_mul_of_one_le_left c0 h1
  have base : ∀ z : ℝ, 0 ≤ z → w ≤ w * (1 + z) ∧ c * z ≤ w * (1 + z) := by
    intro z z0
    exact ⟨le_mul_of_one_le_right w0 (by linarith),
      mul_le_mul cw (by linarith) z0 w0⟩
  obtain ⟨uX, huX⟩ : ∃ f : Matrix m d ℝ → ℝ, f = fun X => w * (1 + size X) := ⟨_, rfl⟩
  obtain ⟨uG, huG⟩ : ∃ f : Matrix m s ℝ → ℝ, f = fun G => w * (1 + size G) := ⟨_, rfl⟩
  have Xv : ∀ X, uX X = w * (1 + size X) := fun X => by rw [huX]
  have Gv : ∀ G, uG G = w * (1 + size G) := fun G => by rw [huG]
  have wX : ∀ X, w ≤ uX X := fun X => (Xv X).symm ▸ (base _ (size_nonneg X)).1
  have wG : ∀ G, w ≤ uG G := fun G => (Gv G).symm ▸ (base _ (size_nonneg G)).1
  have X1 : ∀ X, 1 ≤ uX X := fun X => w1.trans (wX X)
  have G1 : ∀ G, 1 ≤ uG G := fun G => w1.trans (wG G)
  have sizeX : ∀ X σ, size (η • (X * Q σ)) ≤ η * uX X := fun X σ => by
    rw [size_smul, abs_of_nonneg η0]
    refine mul_le_mul_of_nonneg_left ?_ η0
    refine (size_mul_le _ _).trans (le_trans ?_ ((Xv X).symm ▸ (base _ (size_nonneg X)).2))
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (Qc σ) (size_nonneg X)
  have sizeG : ∀ G : Matrix m s ℝ, size (η • (G * R)) ≤ η * uG G := fun G => by
    rw [size_smul, abs_of_nonneg η0]
    refine mul_le_mul_of_nonneg_left ?_ η0
    refine (size_mul_le _ _).trans (le_trans ?_ ((Gv G).symm ▸ (base _ (size_nonneg G)).2))
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left Rc (size_nonneg G)
  -- the data blocks
  obtain ⟨MXf, hMXf⟩ : ∃ f : Matrix m d ℝ → S → Matrix m s ℝ,
      f = fun X σ => a σ + η • (X * Q σ) := ⟨_, rfl⟩
  obtain ⟨AG, hAG⟩ : ∃ f : Matrix m s ℝ → S → Matrix m s ℝ,
      f = fun G σ => a σ + η • (G * R) := ⟨_, rfl⟩
  have Xe : ∀ X, (fun σ => a σ + η • (X * Q σ)) = MXf X := fun X => by rw [hMXf]
  have Ge : ∀ G : Matrix m s ℝ, (fun σ => a σ + η • (G * R)) = AG G := fun G => by rw [hAG]
  simp only [Xe, Ge]
  have cX : ∀ σ, Continuous fun X => MXf X σ := fun σ => by
    rw [hMXf]
    exact continuous_const.add ((continuous_id.matrix_mul continuous_const).const_smul η)
  have cG : ∀ σ, Continuous fun G => AG G σ := fun σ => by
    rw [hAG]
    exact continuous_const.add ((continuous_id.matrix_mul continuous_const).const_smul η)
  have sX : ∀ X σ, size (MXf X σ) ≤ 2 * uX X := fun X σ => by
    have e : MXf X σ = a σ + η • (X * Q σ) := by rw [hMXf]
    rw [e]
    refine (size_add _ _).trans ?_
    have e1 := ((ah σ).trans hw').trans (wX X)
    have e2 : size (η • (X * Q σ)) ≤ uX X :=
      (sizeX X σ).trans (mul_le_of_le_one_left (le_trans zero_le_one (X1 X)) η1)
    linarith
  have sG : ∀ G σ, size (AG G σ) ≤ 2 * uG G := fun G σ => by
    have e : AG G σ = a σ + η • (G * R) := by rw [hAG]
    rw [e]
    refine (size_add _ _).trans ?_
    have e1 := ((ah σ).trans hw').trans (wG G)
    have e2 : size (η • (G * R)) ≤ uG G :=
      (sizeG G).trans (mul_le_of_le_one_left (le_trans zero_le_one (G1 G)) η1)
    linarith
  have sq6 : ∀ {n : Type} [Fintype n] (A : Matrix n s ℝ) (u : ℝ), 1 ≤ u → size A ≤ 2 * u →
      sqn A ≤ 4 * u ^ 6 := by
    intro n _ A u u1 hA
    have h2 := (sqn_le_size _).trans (pow_le_pow_left₀ (size_nonneg A) hA 2)
    have h3 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ u1 (by norm_num)
    have e : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    linarith
  have X6 : ∀ X, uX X ^ 6 = w ^ 6 * (1 + size X) ^ 6 := fun X => by rw [Xv, mul_pow]
  have G6 : ∀ G, uG G ^ 6 = w ^ 6 * (1 + size G) ^ 6 := fun G => by rw [Gv, mul_pow]
  have iX6 : Integrable (fun X => uX X ^ 6) (gmat m d) := by
    simp only [X6]
    exact (mom6 m d).const_mul _
  have iG6 : Integrable (fun G => uG G ^ 6) (gmat m s) := by
    simp only [G6]
    exact (mom6 m s).const_mul _
  have eX6 : ∫ X, uX X ^ 6 ∂(gmat m d) = w ^ 6 * MX := by
    simp only [X6]
    rw [integral_const_mul, hMX]
  have eG6 : ∫ G, uG G ^ 6 ∂(gmat m s) = w ^ 6 * MG := by
    simp only [G6]
    rw [integral_const_mul, hMG]
  -- the base point
  obtain ⟨p, hp⟩ : ∃ p : S → ℝ, p = gib β T a D := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : S → Matrix m s ℝ, V = fun σ => resid (a σ) (D σ) := ⟨_, rfl⟩
  have Ve : ∀ σ, resid (a σ) (D σ) = V σ := fun σ => by rw [hV]
  have wpos : ∀ σ : S, (0 : ℝ) < (fun _ => 1) σ := fun _ => one_pos
  have p0 : ∀ σ, 0 ≤ p σ := by
    rw [hp]
    exact pr_nonneg _ wpos
  have p1 : ∑ σ, p σ = 1 := by
    rw [hp]
    exact pr_sum _ wpos
  have trX := fun X => trade (u := uX X) (h := h) β0 η0 η1 (X1 X) (hw'.trans (wX X)) a
    (fun σ => η • (X * Q σ)) D T ah (sizeX X)
  have trG := fun G => trade (u := uG G) (h := h) β0 η0 η1 (G1 G) (hw'.trans (wG G)) a
    (fun _ => η • (G * R)) D T ah (fun _ => sizeG G)
  -- equal laws cancel the first order
  obtain ⟨δ, hδ⟩ : ∃ δ : S → Matrix m s ℝ → ℝ,
      δ = fun σ M => energy (a σ + η • M) (D σ) - energy (a σ) (D σ) := ⟨_, rfl⟩
  have δv : ∀ σ M, δ σ M = energy (a σ + η • M) (D σ) - energy (a σ) (D σ) := fun σ M => by
    rw [hδ]
  have cδ : ∀ σ, Continuous (δ σ) := fun σ => by
    rw [hδ]
    exact (continuous_energy.comp ((continuous_const.add (continuous_id.const_smul η)).prodMk
      continuous_const)).sub continuous_const
  have law : ∀ σ, (∫ X, δ σ (X * Q σ) ∂(gmat m d)) = ∫ G, δ σ (G * R) ∂(gmat m s) := by
    intro σ
    have m' := measurable_of_continuous_matrix (cδ σ)
    have eq := map_rmul (m := m) (Q σ) R ((hQ σ).trans hR.symm)
    rw [← integral_map (measurable_rmul (Q σ)).aemeasurable m'.aestronglyMeasurable, eq,
      integral_map (measurable_rmul R).aemeasurable m'.aestronglyMeasurable]
  have δb : ∀ (σ : S) (M : Matrix m s ℝ) (u : ℝ), 1 ≤ u → size (a σ) ≤ u →
      size (η • M) ≤ u → |δ σ M| ≤ 3 * u ^ 6 := by
    intro σ M u u1 ha hM
    have u0 : 0 ≤ u := by linarith
    have s1 : sqn (a σ) ≤ u ^ 2 :=
      (sqn_le_size _).trans (pow_le_pow_left₀ (size_nonneg _) ha 2)
    have s2 : sqn (a σ + η • M) ≤ (2 * u) ^ 2 :=
      (sqn_le_size _).trans (pow_le_pow_left₀ (size_nonneg _)
        ((size_add _ _).trans (by linarith)) 2)
    have h3 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ u1 (by norm_num)
    have e : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    have a1 := energy_nonneg (a σ) (D σ)
    have a2 := energy_nonneg (a σ + η • M) (D σ)
    have a3 := energy_le_self (a σ) (D σ)
    have a4 := energy_le_self (a σ + η • M) (D σ)
    have u20 := sq_nonneg u
    rw [δv]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have δX : ∀ σ, Integrable (fun X => δ σ (X * Q σ)) (gmat m d) := fun σ => by
    refine (iX6.const_mul 3).mono' (measurable_of_continuous_matrix ((cδ σ).comp
      (continuous_id.matrix_mul continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs]
    exact δb σ _ _ (X1 X) (((ah σ).trans hw').trans (wX X))
      ((sizeX X σ).trans (mul_le_of_le_one_left (le_trans zero_le_one (X1 X)) η1))
  have δG : ∀ σ, Integrable (fun G => δ σ (G * R)) (gmat m s) := fun σ => by
    refine (iG6.const_mul 3).mono' (measurable_of_continuous_matrix ((cδ σ).comp
      (continuous_id.matrix_mul continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => ?_)
    rw [Real.norm_eq_abs]
    exact δb σ _ _ (G1 G) (((ah σ).trans hw').trans (wG G))
      ((sizeG G).trans (mul_le_of_le_one_left (le_trans zero_le_one (G1 G)) η1))
  have iEX : Integrable (fun X => ∑ σ, p σ * δ σ (X * Q σ)) (gmat m d) :=
    integrable_finsetSum _ fun σ _ => (δX σ).const_mul _
  have iEG : Integrable (fun G => ∑ σ, p σ * δ σ (G * R)) (gmat m s) :=
    integrable_finsetSum _ fun σ _ => (δG σ).const_mul _
  have E1 : ∫ X, ∑ σ, p σ * δ σ (X * Q σ) ∂(gmat m d) =
      ∫ G, ∑ σ, p σ * δ σ (G * R) ∂(gmat m s) := by
    rw [integral_finsetSum _ fun σ _ => (δX σ).const_mul _,
      integral_finsetSum _ fun σ _ => (δG σ).const_mul _]
    exact Finset.sum_congr rfl fun σ _ => by rw [integral_const_mul, integral_const_mul, law]
  -- the variances
  obtain ⟨S0, hS0⟩ : ∃ z,
      z = ∑ σ, ∑ τ, p σ * p τ * pairing (K - (Q τ)ᵀ * Q σ) (V σ) (V τ) := ⟨_, rfl⟩
  obtain ⟨vX, hvX⟩ : ∃ f : Matrix m d ℝ → ℝ,
      f = fun X => ∑ σ, p σ * dot (V σ) (η • (X * Q σ)) ^ 2 -
        (∑ σ, p σ * dot (V σ) (η • (X * Q σ))) ^ 2 := ⟨_, rfl⟩
  obtain ⟨vG, hvG⟩ : ∃ f : Matrix m s ℝ → ℝ,
      f = fun G => ∑ σ, p σ * dot (V σ) (η • (G * R)) ^ 2 -
        (∑ σ, p σ * dot (V σ) (η • (G * R))) ^ 2 := ⟨_, rfl⟩
  have vXi := variance_block p V Q η
  have vGi := variance_block p V (fun _ => R) η
  have ivX : Integrable vX (gmat m d) := by
    rw [hvX]
    exact vXi.1
  have ivG : Integrable vG (gmat m s) := by
    rw [hvG]
    exact vGi.1
  have vdiff : (∫ G, vG G ∂(gmat m s)) - ∫ X, vX X ∂(gmat m d) = -(η ^ 2 * S0) := by
    have eG : ∫ G, vG G ∂(gmat m s) = η ^ 2 * (∑ σ, p σ * pairing K (V σ) (V σ) -
        ∑ σ, ∑ τ, p σ * p τ * pairing K (V σ) (V τ)) := by
      have h2 := vGi.2
      rw [hvG]
      simpa only [hR] using h2
    have eX : ∫ X, vX X ∂(gmat m d) = η ^ 2 * (∑ σ, p σ * pairing K (V σ) (V σ) -
        ∑ σ, ∑ τ, p σ * p τ * pairing ((Q τ)ᵀ * Q σ) (V σ) (V τ)) := by
      have h2 := vXi.2
      rw [hvX]
      simpa only [hQ] using h2
    have e : S0 = (∑ σ, ∑ τ, p σ * p τ * pairing K (V σ) (V τ)) -
        ∑ σ, ∑ τ, p σ * p τ * pairing ((Q τ)ᵀ * Q σ) (V σ) (V τ) := by
      rw [hS0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ => by
        rw [pairing_sub_left]
        ring
    rw [eG, eX, e]
    ring
  -- the pieces that only see the data block
  obtain ⟨q, hq⟩ : ∃ f : Matrix m s ℝ → S → ℝ, f = fun G => gib β T (AG G) D := ⟨_, rfl⟩
  have qe : ∀ G, gib β T (AG G) D = q G := fun G => by rw [hq]
  simp only [qe]
  have q0 : ∀ G σ, 0 ≤ q G σ := fun G σ => by
    rw [hq]
    exact pr_nonneg _ wpos σ
  have q1 : ∀ G, ∑ σ, q G σ = 1 := fun G => by
    rw [hq]
    exact pr_sum _ wpos
  have cq : ∀ σ, Continuous fun G => q G σ := fun σ => by
    rw [hq]
    exact continuous_gib (A := AG) (D := fun _ => D) β T cG (fun _ => continuous_const) σ
  obtain ⟨W, hW⟩ : ∃ f : Matrix m s ℝ → ℝ,
      f = fun G => top (AG G) * (2 * γ + 3 * trace K * apart (q G) far) := ⟨_, rfl⟩
  have Wv : ∀ G, top (AG G) * (2 * γ + 3 * trace K * apart (q G) far) = W G := fun G => by
    rw [hW]
  simp only [Wv]
  have bad01 : ∀ G, 0 ≤ apart (q G) far ∧ apart (q G) far ≤ 1 := fun G => by
    have pt : ∀ σ τ, 0 ≤ q G σ * q G τ * (if far σ τ then (1 : ℝ) else 0) ∧
        q G σ * q G τ * (if far σ τ then (1 : ℝ) else 0) ≤ q G σ * q G τ := fun σ τ => by
      have := mul_nonneg (q0 G σ) (q0 G τ)
      split_ifs
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    unfold apart
    refine ⟨Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => (pt σ τ).1, ?_⟩
    refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => (pt σ τ).2).trans_eq ?_
    rw [← Finset.sum_mul_sum, q1, mul_one]
  have cTp : Continuous fun G => top (AG G) := by
    refine Continuous.finset_sup'_apply _ fun σ _ => ?_
    unfold sqn
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((cG σ).matrix_elem i j).pow 2
  have cbad : Continuous fun G => apart (q G) far := by
    unfold apart
    exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ =>
      ((cq σ).mul (cq τ)).mul continuous_const
  have Tp_le : ∀ G, top (AG G) ≤ 4 * uG G ^ 6 := fun G =>
    Finset.sup'_le _ _ fun σ _ => sq6 _ _ (G1 G) (sG G σ)
  have iW : Integrable W (gmat m s) := by
    have cW : Continuous W := by
      rw [hW]
      exact cTp.mul (continuous_const.add (continuous_const.mul cbad))
    refine (iG6.const_mul (4 * (2 * γ + 3 * trace K))).mono'
      (measurable_of_continuous_matrix cW).aestronglyMeasurable
      (Filter.Eventually.of_forall fun G => ?_)
    have T0 : 0 ≤ top (AG G) := top_nonneg _
    have k0 : 0 ≤ 3 * trace K := by linarith
    have f0 : 0 ≤ 2 * γ + 3 * trace K * apart (q G) far := by
      have := mul_nonneg k0 (bad01 G).1
      linarith
    have f1 : 2 * γ + 3 * trace K * apart (q G) far ≤ 2 * γ + 3 * trace K := by
      have := mul_le_of_le_one_right k0 (bad01 G).2
      linarith
    rw [← Wv, Real.norm_of_nonneg (mul_nonneg T0 f0)]
    refine (mul_le_mul (Tp_le G) f1 f0 (mul_nonneg (by norm_num)
      (pow_nonneg (le_trans zero_le_one (G1 G)) _))).trans_eq ?_
    ring
  -- the lower bound for one value of the data block
  have low : ∀ G, lz β T a D - β * (∑ σ, p σ * δ σ (G * R)) + β ^ 2 / 2 * vG G -
      η ^ 2 * β * Fintype.card s * trace K / 2 + β ^ 2 * η ^ 2 / 2 * (S0 - W G) -
      η ^ 3 * ((A1 + A3 + 32 * A2) * uG G ^ 6 + 32 * A2 * (w ^ 6 * MH)) ≤
      ∫ H, lz β T (AG G) (fun σ => D σ + η • (Hᵀ * Q σ)) ∂(gmat d s) := fun G => by
    have Qw : ∀ σ, size (Q σ) ≤ w := fun σ => (Qc σ).trans cw
    have added := added_block β0 η0 η1 w1 (wG G) K Q hQ (AG G) D T (sG G) Qw
    rw [qe, ← hA2, ← hMH] at added
    have lo := (abs_le.1 (trG G).2).1
    have Ae : (fun σ => a σ + η • (G * R)) = AG G := Ge G
    rw [Ae, ← hp, ← hA1] at lo
    have d1 : ∑ σ, p σ * (energy (a σ + η • (G * R)) (D σ) - energy (a σ) (D σ)) =
        ∑ σ, p σ * δ σ (G * R) := Finset.sum_congr rfl fun σ _ => by rw [δv]
    have d2 : ∑ σ, p σ * dot (resid (a σ) (D σ)) (η • (G * R)) ^ 2 -
        (∑ σ, p σ * dot (resid (a σ) (D σ)) (η • (G * R))) ^ 2 = vG G := by
      simp only [Ve]
      rw [hvG]
    rw [d1, d2] at lo
    have AGe : ∀ σ, AG G σ = a σ + η • (G * R) := fun σ => by rw [hAG]
    have πd : ∑ σ, |q G σ - p σ| ≤ 8 * β * η * uG G ^ 2 := by
      have x := (trG G).1
      have h2 := pr_dist (height β T a D)
        (fun σ => -β * (energy (a σ + η • (G * R)) (D σ) - energy (a σ) (D σ))) x
      have e : (fun σ => height β T a D σ +
          -β * (energy (a σ + η • (G * R)) (D σ) - energy (a σ) (D σ))) =
          height β T (AG G) D := by
        funext σ
        simp only [height, AGe]
        ring
      rw [e] at h2
      have e2 : ∀ σ, pr (fun _ => 1) (height β T (AG G) D) σ = q G σ := fun σ => by
        rw [← qe]
        rfl
      have e3 : ∀ σ, pr (fun _ => 1) (height β T a D) σ = p σ := fun σ => by
        rw [hp]
        rfl
      simp only [e2, e3] at h2
      linarith
    have dV : ∀ σ, √(sqn (resid (AG G σ) (D σ) - V σ)) ≤ η * uG G := fun σ => by
      have h3 := resid_lip (a σ) (η • (G * R)) (D σ)
      rw [← AGe, Ve] at h3
      exact ((sqrt_le_sqrt h3).trans (sqrt_sqn_le_size _)).trans (sizeG G)
    have Vb : ∀ σ, √(sqn (V σ)) ≤ uG G := fun σ => by
      rw [← Ve]
      exact ((sqrt_le_sqrt (sqn_resid_le _ _)).trans (sqrt_sqn_le_size _)).trans
        (((ah σ).trans hw').trans (wG G))
    have V1b : ∀ σ, √(sqn (resid (AG G σ) (D σ))) ≤ 2 * uG G := fun σ =>
      ((sqrt_le_sqrt (sqn_resid_le _ _)).trans (sqrt_sqn_le_size _)).trans (sG G σ)
    have sgn := second_order (β := β) (γ := γ) (η := η) (u := uG G) (t := top (AG G)) β0 γ0 η0
      (G1 G) K Q hQ far near p (q G) p0 p1 (q0 G) (q1 G) πd V
      (fun σ => resid (AG G σ) (D σ)) (fun σ => turn (AG G σ) (D σ))
      (fun σ => gram _ (hD σ)) (fun σ => sqn_turn_le _ _) Vb V1b dV (top_nonneg _)
      (fun σ => (sqn_resid_le _ _).trans (le_top (AG G) σ))
    rw [← hS0, Wv] at sgn
    have u46 : uG G ^ 4 ≤ uG G ^ 6 := pow_le_pow_right₀ (G1 G) (by norm_num)
    have s1 := mul_le_mul_of_nonneg_left sgn (show 0 ≤ β ^ 2 * η ^ 2 / 2 by positivity)
    have s2 : β ^ 2 * η ^ 2 / 2 * ((93 * trace K + 84 * β * trace K) * η * uG G ^ 4) ≤
        A3 * η ^ 3 * uG G ^ 6 := by
      have e : β ^ 2 * η ^ 2 / 2 * ((93 * trace K + 84 * β * trace K) * η * uG G ^ 4) =
          A3 * η ^ 3 * uG G ^ 4 := by
        rw [hA3]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left u46 (mul_nonneg A30 (pow_nonneg η0 3))
    have e4 : η ^ 3 * ((A1 + A3 + 32 * A2) * uG G ^ 6 + 32 * A2 * (w ^ 6 * MH)) =
        A1 * η ^ 3 * uG G ^ 6 + A3 * η ^ 3 * uG G ^ 6 +
          A2 * η ^ 3 * (32 * (uG G ^ 6 + w ^ 6 * MH)) := by ring
    rw [e4]
    linarith
  -- integrate over the data block
  have iAX : ∀ X, lz β T (MXf X) D ≤ lz β T a D - β * (∑ σ, p σ * δ σ (X * Q σ)) +
      β ^ 2 / 2 * vX X + A1 * η ^ 3 * uX X ^ 6 := fun X => by
    have up := (abs_le.1 (trX X).2).2
    rw [Xe, ← hp, ← hA1] at up
    have d1 : ∑ σ, p σ * (energy (a σ + η • (X * Q σ)) (D σ) - energy (a σ) (D σ)) =
        ∑ σ, p σ * δ σ (X * Q σ) := Finset.sum_congr rfl fun σ _ => by rw [δv]
    have d2 : ∑ σ, p σ * dot (resid (a σ) (D σ)) (η • (X * Q σ)) ^ 2 -
        (∑ σ, p σ * dot (resid (a σ) (D σ)) (η • (X * Q σ))) ^ 2 = vX X := by
      simp only [Ve]
      rw [hvX]
    rw [d1, d2] at up
    linarith
  have dom : ∀ {n : Type} [Fintype n] (A : S → Matrix n s ℝ) (D' : S → Matrix s s ℝ) (u : ℝ),
      1 ≤ u → (∀ σ, size (A σ) ≤ 2 * u) → ‖lz β T A D'‖ ≤
        Real.log (Fintype.card S) + β / 2 * (∑ _σ : S, 4 * u ^ 6) + ∑ σ, |T σ| := by
    intro n _ A D' u u1 hA
    rw [Real.norm_eq_abs]
    refine (abs_lz_le β0 _ _ _).trans ?_
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun σ _ => sq6 _ _ u1 (hA σ)) (by linarith))) le_rfl
  have iX : Integrable (fun X => lz β T (MXf X) D) (gmat m d) := by
    refine Integrable.mono' (g := fun X => Real.log (Fintype.card S) +
      β / 2 * (∑ _σ : S, 4 * uX X ^ 6) + ∑ σ, |T σ|) ?_
      (measurable_lz β T MXf (fun _ => D) cX fun _ => continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => dom _ _ _ (X1 X) (sX X))
    exact ((integrable_const _).add ((integrable_finsetSum _ fun _ _ =>
      iX6.const_mul _).const_mul _)).add (integrable_const _)
  have iG2 : Integrable (fun z : Matrix m s ℝ × Matrix d s ℝ =>
      lz β T (AG z.1) (fun σ => D σ + η • (z.2ᵀ * Q σ))) ((gmat m s).prod (gmat d s)) := by
    have bound : Integrable (fun z : Matrix m s ℝ × Matrix d s ℝ => Real.log (Fintype.card S) +
        β / 2 * (∑ _σ : S, 4 * uG z.1 ^ 6) + ∑ σ, |T σ|) ((gmat m s).prod (gmat d s)) := by
      refine Integrable.comp_fst (f := fun G : Matrix m s ℝ => Real.log (Fintype.card S) +
        β / 2 * (∑ _σ : S, 4 * uG G ^ 6) + ∑ σ, |T σ|) ?_ (gmat d s)
      exact ((integrable_const _).add ((integrable_finsetSum _ fun _ _ =>
        iG6.const_mul _).const_mul _)).add (integrable_const _)
    have meas : Measurable fun z : Matrix m s ℝ × Matrix d s ℝ =>
        lz β T (AG z.1) (fun σ => D σ + η • (z.2ᵀ * Q σ)) := by
      have c2 : Continuous fun z : (m → s → ℝ) × (d → s → ℝ) =>
          lz β T (AG z.1) (fun σ => D σ + η • ((show Matrix d s ℝ from z.2)ᵀ * Q σ)) := by
        refine continuous_lz (A := fun z : (m → s → ℝ) × (d → s → ℝ) => AG z.1)
          (D := fun z σ => D σ + η • ((show Matrix d s ℝ from z.2)ᵀ * Q σ)) β T
          (fun σ => (cG σ).comp continuous_fst) fun σ => ?_
        have c3 : Continuous fun z : (m → s → ℝ) × (d → s → ℝ) =>
            (show Matrix d s ℝ from z.2) := continuous_snd
        exact continuous_const.add ((c3.matrix_transpose.matrix_mul continuous_const).const_smul η)
      exact c2.measurable
    exact bound.mono' meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => dom _ _ _ (G1 z.1) (sG z.1))
  have iI : Integrable (fun G => ∫ H, lz β T (AG G) (fun σ => D σ + η • (Hᵀ * Q σ))
      ∂(gmat d s)) (gmat m s) := iG2.integral_prod_left
  -- the data side
  have x1 : Integrable (fun X => lz β T a D - β * (∑ σ, p σ * δ σ (X * Q σ))) (gmat m d) :=
    (integrable_const _).sub (iEX.const_mul _)
  have x2 : Integrable (fun X => lz β T a D - β * (∑ σ, p σ * δ σ (X * Q σ)) +
      β ^ 2 / 2 * vX X) (gmat m d) := x1.add (ivX.const_mul _)
  have x3 : Integrable (fun X => lz β T a D - β * (∑ σ, p σ * δ σ (X * Q σ)) +
      β ^ 2 / 2 * vX X + A1 * η ^ 3 * uX X ^ 6) (gmat m d) := x2.add (iX6.const_mul _)
  have sideX := integral_mono iX x3 iAX
  rw [integral_add x2 (iX6.const_mul _), integral_add x1 (ivX.const_mul _),
    integral_sub (integrable_const _) (iEX.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, eX6] at sideX
  -- the other side
  have y1 : Integrable (fun G => lz β T a D - β * (∑ σ, p σ * δ σ (G * R))) (gmat m s) :=
    (integrable_const _).sub (iEG.const_mul _)
  have y2 : Integrable (fun G => lz β T a D - β * (∑ σ, p σ * δ σ (G * R)) +
      β ^ 2 / 2 * vG G) (gmat m s) := y1.add (ivG.const_mul _)
  have y3 : Integrable (fun G => lz β T a D - β * (∑ σ, p σ * δ σ (G * R)) +
      β ^ 2 / 2 * vG G - η ^ 2 * β * Fintype.card s * trace K / 2) (gmat m s) :=
    y2.sub (integrable_const _)
  have iSW : Integrable (fun G => S0 - W G) (gmat m s) := (integrable_const _).sub iW
  have y4 : Integrable (fun G => lz β T a D - β * (∑ σ, p σ * δ σ (G * R)) +
      β ^ 2 / 2 * vG G - η ^ 2 * β * Fintype.card s * trace K / 2 +
      β ^ 2 * η ^ 2 / 2 * (S0 - W G)) (gmat m s) := y3.add (iSW.const_mul _)
  have iErr : Integrable (fun G => (A1 + A3 + 32 * A2) * uG G ^ 6 + 32 * A2 * (w ^ 6 * MH))
      (gmat m s) := (iG6.const_mul _).add (integrable_const _)
  have y5 : Integrable (fun G => lz β T a D - β * (∑ σ, p σ * δ σ (G * R)) +
      β ^ 2 / 2 * vG G - η ^ 2 * β * Fintype.card s * trace K / 2 +
      β ^ 2 * η ^ 2 / 2 * (S0 - W G) -
      η ^ 3 * ((A1 + A3 + 32 * A2) * uG G ^ 6 + 32 * A2 * (w ^ 6 * MH))) (gmat m s) :=
    y4.sub (iErr.const_mul _)
  have sideG := integral_mono y5 iI low
  rw [integral_sub y4 (iErr.const_mul _), integral_add y3 (iSW.const_mul _),
    integral_sub y2 (integrable_const _), integral_add y1 (ivG.const_mul _),
    integral_sub (integrable_const _) (iEG.const_mul _), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (integrable_const _) iW, integral_const, probReal_univ,
    one_smul, integral_add (iG6.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, eG6] at sideG
  have tot : C * η ^ 3 * h ^ 6 = A1 * η ^ 3 * (w ^ 6 * MX) +
      η ^ 3 * ((A1 + A3 + 32 * A2) * (w ^ 6 * MG) + 32 * A2 * (w ^ 6 * MH)) := by
    rw [hC, hw]
    ring
  have vd : β ^ 2 / 2 * (∫ G, vG G ∂(gmat m s)) - β ^ 2 / 2 * (∫ X, vX X ∂(gmat m d)) =
      -(β ^ 2 / 2 * (η ^ 2 * S0)) := by rw [← mul_sub, vdiff, mul_neg]
  have E1' : β * (∫ X, ∑ σ, p σ * δ σ (X * Q σ) ∂(gmat m d)) =
      β * ∫ G, ∑ σ, p σ * δ σ (G * R) ∂(gmat m s) := by rw [E1]
  linarith

end Access.Hull

#print axioms Access.Hull.log_taylor
#print axioms Access.Hull.pr_dist
#print axioms Access.Hull.trade
#print axioms Access.Hull.second_order
#print axioms Access.Hull.added_block
#print axioms Access.Hull.stride
