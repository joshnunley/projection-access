import Joint
import Score
import Block

/-! The largest score of an unrestricted fit. With a fraction `p` of the rows and free signs, the
score is governed by the longest signed combination of rows, and a union bound applies. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Access

/-- Fractional weights do no better than the best subset. -/
lemma weights_le_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : K ≤ Fintype.card ι)
    {a w : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ∑ i, w i ≤ K) {B : ℝ}
    (hB : ∀ S : Finset ι, #S = K → ∑ i ∈ S, a i ≤ B) : ∑ i, a i * w i ≤ B := by
  have hne : (powersetCard K (univ : Finset ι)).Nonempty := powersetCard_nonempty.2 (by simpa)
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ (fun S => ∑ i ∈ S, a i) hne
  have hcard : #S = K := (mem_powersetCard.1 hS).2
  refine le_trans ?_ (hB S hcard)
  -- a threshold separates the best subset from the rest
  have swap : ∀ i ∈ S, ∀ j ∉ S, a j ≤ a i := by
    intro i hi j hj
    have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
    have h1 : insert j (S.erase i) ∈ powersetCard K (univ : Finset ι) := by
      refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem hj', card_erase_of_mem hi, hcard]
      have := card_pos.2 ⟨i, hi⟩
      omega
    have h2 := hmax _ h1
    rw [sum_insert hj', ← add_sum_erase S a hi] at h2
    linarith
  obtain ⟨t, ht0, h1, h2⟩ : ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ S, t ≤ a i) ∧ ∀ j ∉ S, a j ≤ t := by
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨∑ i, a i, sum_nonneg fun i _ => ha i, by simp [h], fun j _ =>
        single_le_sum (f := a) (fun i _ => ha i) (mem_univ j)⟩
    · obtain ⟨i, hi, hm⟩ := exists_min_image S a h
      exact ⟨a i, ha i, hm, fun j hj => swap i hi j hj⟩
  have h3 : ∀ i, a i * w i ≤ t * w i + if i ∈ S then a i - t else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      nlinarith [h1 i hi, (hw i).1, (hw i).2, mul_nonneg (sub_nonneg.2 (h1 i hi))
        (sub_nonneg.2 (hw i).2)]
    · rw [if_neg hi, add_zero]
      exact mul_le_mul_of_nonneg_right (h2 i hi) (hw i).1
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => h3 i
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_sub_distrib, sum_const, hcard,
    nsmul_eq_mul] at h4
  nlinarith [mul_le_mul_of_nonneg_left hs ht0]

/-- An average over the rows. -/
lemma integral_rowLaw {n r : ℕ} (Y : Matrix (Fin n) (Fin r) ℝ) {f : (Fin r → ℝ) → ℝ}
    (hf : Measurable f) : ∫ x, f x ∂(rowLaw Y) = (n : ℝ)⁻¹ * ∑ i, f (Y i) := by
  rw [rowLaw, integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    integral_unif]

/-- The signed indicator of a set of rows, scaled to unit length. -/
noncomputable def dir {n : ℕ} (S T : Finset (Fin n)) : Fin n → ℝ := fun i =>
  if i ∈ S then (if i ∈ T then -(√(#S : ℝ))⁻¹ else (√(#S : ℝ))⁻¹) else 0

lemma dir_unit {n : ℕ} {S : Finset (Fin n)} (T : Finset (Fin n)) (hS : 0 < #S) :
    dir S T ⬝ᵥ dir S T = 1 := by
  have hc : (0 : ℝ) < #S := Nat.cast_pos.2 hS
  have h1 : ∀ i, dir S T i * dir S T i = if i ∈ S then (#S : ℝ)⁻¹ else 0 := by
    intro i
    unfold dir
    have h2 : (√(#S : ℝ))⁻¹ * (√(#S : ℝ))⁻¹ = (#S : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le]
    split_ifs <;> simp [h2]
  rw [dotProduct]
  simp_rw [h1]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

section fits
variable {n d K : ℕ} {p s : ℝ}

/-- When no signed combination of `K` rows is long, every score is small. -/
lemma score_of_short (h0 : 0 < p) (h1 : p ≤ 1) (hn : 0 < n) (hK : 0 < K) (hKn : K ≤ n)
    (hp : p * n ≤ K) (hs : 0 ≤ s) {X : Matrix (Fin n) (Fin d) ℝ}
    (h : ∀ S ∈ powersetCard K (univ : Finset (Fin n)), ∀ T ∈ S.powerset,
      Exposure.comb (dir S T) X ⬝ᵥ Exposure.comb (dir S T) X ≤ s * d)
    {Q : Matrix (Fin d) (Fin 1) ℝ} (hQ : Qᵀ * Q = 1) :
    score p (rowLaw (X * Q)) ≤ √(K / (p * n)) * (√s * √(d / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have := rowLaw_prob hn (X * Q)
  set q : Fin d → ℝ := fun j => Q j 0 with hq
  have hq1 : q ⬝ᵥ q = 1 := by
    have := congrFun (congrFun hQ 0) 0
    simpa [Matrix.mul_apply, dotProduct, hq] using this
  set y : Fin n → ℝ := fun i => (X * Q) i 0 with hy
  have hy' : ∀ i, y i = X i ⬝ᵥ q := fun i => rfl
  have key : ∀ S : Finset (Fin n), #S = K → ∑ i ∈ S, |y i| ≤ √K * √(s * d) := by
    intro S hS
    set T := S.filter fun i => y i < 0 with hT
    have hT' : T ∈ S.powerset := mem_powerset.2 (filter_subset _ _)
    have h2 := h S (mem_powersetCard.2 ⟨subset_univ _, hS⟩) T hT'
    have h3 : ∑ i ∈ S, |y i| = √K * (Exposure.comb (dir S T) X ⬝ᵥ q) := by
      unfold Exposure.comb
      have h4 : ∑ i ∈ S, |y i| = ∑ i, if i ∈ S then |y i| else 0 := by
        rw [sum_ite_mem, univ_inter]
      rw [sum_dotProduct, mul_sum, h4]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, ← hy', smul_eq_mul, dir, hS]
      have hr : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.2 hK').ne'
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos hi]
        by_cases hi' : y i < 0
        · rw [if_pos (mem_filter.2 ⟨hi, hi'⟩), abs_of_neg hi']; field_simp
        · rw [if_neg fun h : i ∈ T => hi' (mem_filter.1 h).2, abs_of_nonneg (not_lt.1 hi')]; field_simp
      · rw [if_neg hi, if_neg hi, zero_mul, mul_zero]
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
    have h4 := sum_mul_sq_le_sq_mul_sq univ (Exposure.comb (dir S T) X) q
    have h5 : ∑ j, q j ^ 2 = 1 := by rw [← hq1]; exact sum_congr rfl fun j _ => sq _
    rw [h5, mul_one] at h4
    exact h4.trans_eq (sum_congr rfl fun j _ => sq _)
  refine score_le h0 h1 fun w hw => ?_
  obtain ⟨mw, hw1, hw2⟩ := hw
  have mw' : Measurable fun x : Fin 1 → ℝ => |x 0| * w x := measurable_mag.mul mw
  rw [integral_rowLaw _ mw']
  rw [integral_rowLaw _ mw] at hw2
  have h2 : ∑ i, w ((X * Q) i) ≤ K := by
    have : ∑ i, w ((X * Q) i) = p * n := by rw [← hw2]; field_simp
    rw [this]; exact hp
  have h3 := weights_le_subset (K := K) (by simpa using hKn) (fun i => abs_nonneg (y i))
    (fun i => hw1 ((X * Q) i)) h2 key
  calc (n : ℝ)⁻¹ * ∑ i, |(X * Q) i 0| * w ((X * Q) i) ≤ (n : ℝ)⁻¹ * (√K * √(s * d)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by
      rw [Real.sqrt_div hK'.le, Real.sqrt_mul h0.le, Real.sqrt_mul hs, Real.sqrt_div (by positivity)]
      have e : (n : ℝ) = √n * √n := (Real.mul_self_sqrt hn'.le).symm
      have e1 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
      have e2 : √p ≠ 0 := (Real.sqrt_pos.2 h0).ne'
      rw [show (n : ℝ)⁻¹ = (√n * √n)⁻¹ by rw [← e]]
      field_simp

/-- The number of signed choices. -/
lemma choices_le (h0 : 0 < p) (hK : K ≤ n) (hp : (K : ℝ) ≤ p * n + 1) (h1 : p ≤ 1) :
    (n.choose K * 2 ^ K : ℝ) ≤ Real.exp (p * n + (p * n + 1) * (Real.log (1 / p) + Real.log 2)) := by
  have h2 : (n.choose K : ℝ) * p ^ K ≤ Real.exp (p * n) := by
    calc (n.choose K : ℝ) * p ^ K ≤ (p + 1) ^ n := by
          rw [add_pow]
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => p ^ m * 1 ^ (n - m) *
            (n.choose m : ℝ)) (fun m _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hK)))
          simp only [one_pow, mul_one]; ring
      _ ≤ (Real.exp p) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : 0 ≤ Real.log (1 / p) + Real.log 2 :=
    add_nonneg (Real.log_nonneg ((one_le_div h0).2 h1)) (Real.log_nonneg one_le_two)
  have h4 : ((2 : ℝ) / p) ^ K ≤ Real.exp ((p * n + 1) * (Real.log (1 / p) + Real.log 2)) := by
    have h5 : (2 : ℝ) / p = Real.exp (Real.log (1 / p) + Real.log 2) := by
      rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log zero_lt_two]; ring
    rw [h5, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hp h3)
  calc (n.choose K * 2 ^ K : ℝ) = (n.choose K * p ^ K) * ((2 : ℝ) / p) ^ K := by
        rw [div_pow]; field_simp
    _ ≤ Real.exp (p * n) * Real.exp ((p * n + 1) * (Real.log (1 / p) + Real.log 2)) :=
        mul_le_mul h2 h4 (by positivity) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- **Unrestricted upper bound for one size.** The score of every frame is below the stated
level, except with the probability given by the union bound. -/
theorem extreme_tail (h0 : 0 < p) (h1 : p ≤ 1) (hn : 0 < n) (hK : 0 < K) (hKn : K ≤ n)
    (hp : p * n ≤ K) (hp' : (K : ℝ) ≤ p * n + 1) (hs : 1 < s) :
    (Exposure.gmat (Fin n) (Fin d)).real {X | ∃ Q : Matrix (Fin d) (Fin 1) ℝ, Qᵀ * Q = 1 ∧
      √(K / (p * n)) * (√s * √(d / n)) < score p (rowLaw (X * Q))} ≤
      Real.exp (p * n + (p * n + 1) * (Real.log (1 / p) + Real.log 2) - d * Exposure.rate s) := by
  have h2 : (Exposure.gmat (Fin n) (Fin d)).real {X | ∃ Q : Matrix (Fin d) (Fin 1) ℝ, Qᵀ * Q = 1 ∧
      √(K / (p * n)) * (√s * √(d / n)) < score p (rowLaw (X * Q))} ≤
      (Exposure.gmat (Fin n) (Fin d)).real (⋃ S ∈ powersetCard K (univ : Finset (Fin n)),
        ⋃ T ∈ S.powerset, {X | s * d ≤
          Exposure.comb (dir S T) X ⬝ᵥ Exposure.comb (dir S T) X}) := by
    refine measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)
    obtain ⟨Q, hQ, h3⟩ := hX
    by_contra h4
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, Set.mem_ofPred_eq, not_le] at h4
    exact absurd (score_of_short h0 h1 hn hK hKn hp (by linarith)
      (fun S hS T hT => (h4 S hS T hT).le) hQ) (not_le.2 h3)
  refine h2.trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h3 : ∀ S ∈ powersetCard K (univ : Finset (Fin n)),
      (Exposure.gmat (Fin n) (Fin d)).real (⋃ T ∈ S.powerset, {X | s * d ≤
        Exposure.comb (dir S T) X ⬝ᵥ Exposure.comb (dir S T) X}) ≤
        2 ^ K * Real.exp (-(d * Exposure.rate s)) := by
    intro S hS
    have hc := (mem_powersetCard.1 hS).2
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (Real.exp (-(d * Exposure.rate s))) fun T _ => ?_).trans_eq ?_
    · have := Exposure.single_tail (κ := Fin d) (dir_unit T (hc ▸ hK)) hs
      rwa [Fintype.card_fin] at this
    · rw [card_powerset, hc, nsmul_eq_mul]; push_cast; rfl
  refine (sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, sub_eq_add_neg,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_right (choices_le h0 hKn hp' h1) (Real.exp_pos _).le

end fits

end Access

#print axioms Access.extreme_tail
