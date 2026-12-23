import CoarseView
import Cells

-- Copied from the empty-bands companion, commit 454d7fe, lean/CoarseRows.lean.

/-! The rows of a delayed displacement on the coarse grid: blocks of increments, and the changes of
the predictions at the coarse times. Blocks are independent of the past, the marks add up to the
displacement, and the residual bounds hold up to `e`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed Rows probe outputs outputLaw)

variable {r J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} {D : Input r J → Fin r → ℝ} {τ : ℕ → ℕ}

/-- The block of increments between two times. -/
def runSum (i k : ℕ) (p : Input r J) : Fin r → ℝ := ∑ l ∈ Finset.Ico i k, jumpAt l p

lemma runSum_before {i k n : ℕ} (hk : k ≤ n) :
    Measurable[before r J n] (runSum i k : Input r J → Fin r → ℝ) := by
  refine Finset.measurable_fun_sum _ fun l hl => ?_
  exact (jumpAt_before l).mono (Access.before_mono r J ((Nat.succ_le_of_lt (Finset.mem_Ico.1 hl).2).trans hk)) le_rfl

lemma measurable_runSum (i k : ℕ) : Measurable (runSum i k : Input r J → Fin r → ℝ) :=
  (runSum_before le_rfl).mono (Access.before_le r J k) le_rfl

/-- A block of increments is Gaussian. -/
lemma runSum_law (hS : Schedule J S) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ J) :
    (inputs J S).map (runSum i k) = Access.gauss (S k - S i) := by
  have hm := measurable_runSum (r := r) (J := J) i k
  refine Access.gauss_ext (sched_diff hS hik hk) fun t => ?_
  have hc : Continuous fun x : Fin r → ℝ => Complex.exp ((x ⬝ᵥ t : ℝ) * Complex.I) := by
    unfold dotProduct; fun_prop
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have h1 : ∀ θ : ℝ, ∫ p, Real.cos (θ + runSum i k p ⬝ᵥ t) ∂(inputs J S) =
      Real.exp (-(t ⬝ᵥ (S k - S i) *ᵥ t) / 2) * Real.cos θ := fun θ => by
    have h := cos_run hS hik hk (Z := fun _ => θ) measurable_const t
    simpa [runSum] using h
  have hd : Measurable fun p => runSum i k p ⬝ᵥ t := (measurable_dot t).comp hm
  have i1 : Integrable (fun p => Real.cos (runSum i k p ⬝ᵥ t)) (inputs J S) :=
    Integrable.of_bound (Real.measurable_cos.comp hd).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by simpa using Real.abs_cos_le_one _)
  have i2 : Integrable (fun p => Real.sin (runSum i k p ⬝ᵥ t)) (inputs J S) :=
    Integrable.of_bound (Real.measurable_sin.comp hd).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by simpa using Real.abs_sin_le_one _)
  have h2 : ∫ p, Real.cos (runSum i k p ⬝ᵥ t) ∂(inputs J S) =
      Real.exp (-(t ⬝ᵥ (S k - S i) *ᵥ t) / 2) := by simpa using h1 0
  have h3 : ∫ p, Real.sin (runSum i k p ⬝ᵥ t) ∂(inputs J S) = 0 := by
    have h := h1 (-(Real.pi / 2))
    rw [Real.cos_neg, Real.cos_pi_div_two, mul_zero] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [neg_add_eq_sub, Real.cos_sub_pi_div_two]
  have h4 : ∀ p : Input r J, Complex.exp ((runSum i k p ⬝ᵥ t : ℝ) * Complex.I) =
      ((Real.cos (runSum i k p ⬝ᵥ t) : ℝ) : ℂ) + ((Real.sin (runSum i k p ⬝ᵥ t) : ℝ) : ℂ) *
        Complex.I := fun p => by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [h4]
  rw [integral_add i1.ofReal (i2.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, h2, h3]
  push_cast
  simp

lemma runSum_memLp (hS : Schedule J S) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ J) :
    MemLp (runSum i k) 2 (inputs J S) := by
  have h := Access.gauss_memLp (S k - S i)
  rw [← runSum_law hS hik hk] at h
  exact (memLp_map_measure_iff (by fun_prop) (measurable_runSum i k).aemeasurable).1 h

lemma runSum_sq (hS : Schedule J S) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ J) (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ runSum i k p) ^ 2 ∂(inputs J S) = a ⬝ᵥ (S k - S i) *ᵥ a := by
  rw [← Access.gauss_sq (sched_diff hS hik hk) a, ← runSum_law hS hik hk,
    integral_map (measurable_runSum i k).aemeasurable (Continuous.aestronglyMeasurable (by
      unfold dotProduct; fun_prop))]

/-- The change of the prediction at the coarse time `i`. -/
def runMark (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (D : Input r J → Fin r → ℝ) (τ : ℕ → ℕ) :
    ℕ → Input r J → Fin r → ℝ
  | 0 => guess S D (τ 0)
  | i + 1 => guess S D (τ (i + 1)) - guess S D (τ i)

/-- The rows on the coarse grid. -/
def runRows (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (D : Input r J → Fin r → ℝ) (τ : ℕ → ℕ) (n : ℕ)
    (p : Input r J) : Rows r n :=
  (fun i => runSum (τ i) (τ (i + 1)) p, fun i => runMark S D τ i p)

lemma runMark_before (hτ : Monotone τ) (i : ℕ) :
    Measurable[before r J (τ i)] (runMark S D τ i) := by
  cases i with
  | zero => exact guess_before _
  | succ i =>
    exact (guess_before _).sub
      ((guess_before _).mono (Access.before_mono r J (hτ (Nat.le_succ i))) le_rfl)

lemma measurable_runRows (hτ : Monotone τ) (n : ℕ) : Measurable (runRows S D τ n) := by
  refine (measurable_pi_iff.2 fun i => measurable_runSum _ _).prodMk (measurable_pi_iff.2 fun i => ?_)
  exact (runMark_before hτ i).mono (Access.before_le r J _) le_rfl

lemma runMark_sum (n : ℕ) (p : Input r J) :
    ∑ i ∈ Finset.range (n + 1), runMark S D τ i p = guess S D (τ n) p := by
  induction n with
  | zero => simp [runMark]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [runMark]

lemma runMark_later (i n : ℕ) (hi : i ≤ n) (p : Input r J) :
    ∑ j ∈ Finset.range (n + 1), (if i < j then runMark S D τ j p else 0) =
      guess S D (τ n) p - guess S D (τ i) p := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega)
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, if_pos (by omega)]
    simp [runMark]

lemma runSum_all (hτ : Monotone τ) (n : ℕ) (p : Input r J) :
    ∑ i ∈ Finset.range n, runSum (τ i) (τ (i + 1)) p = runSum (τ 0) (τ n) p := by
  induction n with
  | zero => simp [runSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, runSum, runSum, runSum,
      Finset.sum_Ico_consecutive _ (hτ (Nat.zero_le n)) (hτ (Nat.le_succ n))]

lemma runSum_total (p : Input r J) : runSum 0 J p = ∑ j, p.2 j := by
  rw [runSum, ← Finset.range_eq_Ico, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [jumpAt]

/-- Coarse times for the grid with `m + 1` steps. -/
structure Times (J m : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (e : ℝ) (τ : ℕ → ℕ) : Prop where
  zero : τ 0 = 0
  mono : Monotone τ
  le : ∀ i, τ i ≤ J
  last : τ m = J
  gap : ∀ i, τ i < J → (S (τ (i + 1))).trace ≤ (S (τ i + 1)).trace + e

/-- Coarse times exist as soon as `m` is large, for every schedule. -/
lemma exists_times (hS : Schedule J S) {m : ℕ} {e : ℝ} (he : 0 ≤ e) (hm : (r : ℝ) ≤ m * e) :
    ∃ τ, Times J (m + 1) S e τ := by
  refine ⟨levels (fun j => (S j).trace) e J, rfl, levels_mono he, levels_le, levels_end ?_,
    fun i hi => levels_gap he (by simp [hS.zero]) (fun h => ?_) hi⟩
  · simpa [hS.one] using hm
  · exact (sched_psd hS h).trace_nonneg

variable {m : ℕ} {e : ℝ}

lemma Times.schedule (h : Times J m S e τ) (hS : Schedule J S) :
    Schedule (m + 1) fun i => S (τ i) := by
  have h1 : τ (m + 1) = J := le_antisymm (h.le _) (h.last ▸ h.mono (Nat.le_succ m))
  exact ⟨by simp [h.zero, hS.zero], by simp [h1, hS.one],
    fun j _ => sched_diff hS (h.mono (Nat.le_succ j)) (h.le _)⟩

lemma Times.incr (h : Times J m S e τ) (p : Input r J) :
    Access.incr (runRows S D τ (m + 1) p) = ∑ j, p.2 j := by
  have h1 : τ (m + 1) = J := le_antisymm (h.le _) (h.last ▸ h.mono (Nat.le_succ m))
  rw [← runSum_total, Access.incr]
  change ∑ i : Fin (m + 1), runSum (τ i) (τ (i + 1)) p = _
  rw [Fin.sum_univ_eq_sum_range (fun i => runSum (τ i) (τ (i + 1)) p), runSum_all h.mono, h.zero, h1]

lemma Times.later (h : Times J m S e τ) (hD : Delayed J S 1 D) {i : ℕ} (hi : i ≤ m)
    (p : Input r J) :
    ∑ j : Fin (m + 1), (if i < j.1 then (runRows S D τ (m + 1) p).2 j else 0) =
      D p - guess S D (τ i) p := by
  change ∑ j : Fin (m + 1), (if i < j.1 then runMark S D τ j p else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if i < j then runMark S D τ j p else 0),
    runMark_later i m hi, h.last, guess_full hD.meas hD.sq]

lemma Times.disp (h : Times J m S e τ) (hD : Delayed J S 1 D) (p : Input r J) :
    Access.disp (runRows S D τ (m + 1) p) = D p := by
  change ∑ j : Fin (m + 1), runMark S D τ j p = _
  rw [Fin.sum_univ_eq_sum_range (fun j => runMark S D τ j p), runMark_sum, h.last,
    guess_full hD.meas hD.sq]

/-- Blocks are independent of the earlier blocks and marks. -/
lemma Times.test (h : Times J m S e τ) (hS : Schedule J S) (j : Fin (m + 1))
    (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ) :
    ∫ p, Real.cos (θ + (probe j s t (runRows S D τ (m + 1) p) +
        (runRows S D τ (m + 1) p).1 j ⬝ᵥ v)) ∂(inputs J S) =
      Real.exp (-(v ⬝ᵥ (S (τ (j + 1)) - S (τ j)) *ᵥ v) / 2) *
        ∫ p, Real.cos (θ + probe j s t (runRows S D τ (m + 1) p)) ∂(inputs J S) := by
  have hdot : ∀ w : Fin r → ℝ, Measurable fun x : Fin r → ℝ => w ⬝ᵥ x := fun w => by
    unfold dotProduct; fun_prop
  have hm : Measurable[before r J (τ j)]
      fun p => θ + probe j s t (runRows S D τ (m + 1) p) := by
    refine measurable_const.add (Measurable.add ?_ ?_)
    · refine Finset.measurable_fun_sum _ fun i _ => (hdot (s i)).comp ?_
      by_cases hi : i.1 < j.1
      · simp only [Access.cut, if_pos hi]
        exact runSum_before (h.mono hi)
      · simp only [Access.cut, if_neg hi]
        exact measurable_const
    · refine Finset.measurable_fun_sum _ fun i _ => (hdot (t i)).comp ?_
      by_cases hi : i.1 < j.1 + 1
      · simp only [Access.cut, if_pos hi]
        exact (runMark_before h.mono i).mono
          (Access.before_mono r J (h.mono (Nat.le_of_lt_succ hi))) le_rfl
      · simp only [Access.cut, if_neg hi]
        exact measurable_const
  rw [← cos_run hS (h.mono (Nat.le_succ j)) (h.le _) hm v]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [← add_assoc]
  rfl

/-- The residual bounds on the coarse grid. -/
lemma Times.delay (h : Times J m S e τ) (he : 0 ≤ e) (hS : Schedule J S) (hD : Delayed J S 1 D)
    {i : ℕ} (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ (D p - guess S D (τ i) p)) ^ 2 ∂(inputs J S) ≤
      a ⬝ᵥ (1 - S (τ (i + 1))) *ᵥ a + e * (a ⬝ᵥ a) := by
  have ha : 0 ≤ a ⬝ᵥ a := Access.Exposure.dot_self_nonneg a
  rcases (h.le i).lt_or_eq with hi | hi
  · refine (hD.delay _ hi a).trans ?_
    rw [form_rest, form_rest]
    have h1 : a ⬝ᵥ S (τ (i + 1)) *ᵥ a ≤ a ⬝ᵥ S (τ i + 1) *ᵥ a + e * (a ⬝ᵥ a) := by
      rcases le_total (τ (i + 1)) (τ i + 1) with hc | hc
      · have h2 := form_nonneg (sched_diff hS hc hi) a
        rw [form_sub] at h2
        have := mul_nonneg he ha
        linarith
      · have h2 := Access.Gauge.quad_le_trace (sched_diff hS hc (h.le _)) a
        rw [form_sub, trace_sub] at h2
        have h3 := h.gap i hi
        have h4 : ((S (τ (i + 1))).trace - (S (τ i + 1)).trace) * (a ⬝ᵥ a) ≤ e * (a ⬝ᵥ a) :=
          mul_le_mul_of_nonneg_right (by linarith) ha
        linarith
    linarith
  · rw [hi, guess_full hD.meas hD.sq]
    have h2 := form_nonneg (sched_rest hS (h.le (i + 1))) a
    have := mul_nonneg he ha
    simpa using add_nonneg h2 this

lemma Times.incr_memLp (h : Times J m S e τ) (hS : Schedule J S) :
    MemLp (fun p => Access.incr (runRows S D τ (m + 1) p)) 2 (inputs J S) := by
  simp only [h.incr, ← runSum_total]
  exact runSum_memLp hS (Nat.zero_le _) le_rfl

lemma Times.incr_sq (h : Times J m S e τ) (hS : Schedule J S) (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ Access.incr (runRows S D τ (m + 1) p)) ^ 2 ∂(inputs J S) = a ⬝ᵥ a := by
  simp only [h.incr, ← runSum_total]
  rw [runSum_sq hS (Nat.zero_le _) le_rfl, hS.one, hS.zero, sub_zero, one_mulVec]

lemma Times.disp_memLp (h : Times J m S e τ) (hD : Delayed J S 1 D) :
    MemLp (fun p => Access.disp (runRows S D τ (m + 1) p)) 2 (inputs J S) := by
  simp only [h.disp hD]
  exact hD.sq

lemma Times.disp_sq (h : Times J m S e τ) (hD : Delayed J S 1 D) (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ Access.disp (runRows S D τ (m + 1) p)) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ a := by
  simp only [h.disp hD]
  simpa using hD.total a

lemma Times.later_memLp (h : Times J m S e τ) (hD : Delayed J S 1 D) {i : ℕ} (hi : i ≤ m) :
    MemLp (fun p => ∑ j : Fin (m + 1), if i < j.1 then (runRows S D τ (m + 1) p).2 j else 0) 2
      (inputs J S) := by
  simp only [h.later hD hi]
  exact hD.sq.sub (guess_memLp hD.sq _)

lemma Times.later_sq (h : Times J m S e τ) (he : 0 ≤ e) (hS : Schedule J S) (hD : Delayed J S 1 D)
    {i : ℕ} (hi : i ≤ m) (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then (runRows S D τ (m + 1) p).2 j else 0) ^ 2
      ∂(inputs J S) ≤ a ⬝ᵥ (1 - S (τ (i + 1))) *ᵥ a + e * (a ⬝ᵥ a) := by
  simp only [h.later hD hi]
  exact h.delay he hS hD a

/-- Second moments of the marks. -/
lemma Times.mark_sq (h : Times J m S e τ) (hS : Schedule J S) (hD : Delayed J S 1 D) (i : ℕ)
    (a : Fin r → ℝ) :
    ∫ p, (a ⬝ᵥ runMark S D τ i p) ^ 2 ∂(inputs J S) ≤ 4 * (a ⬝ᵥ a) := by
  have two : ∀ F G : Input r J → Fin r → ℝ, MemLp F 2 (inputs J S) → MemLp G 2 (inputs J S) →
      ∫ p, (a ⬝ᵥ F p) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ a → ∫ p, (a ⬝ᵥ G p) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ a →
      ∫ p, (a ⬝ᵥ (F p - G p)) ^ 2 ∂(inputs J S) ≤ 4 * (a ⬝ᵥ a) := by
    intro F G hF hG h1 h2
    have i1 := (Access.memLp_dotProduct hF a).integrable_sq
    have i2 := (Access.memLp_dotProduct hG a).integrable_sq
    have h3 : ∫ p, (a ⬝ᵥ (F p - G p)) ^ 2 ∂(inputs J S) ≤
        ∫ p, (2 * (a ⬝ᵥ F p) ^ 2 + 2 * (a ⬝ᵥ G p) ^ 2) ∂(inputs J S) := by
      refine integral_mono (Access.memLp_dotProduct (hF.sub hG) a).integrable_sq
        ((i1.const_mul 2).add (i2.const_mul 2)) fun p => ?_
      simp only [dotProduct_sub]
      nlinarith [sq_nonneg (a ⬝ᵥ F p + a ⬝ᵥ G p)]
    rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
      integral_const_mul] at h3
    linarith
  cases i with
  | zero =>
    have h1 := two D (fun p => D p - guess S D (τ 0) p) hD.sq (hD.sq.sub (guess_memLp hD.sq _))
      (by simpa using hD.total a) (resid_sq hS hD (h.le 0) a)
    simpa [runMark] using h1
  | succ i =>
    have h1 := two (fun p => D p - guess S D (τ i) p) (fun p => D p - guess S D (τ (i + 1)) p)
      (hD.sq.sub (guess_memLp hD.sq _)) (hD.sq.sub (guess_memLp hD.sq _))
      (resid_sq hS hD (h.le i) a) (resid_sq hS hD (h.le (i + 1)) a)
    simpa [runMark] using h1

lemma runMark_memLp (hD : Delayed J S 1 D) (i : ℕ) :
    MemLp (runMark S D τ i) 2 (inputs J S) := by
  cases i with
  | zero => exact guess_memLp hD.sq _
  | succ i => exact (guess_memLp hD.sq _).sub (guess_memLp hD.sq _)

lemma runRows_memLp (h : Times J m S e τ) (hS : Schedule J S) (hD : Delayed J S 1 D) :
    MemLp (runRows S D τ (m + 1)) 2 (inputs J S) :=
  memLp_prod_iff.2 ⟨memLp_pi_iff.2 fun i => runSum_memLp hS (h.mono (Nat.le_succ i)) (h.le _),
    memLp_pi_iff.2 fun i => runMark_memLp hD i⟩

/-- Mean square length from bounds in every direction. -/
lemma len_from_forms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Fin r → ℝ}
    (hF : MemLp F 2 P) {C : ℝ} (h : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ F x) ^ 2 ∂P ≤ C * (a ⬝ᵥ a)) :
    ∫ x, F x ⬝ᵥ F x ∂P ≤ r * C := by
  rw [Access.integral_len hF]
  refine (Finset.sum_le_sum fun i _ => h _).trans (le_of_eq ?_)
  simp

lemma norm_rows_sq {n : ℕ} (x : Rows r n) :
    ‖x‖ ^ 2 ≤ ∑ i, x.1 i ⬝ᵥ x.1 i + ∑ i, x.2 i ⬝ᵥ x.2 i := by
  have h0 : ∀ y : Fin r → ℝ, 0 ≤ y ⬝ᵥ y := Access.Exposure.dot_self_nonneg
  have h1 : ∀ y : Fin n → Fin r → ℝ, ‖y‖ ≤ √(∑ i, y i ⬝ᵥ y i) := fun y => by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => y i ⬝ᵥ y i) (fun i _ => h0 _)
      (Finset.mem_univ i))
    rw [sq]
    exact Finset.single_le_sum (f := fun k => y i k * y i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h2 : ∀ y : Fin n → Fin r → ℝ, 0 ≤ ∑ i, y i ⬝ᵥ y i := fun y =>
    Finset.sum_nonneg fun i _ => h0 _
  have h3 : ‖x‖ ≤ √(∑ i, x.1 i ⬝ᵥ x.1 i + ∑ i, x.2 i ⬝ᵥ x.2 i) := by
    rw [Prod.norm_def]
    exact max_le ((h1 _).trans (Real.sqrt_le_sqrt (by linarith [h2 x.2])))
      ((h1 _).trans (Real.sqrt_le_sqrt (by linarith [h2 x.1])))
  calc ‖x‖ ^ 2 ≤ √(∑ i, x.1 i ⬝ᵥ x.1 i + ∑ i, x.2 i ⬝ᵥ x.2 i) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = _ := Real.sq_sqrt (add_nonneg (h2 _) (h2 _))

/-- The second moment of the rows has a bound that depends only on `r` and `m`. -/
lemma Times.moment (h : Times J m S e τ) (hS : Schedule J S) (hD : Delayed J S 1 D) :
    ∫ p, ‖runRows S D τ (m + 1) p‖ ^ 2 ∂(inputs J S) ≤ ((m : ℝ) + 1) * (r * 5) := by
  have i1 : ∀ i : Fin (m + 1), Integrable (fun p => runSum (τ i) (τ (i + 1)) p ⬝ᵥ
      runSum (τ i) (τ (i + 1)) p) (inputs J S) := fun i =>
    Access.integrable_len (runSum_memLp hS (h.mono (Nat.le_succ i)) (h.le _))
  have i2 : ∀ i : Fin (m + 1), Integrable (fun p => runMark S D τ i p ⬝ᵥ runMark S D τ i p)
      (inputs J S) := fun i => Access.integrable_len (runMark_memLp hD i)
  have b1 : ∀ i : Fin (m + 1), ∫ p, runSum (τ i) (τ (i + 1)) p ⬝ᵥ runSum (τ i) (τ (i + 1)) p
      ∂(inputs J S) ≤ r * 1 := fun i =>
    len_from_forms (runSum_memLp hS (h.mono (Nat.le_succ i)) (h.le _)) fun a => by
      rw [runSum_sq hS (h.mono (Nat.le_succ i)) (h.le _), form_sub, one_mul]
      have h1 := form_nonneg (sched_rest hS (h.le (i + 1))) a
      have h2 := form_nonneg (sched_psd hS (h.le i)) a
      rw [form_rest] at h1
      linarith
  have b2 : ∀ i : Fin (m + 1), ∫ p, runMark S D τ i p ⬝ᵥ runMark S D τ i p ∂(inputs J S) ≤ r * 4 :=
    fun i => len_from_forms (runMark_memLp hD i) fun a => h.mark_sq hS hD i a
  have h1 : ∫ p, ‖runRows S D τ (m + 1) p‖ ^ 2 ∂(inputs J S) ≤
      ∫ p, (∑ i : Fin (m + 1), runSum (τ i) (τ (i + 1)) p ⬝ᵥ runSum (τ i) (τ (i + 1)) p +
        ∑ i : Fin (m + 1), runMark S D τ i p ⬝ᵥ runMark S D τ i p) ∂(inputs J S) :=
    integral_mono ((runRows_memLp h hS hD).integrable_norm_pow two_ne_zero)
      ((integrable_finsetSum _ fun i _ => i1 i).add (integrable_finsetSum _ fun i _ => i2 i))
      fun p => norm_rows_sq _
  rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) (integrable_finsetSum _ fun i _ => i2 i),
    integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i] at h1
  refine h1.trans ((add_le_add (Finset.sum_le_sum fun i _ => b1 i)
    (Finset.sum_le_sum fun i _ => b2 i)).trans (le_of_eq ?_))
  simp; ring

end Band

#print axioms Band.Times.moment
