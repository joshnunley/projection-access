import Moves
import Chain
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Walk.lean.
/-! The run of the machine. A round has `k` turns for questions, one for a column direction and one for a row direction.
After enough rounds all questions are answered and nothing is known too well, and then everything is revealed. -/
open MeasureTheory WithLp Set Filter
open scoped RealInnerProductSpace Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {n d : ℕ}

/-- The parameters of a run: the questions, the weights of the two parts of the data, the threshold, the number of
questions and the number of rounds. -/
structure Setup (n d : ℕ) where
  Q : ℕ → (ℕ → ℝ) → Mx n d
  c : ℝ
  s₀ : ℝ
  h : ℝ
  k : ℕ
  m : ℕ
  Q_meas : ∀ j, Measurable (Q j)
  c_pos : 0 < c
  s_pos : 0 < s₀
  sum_one : c ^ 2 + s₀ ^ 2 = 1
  h_pos : 0 < h
  rounds : (k : ℝ) < h / 2 / (c / s₀) ^ 2 * m

namespace Setup
variable (R : Setup n d)

/-- The turn at which everything is revealed. -/
def T : ℕ := (R.k + 2) * R.m + R.k

/-- One turn. -/
def tick (i : ℕ) (s : St n d) (z : Pr n d) : St n d :=
  if i < R.T then (if i % (R.k + 2) < R.k then ask R.Q R.c R.s₀ R.h R.k s z else if i % (R.k + 2) = R.k then col R.h s z else row R.h s z)
  else if i = R.T then fin s z else s

/-- The states. -/
def walk (z : ℕ → Pr n d) : ℕ → St n d
  | 0 => start
  | i + 1 => R.tick i (walk z i) (z i)

theorem tick_cases (i : ℕ) (hi : i < R.T) (s : St n d) (z : Pr n d) : R.tick i s z = ask R.Q R.c R.s₀ R.h R.k s z ∨ R.tick i s z = col R.h s z ∨ R.tick i s z = row R.h s z := by
  unfold tick
  rw [if_pos hi]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem tick_inv (i : ℕ) (hi : i < R.T) {s : St n d} (I : Inv R.c R.s₀ R.h s) (z : Pr n d) : Inv R.c R.s₀ R.h (R.tick i s z) ∧ Step R.c R.s₀ R.h s (R.tick i s z) := by
  rcases R.tick_cases i hi s z with h | h | h <;> rw [h]
  · exact ask_inv I R.h_pos R.c_pos R.sum_one R.Q R.k z
  · exact col_inv I R.h_pos R.c_pos R.s_pos z
  · exact row_inv I R.h_pos R.c_pos R.s_pos z

variable (z : ℕ → Pr n d)

theorem walk_inv {i : ℕ} (hi : i ≤ R.T) : Inv R.c R.s₀ R.h (R.walk z i) := by
  induction i with
  | zero => exact start_inv R.h_pos
  | succ i ih => exact (R.tick_inv i hi (ih (by omega)) _).1

theorem walk_step {i : ℕ} (hi : i < R.T) : Step R.c R.s₀ R.h (R.walk z i) (R.walk z (i + 1)) := (R.tick_inv i hi (R.walk_inv z hi.le) _).2

theorem walk_fin : R.walk z (R.T + 1) = fin (R.walk z R.T) (z R.T) := by
  rw [walk, tick, if_neg (lt_irrefl _), if_pos rfl]

theorem walk_end {i : ℕ} (hi : R.T < i) : R.walk z i = R.walk z (R.T + 1) := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [walk, tick, if_neg (by omega), if_neg (by omega), ih]

theorem act_zero (r : Vc d →L[ℝ] Vc d) (b : Mx n d) : act (0 : Vc n →L[ℝ] Vc n) r b = 0 :=
  act_ext (L' := 0) (fun u v => by rw [act_ten]; simp) b

theorem end_K {i : ℕ} (hi : R.T < i) (x : Pr n d) : (R.walk z i).K x = x := by rw [R.walk_end z hi, walk_fin]; rfl
theorem end_P {i : ℕ} (hi : R.T < i) (b : Mx n d) : (R.walk z i).P b = 0 := by rw [R.walk_end z hi, walk_fin]; exact act_zero _ b

/-- The known parts and the unrevealed parts form a chain. -/
theorem chain : Chain fst₀ (R.T + 1) (fun i => (R.walk z i).K) (fun i => (R.walk z i).P) where
  Ksym i x y := by
    rcases le_or_gt i R.T with h | h
    · exact (R.walk_inv z h).kP.sym x y
    · simp only [R.end_K z h]
  Kidem i x := by
    rcases le_or_gt i R.T with h | h
    · exact (R.walk_inv z h).kP.idem x
    · simp only [R.end_K z h]
  Kup i x := by
    rcases lt_or_ge i R.T with h | h
    · exact (R.walk_step z h).up x
    · simp only [R.end_K z (by omega : R.T < i + 1)]
  Kzero x := rfl
  Kend x := R.end_K z (Nat.lt_succ_self _) x
  Psym i x y := by
    rcases le_or_gt i R.T with h | h
    · exact (R.walk_inv z h).PP.sym x y
    · simp only [R.end_P z h, inner_zero_left, inner_zero_right]
  Pidem i x := by
    rcases le_or_gt i R.T with h | h
    · exact (R.walk_inv z h).PP.idem x
    · simp only [R.end_P z h]
  Pdown i x := by
    rcases lt_or_ge i R.T with h | h
    · exact (R.walk_step z h).down x
    · simp only [R.end_P z (by omega : R.T < i + 1), map_zero]
  Pzero x := act_ext (L' := ContinuousLinearMap.id ℝ _) (fun u v => act_ten _ _ u v) x
  Pend x := R.end_P z (Nat.lt_succ_self _) x
  known i b := by
    rcases le_or_gt i R.T with h | h
    · exact (R.walk_inv z h).known _ (by rw [map_sub, (R.walk_inv z h).PP.idem, sub_self])
    · simp only [R.end_K z h]

section count

theorem ask_j (s : St n d) (y : Pr n d) : (ask R.Q R.c R.s₀ R.h R.k s y).m = s.m ∧ (s.j ≤ R.k → (ask R.Q R.c R.s₀ R.h R.k s y).j ≤ R.k) := by
  unfold ask
  split_ifs with h
  · exact ⟨rfl, fun _ => h.2.2⟩
  · exact ⟨rfl, id⟩

theorem col_j (s : St n d) (y : Pr n d) : (col R.h s y).j = s.j ∧ s.m ≤ (col R.h s y).m := by
  unfold col; split_ifs
  · exact ⟨rfl, le_rfl⟩
  · exact ⟨rfl, Nat.le_succ _⟩
theorem row_j (s : St n d) (y : Pr n d) : (row R.h s y).j = s.j ∧ s.m ≤ (row R.h s y).m := by
  unfold row; split_ifs
  · exact ⟨rfl, le_rfl⟩
  · exact ⟨rfl, Nat.le_succ _⟩

theorem j_le {i : ℕ} (hi : i ≤ R.T) : (R.walk z i).j ≤ R.k := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := ih (by omega)
    rw [walk]
    rcases R.tick_cases i hi (R.walk z i) (z i) with h1 | h1 | h1 <;> rw [h1]
    · exact (R.ask_j _ _).2 h
    · rw [(R.col_j _ _).1]; exact h
    · rw [(R.row_j _ _).1]; exact h

theorem pot_le {i : ℕ} (hi : i ≤ R.T) : phi (R.walk z i) + R.h / 2 / (R.c / R.s₀) ^ 2 * (R.walk z i).m ≤ (R.walk z i).j := by
  induction i with
  | zero => change phi (start : St n d) + _ * ((0:ℕ):ℝ) ≤ ((0:ℕ):ℝ); rw [start_phi]; simp
  | succ i ih => have := ih (by omega); have := (R.walk_step z hi).pot; linarith

theorem count {i : ℕ} (hi : i ≤ R.T) : (R.walk z i).m < R.m := by
  have h1 := R.pot_le z hi
  have h2 := phi_nonneg (R.walk z i)
  have h3 : ((R.walk z i).j : ℝ) ≤ R.k := by exact_mod_cast R.j_le z hi
  have h4 := R.rounds
  have h5 : 0 < R.h / 2 / (R.c / R.s₀) ^ 2 := by have := R.h_pos; have := R.c_pos; have := R.s_pos; positivity
  have h6 : R.h / 2 / (R.c / R.s₀) ^ 2 * (R.walk z i).m < R.h / 2 / (R.c / R.s₀) ^ 2 * R.m := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left h6 h5.le

/-- All questions are answered, and nothing is known too well. -/
def Done (s : St n d) : Prop := s.j = R.k ∧ s.wp R.h = 0 ∧ s.zp R.h = 0

theorem done_tick {i : ℕ} (hi : i < R.T) {s : St n d} (h : R.Done s) (y : Pr n d) : R.tick i s y = s := by
  rcases R.tick_cases i hi s y with h1 | h1 | h1 <;> rw [h1]
  · unfold ask; rw [if_neg]; rintro ⟨-, -, h2⟩; exact absurd h.1 h2.ne
  · unfold col; rw [if_pos h.2.2]
  · unfold row; rw [if_pos h.2.1]

theorem done_walk {i l : ℕ} (hil : i ≤ l) (hl : l ≤ R.T) (h : R.Done (R.walk z i)) : R.walk z l = R.walk z i := by
  induction l, hil using Nat.le_induction with
  | base => rfl
  | succ l _ ih => rw [walk, ih (by omega), R.done_tick (by omega) h]

theorem T_lt {t a : ℕ} (ht : t < R.m) (ha : a < R.k + 2) : (R.k + 2) * t + a < R.T := by
  have : (R.k + 2) * (t + 1) ≤ (R.k + 2) * R.m := Nat.mul_le_mul_left _ ht
  unfold T; rw [Nat.mul_succ] at this; omega

theorem mod_eq {t a : ℕ} (ha : a < R.k + 2) : ((R.k + 2) * t + a) % (R.k + 2) = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

theorem tick_ask {t a : ℕ} (ht : (R.k + 2) * t + a < R.T) (ha : a < R.k) (s : St n d) (y : Pr n d) : R.tick ((R.k + 2) * t + a) s y = ask R.Q R.c R.s₀ R.h R.k s y := by
  unfold tick; rw [if_pos ht, R.mod_eq (by omega), if_pos ha]
theorem tick_col {t : ℕ} (ht : t < R.m) (s : St n d) (y : Pr n d) : R.tick ((R.k + 2) * t + R.k) s y = col R.h s y := by
  unfold tick; rw [if_pos (R.T_lt ht (by omega)), R.mod_eq (by omega), if_neg (lt_irrefl _), if_pos rfl]
theorem tick_row {t : ℕ} (ht : t < R.m) (s : St n d) (y : Pr n d) : R.tick ((R.k + 2) * t + (R.k + 1)) s y = row R.h s y := by
  unfold tick; rw [if_pos (R.T_lt ht (by omega)), R.mod_eq (by omega), if_neg (by omega), if_neg (by omega)]

/-- After the turns for questions, all questions are answered or a direction is known too well. -/
theorem asks {t : ℕ} (ht : t < R.m) {a : ℕ} (ha : a ≤ R.k) : (R.walk z ((R.k + 2) * t + a)).m = (R.walk z ((R.k + 2) * t)).m ∧
    (((R.walk z ((R.k + 2) * t + a)).wp R.h = 0 ∧ (R.walk z ((R.k + 2) * t + a)).zp R.h = 0) → a ≤ (R.walk z ((R.k + 2) * t + a)).j) := by
  induction a with
  | zero => exact ⟨rfl, fun _ => Nat.zero_le _⟩
  | succ a ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨s, hs⟩ : ∃ s, s = R.walk z ((R.k + 2) * t + a) := ⟨_, rfl⟩
    have e : R.walk z ((R.k + 2) * t + (a + 1)) = ask R.Q R.c R.s₀ R.h R.k s (z ((R.k + 2) * t + a)) := by
      rw [← add_assoc, walk, R.tick_ask (R.T_lt ht (by omega)) (by omega), hs]
    rw [e]
    rw [← hs] at h1 h2
    refine ⟨by rw [(R.ask_j _ _).1, h1], fun h3 => ?_⟩
    unfold ask at h3 ⊢
    split_ifs at h3 ⊢ with h4
    · exact Nat.succ_le_succ (h2 ⟨h4.1, h4.2.1⟩)
    · have := h2 h3
      by_contra h5
      exact h4 ⟨h3.1, h3.2, by omega⟩

theorem round (t : ℕ) (ht : t ≤ R.m) : t ≤ (R.walk z ((R.k + 2) * t)).m ∨ R.Done (R.walk z ((R.k + 2) * t)) := by
  induction t with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ t ih =>
    have ht' : t < R.m := ht
    have l1 : (R.k + 2) * (t + 1) = (R.k + 2) * t + (R.k + 1) + 1 := by ring
    have l2 : (R.k + 2) * (t + 1) ≤ R.T := by have := R.T_lt ht' (by omega : R.k + 1 < R.k + 2); omega
    have k1 := R.T_lt ht' (by omega : R.k < R.k + 2)
    rcases ih (by omega) with h | h
    swap
    · right; rw [R.done_walk z (by omega) l2 h]; exact h
    obtain ⟨a1, a2⟩ := R.asks z ht' le_rfl
    obtain ⟨s, hs⟩ : ∃ s, s = R.walk z ((R.k + 2) * t + R.k) := ⟨_, rfl⟩
    rw [← hs] at a1 a2
    by_cases hd : s.wp R.h = 0 ∧ s.zp R.h = 0
    · right
      have hD : R.Done s := ⟨le_antisymm (by rw [hs]; exact R.j_le z k1.le) (a2 hd), hd⟩
      have := R.done_walk z (i := (R.k + 2) * t + R.k) (l := (R.k + 2) * (t + 1)) (by omega) l2 (by rw [← hs]; exact hD)
      rw [this, ← hs]; exact hD
    · left
      have e1 : R.walk z ((R.k + 2) * t + (R.k + 1)) = col R.h s (z ((R.k + 2) * t + R.k)) := by rw [← add_assoc, walk, R.tick_col ht', hs]
      rw [l1, walk, e1, R.tick_row ht']
      by_cases hz : s.zp R.h = 0
      · have hw : s.wp R.h ≠ 0 := fun hw => hd ⟨hw, hz⟩
        have e2 : col R.h s (z ((R.k + 2) * t + R.k)) = s := by unfold col; rw [if_pos hz]
        rw [e2]; unfold row; rw [if_neg hw]
        change t + 1 ≤ s.m + 1; omega
      · refine le_trans ?_ (R.row_j _ _).2
        unfold col; rw [if_neg hz]
        change t + 1 ≤ s.m + 1; omega

/-- **At the end all questions are answered, and nothing is known too well.** -/
theorem done : R.Done (R.walk z R.T) := by
  have h1 : (R.k + 2) * R.m ≤ R.T := Nat.le_add_right _ _
  have h2 : R.Done (R.walk z ((R.k + 2) * R.m)) := (R.round z R.m le_rfl).resolve_left (not_le.2 (R.count z h1))
  rw [R.done_walk z h1 le_rfl h2]; exact h2
end count

section trace

/-- The variance of the error in one direction. -/
def err (b : Mx n d) : ℝ := ∑ i ∈ Finset.range (R.T + 1), ‖((R.walk z (i + 1)).K (fst₀ b) - (R.walk z i).K (fst₀ b)) - fst₀ ((R.walk z i).P b - (R.walk z (i + 1)).P b)‖ ^ 2

/-- The bound for the partial traces. -/
def cap : ℝ := 2 * ((R.c / R.s₀) ^ 2 * (R.h / R.c ^ 2 + 1) + R.m + R.h)

theorem err_le (b : Mx n d) : R.err z b ≤ 4 * ‖b‖ ^ 2 := (R.chain z).error_le b

theorem err_row (u : Vc n) : ∑ l, R.err z (ten u (unit l)) ≤ R.cap * ‖u‖ ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B, B = (R.c / R.s₀) ^ 2 * (R.h / R.c ^ 2 + 1) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by have := R.h_pos; rw [hB]; positivity
  have h1 (b) : R.err z b = 2 * ∑ i ∈ Finset.range (R.T + 1), ⟪(R.walk z i).K (fst₀ ((R.walk z i).P b)), (R.walk z i).K (fst₀ ((R.walk z i).P b - (R.walk z (i + 1)).P b))⟫ := (R.chain z).error b
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_range_succ]
  have h2 : ∑ i ∈ Finset.range R.T, ∑ l, ⟪(R.walk z i).K (fst₀ ((R.walk z i).P (ten u (unit l)))), (R.walk z i).K (fst₀ ((R.walk z i).P (ten u (unit l)) - (R.walk z (i + 1)).P (ten u (unit l))))⟫ ≤
      ∑ i ∈ Finset.range R.T, ((B * ‖(R.walk z i).p u‖ ^ 2 - (R.walk z i).m * ‖u‖ ^ 2) - (B * ‖(R.walk z (i + 1)).p u‖ ^ 2 - (R.walk z (i + 1)).m * ‖u‖ ^ 2)) := by
    refine Finset.sum_le_sum fun i hi => ((R.walk_step z (Finset.mem_range.1 hi)).tr u).trans (le_of_eq ?_)
    rw [hB]; ring
  rw [Finset.sum_range_sub' fun i => B * ‖(R.walk z i).p u‖ ^ 2 - (R.walk z i).m * ‖u‖ ^ 2] at h2
  have h3 : ∑ l, ⟪(R.walk z R.T).K (fst₀ ((R.walk z R.T).P (ten u (unit l)))), (R.walk z R.T).K (fst₀ ((R.walk z R.T).P (ten u (unit l)) - (R.walk z (R.T + 1)).P (ten u (unit l))))⟫ ≤ R.h * ‖u‖ ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (rows_small R.h_pos (R.walk_inv z le_rfl).pP (R.done z).2.1 u)
    rw [R.end_P z (Nat.lt_succ_self _), sub_zero, real_inner_self_eq_norm_sq, act_ten]
  have h4 : (R.walk z 0).p u = u := rfl
  have h5 : (R.walk z 0).m = 0 := rfl
  rw [h4, h5] at h2
  have h6 : ((R.walk z R.T).m : ℝ) ≤ R.m := by exact_mod_cast (R.count z le_rfl).le
  have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖u‖)
  have h8 := mul_nonneg B0 (sq_nonneg ‖(R.walk z R.T).p u‖)
  rw [cap, ← hB]; push_cast at h2; linarith

theorem err_col (v : Vc d) : ∑ l, R.err z (ten (unit l) v) ≤ R.cap * ‖v‖ ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B, B = (R.c / R.s₀) ^ 2 * (R.h / R.c ^ 2 + 1) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by have := R.h_pos; rw [hB]; positivity
  have h1 (b) : R.err z b = 2 * ∑ i ∈ Finset.range (R.T + 1), ⟪(R.walk z i).K (fst₀ ((R.walk z i).P b)), (R.walk z i).K (fst₀ ((R.walk z i).P b - (R.walk z (i + 1)).P b))⟫ := (R.chain z).error b
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_range_succ]
  have h2 : ∑ i ∈ Finset.range R.T, ∑ l, ⟪(R.walk z i).K (fst₀ ((R.walk z i).P (ten (unit l) v))), (R.walk z i).K (fst₀ ((R.walk z i).P (ten (unit l) v) - (R.walk z (i + 1)).P (ten (unit l) v)))⟫ ≤
      ∑ i ∈ Finset.range R.T, ((B * ‖(R.walk z i).r v‖ ^ 2 - (R.walk z i).m * ‖v‖ ^ 2) - (B * ‖(R.walk z (i + 1)).r v‖ ^ 2 - (R.walk z (i + 1)).m * ‖v‖ ^ 2)) := by
    refine Finset.sum_le_sum fun i hi => ((R.walk_step z (Finset.mem_range.1 hi)).tc v).trans (le_of_eq ?_)
    rw [hB]; ring
  rw [Finset.sum_range_sub' fun i => B * ‖(R.walk z i).r v‖ ^ 2 - (R.walk z i).m * ‖v‖ ^ 2] at h2
  have h3 : ∑ l, ⟪(R.walk z R.T).K (fst₀ ((R.walk z R.T).P (ten (unit l) v))), (R.walk z R.T).K (fst₀ ((R.walk z R.T).P (ten (unit l) v) - (R.walk z (R.T + 1)).P (ten (unit l) v)))⟫ ≤ R.h * ‖v‖ ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) (cols_small R.h_pos (R.walk_inv z le_rfl).rP (R.done z).2.2 v)
    rw [R.end_P z (Nat.lt_succ_self _), sub_zero, real_inner_self_eq_norm_sq, act_ten]
  have h4 : (R.walk z 0).r v = v := rfl
  have h5 : (R.walk z 0).m = 0 := rfl
  rw [h4, h5] at h2
  have h6 : ((R.walk z R.T).m : ℝ) ≤ R.m := by exact_mod_cast (R.count z le_rfl).le
  have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖v‖)
  have h8 := mul_nonneg B0 (sq_nonneg ‖(R.walk z R.T).r v‖)
  rw [cap, ← hB]; push_cast at h2; linarith
end trace

section answers

theorem walk_x (i : ℕ) : (R.walk z i).x = ∑ l ∈ Finset.range i, ((R.walk z (l + 1)).K (z l) - (R.walk z l).K (z l)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases lt_or_ge i R.T with h | h
    · have e : R.walk z (i + 1) = R.tick i (R.walk z i) (z i) := rfl
      rcases R.tick_cases i h (R.walk z i) (z i) with h1 | h1 | h1 <;> rw [e, h1]
      · unfold ask; split_ifs
        · rfl
        · simp
      · unfold col; split_ifs
        · simp
        · rfl
      · unfold row; split_ifs
        · simp
        · rfl
    · rcases eq_or_lt_of_le h with h1 | h1
      · rw [← h1, walk_fin]; rfl
      · rw [R.walk_end z (by omega : R.T < i + 1), R.walk_end z h1]; simp

/-- The complete pair. -/
def whole : Pr n d := (R.walk z (R.T + 1)).x

theorem known_x {i : ℕ} (hi : i ≤ R.T + 1) : (R.walk z i).K (R.whole z) = (R.walk z i).x := by
  rw [whole, R.walk_x z (R.T + 1), R.walk_x z i]; exact (R.chain z).known_part z hi

/-- The exact answers for a given pair of matrices. -/
def reply (x : Pr n d) : ℕ → ℕ → ℝ
  | 0 => 0
  | N + 1 => Function.update (reply x N) N ⟪tilt R.c R.s₀ (R.Q N (reply x N)), x⟫

theorem walk_y {i : ℕ} (hi : i ≤ R.T) : (R.walk z i).y = R.reply (R.whole z) (R.walk z i).j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := ih (by omega)
    have h2 := R.known_x z (by omega : i + 1 ≤ R.T + 1)
    have e : R.walk z (i + 1) = R.tick i (R.walk z i) (z i) := rfl
    rcases R.tick_cases i hi (R.walk z i) (z i) with h1 | h1 | h1 <;> rw [e, h1]
    · obtain ⟨s, hs'⟩ : ∃ s, s = R.walk z i := ⟨_, rfl⟩
      rw [e, h1] at h2
      have I := R.walk_inv z (by omega : i ≤ R.T)
      rw [← hs'] at h h2 I ⊢
      unfold ask at h2 ⊢
      split_ifs at h2 ⊢ with h3
      · change Function.update s.y s.j ⟪tilt R.c R.s₀ (R.Q s.j s.y), _⟫ = Function.update (R.reply (R.whole z) s.j) s.j ⟪tilt R.c R.s₀ (R.Q s.j (R.reply (R.whole z) s.j)), R.whole z⟫
        rw [← h]
        congr 1
        change (grow s.K (tilt R.c R.s₀ (R.Q s.j s.y))) (R.whole z) = s.shift (grow s.K (tilt R.c R.s₀ (R.Q s.j s.y))) (z i) at h2
        rw [← h2, ← (grow_isP I.kP _).sym, grow_self I.kP]
      · exact h
    · unfold col; split_ifs <;> exact h
    · unfold row; split_ifs <;> exact h

/-- **The answers are the exact answers for the complete pair.** -/
theorem answers : (R.walk z R.T).y = R.reply (R.whole z) R.k := by rw [R.walk_y z le_rfl, (R.done z).1]
end answers

section adapted

theorem walk_past {i : ℕ} {z z' : ℕ → Pr n d} (h : ∀ l < i, z l = z' l) : R.walk z i = R.walk z' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk, walk, ih fun l hl => h l (by omega), h i (by omega)]

theorem tick_meas {α : Type*} [MeasurableSpace α] (i : ℕ) {s : α → St n d} (hs : Measurable s) {z : α → Pr n d} (hz : Measurable z) : Measurable fun a => R.tick i (s a) (z a) := by
  unfold tick
  split_ifs
  · exact ask_meas hs R.Q_meas _ _ _ _ hz
  · exact col_meas hs _ hz
  · exact row_meas hs _ hz
  · exact fin_meas hs hz
  · exact hs

theorem walk_meas {α : Type*} [MeasurableSpace α] {z : α → ℕ → Pr n d} (hz : Measurable z) (i : ℕ) : Measurable fun a => R.walk (z a) i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih => exact R.tick_meas i ih ((measurable_pi_apply i).comp hz)
end adapted
end Setup
end Simulate
#print axioms Simulate.Setup.walk_meas
