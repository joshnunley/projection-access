import Inv
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Moves.lean.
/-! The invariants hold after a question and after a direction is revealed. -/
open MeasureTheory WithLp Set Filter
open scoped RealInnerProductSpace Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
variable {n d : ℕ} {c s₀ h : ℝ} {s : St n d}

/-- The invariants after a question. -/
theorem ask_inv (I : Inv c s₀ h s) (hh : 0 < h) (hc : 0 < c) (hcs : c ^ 2 + s₀ ^ 2 = 1) (Q : ℕ → (ℕ → ℝ) → Mx n d) (k : ℕ) (z : Pr n d) :
    Inv c s₀ h (ask Q c s₀ h k s z) ∧ Step c s₀ h s (ask Q c s₀ h k s z) := by
  classical
  unfold ask
  split_ifs with h0
  swap
  · exact ⟨I, Step.refl I⟩
  obtain ⟨h1, h2, -⟩ := h0
  obtain ⟨A, hA⟩ : ∃ A, A = Q s.j s.y := ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨g, g1, g2⟩ := grow_norm I.qP A
  have gs : ‖g‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) g1
  obtain ⟨s', hs'⟩ : ∃ s' : St n d, s' = (grow s.K (tilt c s₀ A), grow s.q A, s.p, s.r, s.shift (grow s.K (tilt c s₀ A)) z, s.j + 1, s.m,
      Function.update s.y s.j ⟪tilt c s₀ A, s.shift (grow s.K (tilt c s₀ A)) z⟫) := ⟨_, rfl⟩
  rw [← hs']
  have eK : s'.K = grow s.K (tilt c s₀ A) := by rw [hs']
  have eq : s'.q = grow s.q A := by rw [hs']
  have ep : s'.p = s.p := by rw [hs']
  have er : s'.r = s.r := by rw [hs']
  have em : s'.m = s.m := by rw [hs']
  have ej : s'.j = s.j + 1 := by rw [hs']
  have eP : s'.P = s.P := by simp only [St.P]; rw [ep, er]
  have qup (a) : s'.q (s.q a) = s.q a := by rw [eq, grow_up I.qP]
  have hm : reach c s₀ s ≤ reach c s₀ s' := reach_mono qup fun b hb => by rw [eP]; exact hb
  have q2 : (0:ℝ) ≤ h / c ^ 2 + 1 := by positivity
  refine ⟨⟨by rw [eK]; exact grow_isP I.kP _, by rw [eq]; exact grow_isP I.qP _, by rw [ep]; exact I.pP, by rw [er]; exact I.rP, fun b hb => ?_, fun a => ?_, fun x => ?_, fun u => ?_, fun v => ?_⟩,
    ⟨fun x => by rw [eK, grow_up I.kP], fun b => by rw [eP, I.PP.idem], fun u => ?_, fun v => ?_, ?_⟩⟩
  · rw [eP] at hb; rw [eK]; exact grow_fix I.kP _ (I.known b hb)
  · rw [eq, eK, grow_apply s.q A a, map_add, map_smul, map_sub (tilt c s₀), map_add, map_smul, map_sub, grow_self I.kP, grow_fix I.kP _ (I.seen a), grow_fix I.kP _ (I.seen A)]
  · rw [eK]
    refine grow_mem (fun x => hm (I.inside x)) ?_ x
    have : A = s'.q A := by rw [eq, grow_self I.qP]
    rw [this]; exact reach_tilt c s₀ s' A
  · rw [eq, ep, er]
    simp only [g2]
    rw [Finset.sum_add_distrib]
    have a1 : ∑ l, ‖s.q (ten (s.p u) (s.r (unit l)))‖ ^ 2 ≤ h / c ^ 2 * ‖u‖ ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => I.lower hc hcs _).trans ?_
      rw [← Finset.sum_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (rows_small hh I.pP h1 u) (sq_nonneg c)
    have a2 := sum_right g (s.p u) I.rP
    have a3 : ‖g‖ ^ 2 * ‖s.p u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 := mul_le_mul gs (pow_le_pow_left₀ (norm_nonneg _) (I.pP.norm_le u) 2) (sq_nonneg _) zero_le_one
    linarith
  · rw [eq, ep, er]
    simp only [g2]
    rw [Finset.sum_add_distrib]
    have a1 : ∑ i, ‖s.q (ten (s.p (unit i)) (s.r v))‖ ^ 2 ≤ h / c ^ 2 * ‖v‖ ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => I.lower hc hcs _).trans ?_
      rw [← Finset.sum_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (cols_small hh I.rP h2 v) (sq_nonneg c)
    have a2 := sum_left g (s.r v) I.pP
    have a3 : ‖g‖ ^ 2 * ‖s.r v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := mul_le_mul gs (pow_le_pow_left₀ (norm_nonneg _) (I.rP.norm_le v) 2) (sq_nonneg _) zero_le_one
    linarith
  · rw [eP, ep, em]; simp
  · rw [eP, er, em]; simp
  · have a1 : phi s' ≤ phi s + 1 := by
      unfold phi
      rw [eq, ep, er]
      simp only [g2, Finset.sum_add_distrib]
      linarith [sum_both g I.pP I.rP]
    rw [em, ej]; push_cast; linarith

theorem proj_drop {m : ℕ} {r : Vc m →L[ℝ] Vc m} (hr : IsP r) {z : Vc m} (hz : r z = z) (h1 : ‖z‖ = 1) (v : Vc m) :
    ⟪z, v⟫ ^ 2 = ‖r v‖ ^ 2 - ‖(r - dyad z z) v‖ ^ 2 := by
  rw [(hr.drop hz (Or.inr h1)).norm_sq, hr.norm_sq, sub_apply, dyad_apply, inner_sub_left, real_inner_smul_left]; ring

/-- The invariants after a column direction is revealed. -/
theorem col_inv (I : Inv c s₀ h s) (hh : 0 < h) (hc : 0 < c) (hs : 0 < s₀) (y : Pr n d) : Inv c s₀ h (col h s y) ∧ Step c s₀ h s (col h s y) := by
  classical
  unfold col
  split_ifs with h0
  · exact ⟨I, Step.refl I⟩
  obtain ⟨z, hz⟩ : ∃ z, z = s.zp h := ⟨_, rfl⟩
  have G : Good h (marg fun l i => s.rows i l) s.r z := by
    rcases pick_spec h (marg fun l i => s.rows i l) I.rP with h1 | h1
    · exact absurd h1 h0
    · rw [hz]; exact h1
  obtain ⟨s', hs'⟩ : ∃ s' : St n d, s' = (colK h s, s.q, s.p, s.r - dyad (s.zp h) (s.zp h), s.shift (colK h s) y, s.j, s.m + 1, s.y) := ⟨_, rfl⟩
  rw [← hs']
  have eK : s'.K = colK h s := by rw [hs']
  have eq : s'.q = s.q := by rw [hs']
  have ep : s'.p = s.p := by rw [hs']
  have er : s'.r = s.r - dyad z z := by rw [hs', hz]
  have em : s'.m = s.m + 1 := by rw [hs']
  have ej : s'.j = s.j := by rw [hs']
  have zz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, G.unit, one_pow]
  have rP' : IsP s'.r := by rw [er]; exact I.rP.drop G.fix (Or.inr G.unit)
  have rz : s'.r z = 0 := by rw [er, sub_apply, dyad_apply, G.fix, zz, one_smul, sub_self]
  have rr (v) : s.r (s'.r v) = s'.r v := by rw [er, sub_apply, map_sub, I.rP.idem, dyad_apply, map_smul, G.fix]
  have rr' (v) : s'.r (s.r v) = s'.r v := by
    refine ext_inner_right ℝ fun w => ?_
    rw [rP'.sym, I.rP.sym, rr, rP'.sym]
  have Pd (b) : s'.P b = s.P b - act s.p (dyad z z) b := by
    change act s'.p s'.r b = _; rw [ep, er, act_sub_right]
  have PP' (b) : s'.P (s.P b) = s'.P b := by
    change act s'.p s'.r (act s.p s.r b) = act s'.p s'.r b
    rw [act_act]
    exact act_ext (fun u v => by rw [act_ten, act_ten]; simp only [ContinuousLinearMap.comp_apply, ep, I.pP.idem, rr']) b
  have Pdown (b) : s.P (s'.P b) = s'.P b := by
    change act s.p s.r (act s'.p s'.r b) = act s'.p s'.r b
    rw [act_act]
    exact act_ext (fun u v => by rw [act_ten, act_ten]; simp only [ContinuousLinearMap.comp_apply, ep, I.pP.idem, rr]) b
  have kP' : IsP s'.K := by rw [eK]; exact growAll_isP I.kP _
  have Kup {x} (hx : s.K x = x) : s'.K x = x := by rw [eK]; exact growAll_fix I.kP _ hx
  have Kz (i : Fin n) : s'.K (fst₀ (ten (s.p (unit i)) z)) = fst₀ (ten (s.p (unit i)) z) := by
    have := growAll_self (f := fun i => if hi : i < n then fst₀ (ten (s.p (unit ⟨i, hi⟩)) (s.zp h)) else 0) I.kP i.2
    rw [eK, colK, hz]
    simpa only [i.2, dif_pos, Fin.eta] using this
  have hm : reach c s₀ s ≤ reach c s₀ s' := reach_mono (fun a => by rw [eq, I.qP.idem]) fun b hb => by rw [← PP', hb, map_zero]
  have la : ⟪z, marg (fun l i => s.rows i l) z⟫ = ∑ i, ‖s.K (fst₀ (ten (s.p (unit i)) z))‖ ^ 2 := by
    rw [inner_cols, G.fix]; simp only [real_inner_self_eq_norm_sq]
  have lb : ∑ i, ‖s.K (fst₀ (ten (s.p (unit i)) z))‖ ^ 2 ≤ (c / s₀) ^ 2 * ∑ i, ‖s.q (ten (s.p (unit i)) z)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => I.upper hs hc ?_
    have := I.P_fix (unit i) z
    rwa [G.fix] at this
  have q2 : (0:ℝ) ≤ h / c ^ 2 + 1 := by positivity
  refine ⟨⟨kP', by rw [eq]; exact I.qP, by rw [ep]; exact I.pP, rP', fun b hb => ?_, fun a => by rw [eq]; exact Kup (I.seen a), fun x => ?_, fun u => ?_, fun v => ?_⟩,
    ⟨fun x => Kup (I.kP.idem x), Pdown, fun u => ?_, fun v => ?_, ?_⟩⟩
  · have e1 : b = (b - s.P b) + act s.p (dyad z z) b := by
      have := Pd b
      rw [hb] at this
      rw [← sub_eq_zero.1 this.symm]; abel
    have e2 : s'.K (fst₀ (b - s.P b)) = fst₀ (b - s.P b) := Kup (I.known _ (by rw [map_sub, I.PP.idem, sub_self]))
    have e3 : s'.K (fst₀ (act s.p (dyad z z) b)) = fst₀ (act s.p (dyad z z) b) := by
      rw [act_dyad_right]; simp only [map_sum, map_smul, Kz]
    rw [e1, map_add, map_add, e2, e3]
  · rw [eK]
    refine growAll_mem (fun x => hm (I.inside x)) (fun i => ?_) n x
    split_ifs with hi
    · refine reach_fst c s₀ s' ?_
      rw [← hz, act_ten, rz, ten_zero_right]
    · exact Submodule.zero_mem _
  · rw [eq, ep]
    refine le_trans ?_ (I.capR u)
    let C : Vc d →ₗ[ℝ] Mx n d := { toFun := fun v => s.q (ten (s.p u) v), map_add' := fun v v' => by rw [ten_add_right, map_add], map_smul' := fun a v => by rw [ten_smul_right, map_smul]; rfl }
    have := trace_drop G.fix (Or.inr G.unit) C
    have e : ∑ l, ‖s.q (ten (s.p u) (s.r (unit l)))‖ ^ 2 = ∑ l, ‖s.q (ten (s.p u) (s'.r (unit l)))‖ ^ 2 + ‖s.q (ten (s.p u) z)‖ ^ 2 := by rw [er]; exact this
    rw [e]; linarith [sq_nonneg ‖s.q (ten (s.p u) z)‖]
  · rw [eq, ep]
    have := I.capC (s'.r v)
    simp only [rr] at this
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rP'.norm_le v) 2) q2)
  · rw [ep, em, sub_self, mul_zero, zero_add]
    have e (l : Fin d) : ⟪s.K (fst₀ (s.P (ten u (unit l)))), s.K (fst₀ (s.P (ten u (unit l)) - s'.P (ten u (unit l))))⟫ =
        ⟪z l • s.K (fst₀ (ten (s.p u) (s.r (unit l)))), s.K (fst₀ (ten (s.p u) z))⟫ := by
      have : s.P (ten u (unit l)) - s'.P (ten u (unit l)) = z l • ten (s.p u) z := by
        rw [act_ten, act_ten, ep, er, ← ten_sub_right, sub_apply, sub_sub_cancel, dyad_apply, ten_smul_right, EuclideanSpace.inner_single_right]; simp
      rw [this, map_smul, map_smul, act_ten, real_inner_smul_right, real_inner_smul_left]
    simp only [e]
    rw [← sum_inner]
    have e2 : ∑ l, z l • s.K (fst₀ (ten (s.p u) (s.r (unit l)))) = s.K (fst₀ (ten (s.p u) z)) := by
      conv_rhs => rw [← G.fix, ten_map_right]
      simp only [map_sum, map_smul]
    rw [e2, real_inner_self_eq_norm_sq]
    have e3 : ‖s.K (fst₀ (ten (s.p u) z))‖ ≤ ‖u‖ := by
      refine (I.kP.norm_le _).trans ?_
      rw [fst₀.norm_map, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_ten, G.unit, one_pow, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (I.pP.norm_le u) 2
    have e4 := pow_le_pow_left₀ (norm_nonneg _) e3 2
    push_cast; linarith
  · have e (i : Fin n) : ⟪s.K (fst₀ (s.P (ten (unit i) v))), s.K (fst₀ (s.P (ten (unit i) v) - s'.P (ten (unit i) v)))⟫ =
        ⟪z, v⟫ * ⟪s.K (fst₀ (ten (s.p (unit i)) (s.r v))), s.K (fst₀ (ten (s.p (unit i)) (s.r z)))⟫ := by
      have : s.P (ten (unit i) v) - s'.P (ten (unit i) v) = ⟪z, v⟫ • ten (s.p (unit i)) z := by
        rw [act_ten, act_ten, ep, er, ← ten_sub_right, sub_apply, sub_sub_cancel, dyad_apply, ten_smul_right]
      rw [this, map_smul, map_smul, act_ten, real_inner_smul_right, G.fix]
    simp only [e]
    rw [← Finset.mul_sum, ← inner_cols]
    obtain ⟨M, hM⟩ : ∃ M, M = marg (fun l i => s.rows i l) := ⟨_, rfl⟩
    have b1 : ⟪z, M z⟫ ≤ (c / s₀) ^ 2 * (h / c ^ 2 + 1) := by
      rw [hM, la]
      refine lb.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have := I.capC z
      rwa [G.fix, G.unit, one_pow, mul_one] at this
    have b2 : ⟪v, M z⟫ = ⟪z, M z⟫ * ⟪z, v⟫ + ⟪v, M z - ⟪z, M z⟫ • z⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm z v]; ring
    have b3 : |⟪v, M z - ⟪z, M z⟫ • z⟫| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by rw [hM]; exact G.eigen.le))
    have b4 : |⟪z, v⟫| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans (by rw [G.unit, one_mul])
    have b5 : ⟪z, v⟫ * ⟪v, M z - ⟪z, M z⟫ • z⟫ ≤ ‖v‖ ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, pow_two]; exact mul_le_mul b4 b3 (abs_nonneg _) (norm_nonneg _)
    have b6 := proj_drop I.rP G.fix G.unit v
    rw [← hM, b2, er, ← b6, em]
    have b7 := mul_le_mul_of_nonneg_right b1 (sq_nonneg ⟪z, v⟫)
    push_cast; nlinarith
  · have a1 : phi s = phi s' + ∑ i, ‖s.q (ten (s.p (unit i)) z)‖ ^ 2 := by
      unfold phi
      rw [← Finset.sum_add_distrib, eq, ep, er]
      refine Finset.sum_congr rfl fun i _ => ?_
      let C : Vc d →ₗ[ℝ] Mx n d := { toFun := fun v => s.q (ten (s.p (unit i)) v), map_add' := fun v v' => by rw [ten_add_right, map_add], map_smul' := fun a v => by rw [ten_smul_right, map_smul]; rfl }
      exact trace_drop G.fix (Or.inr G.unit) C
    have a2 : h / 2 / (c / s₀) ^ 2 ≤ ∑ i, ‖s.q (ten (s.p (unit i)) z)‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      have := G.big
      rw [la] at this
      exact this.le.trans lb
    rw [em, ej, a1]; push_cast; linarith

/-- The invariants after a row direction is revealed. -/
theorem row_inv (I : Inv c s₀ h s) (hh : 0 < h) (hc : 0 < c) (hs : 0 < s₀) (y : Pr n d) : Inv c s₀ h (row h s y) ∧ Step c s₀ h s (row h s y) := by
  classical
  unfold row
  split_ifs with h0
  · exact ⟨I, Step.refl I⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.wp h := ⟨_, rfl⟩
  have G : Good h (marg s.rows) s.p w := by
    rcases pick_spec h (marg s.rows) I.pP with h1 | h1
    · exact absurd h1 h0
    · rw [hw]; exact h1
  obtain ⟨s', hs'⟩ : ∃ s' : St n d, s' = (rowK h s, s.q, s.p - dyad (s.wp h) (s.wp h), s.r, s.shift (rowK h s) y, s.j, s.m + 1, s.y) := ⟨_, rfl⟩
  rw [← hs']
  have eK : s'.K = rowK h s := by rw [hs']
  have eq : s'.q = s.q := by rw [hs']
  have ep : s'.p = s.p - dyad w w := by rw [hs', hw]
  have er : s'.r = s.r := by rw [hs']
  have em : s'.m = s.m + 1 := by rw [hs']
  have ej : s'.j = s.j := by rw [hs']
  have zz : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, G.unit, one_pow]
  have pP' : IsP s'.p := by rw [ep]; exact I.pP.drop G.fix (Or.inr G.unit)
  have pz : s'.p w = 0 := by rw [ep, sub_apply, dyad_apply, G.fix, zz, one_smul, sub_self]
  have rr (v) : s.p (s'.p v) = s'.p v := by rw [ep, sub_apply, map_sub, I.pP.idem, dyad_apply, map_smul, G.fix]
  have rr' (v) : s'.p (s.p v) = s'.p v := by
    refine ext_inner_right ℝ fun u => ?_
    rw [pP'.sym, I.pP.sym, rr, pP'.sym]
  have Pd (b) : s'.P b = s.P b - act (dyad w w) s.r b := by
    change act s'.p s'.r b = _; rw [ep, er, act_sub_left]
  have PP' (b) : s'.P (s.P b) = s'.P b := by
    change act s'.p s'.r (act s.p s.r b) = act s'.p s'.r b
    rw [act_act]
    exact act_ext (fun u v => by rw [act_ten, act_ten]; simp only [ContinuousLinearMap.comp_apply, er, I.rP.idem, rr']) b
  have Pdown (b) : s.P (s'.P b) = s'.P b := by
    change act s.p s.r (act s'.p s'.r b) = act s'.p s'.r b
    rw [act_act]
    exact act_ext (fun u v => by rw [act_ten, act_ten]; simp only [ContinuousLinearMap.comp_apply, er, I.rP.idem, rr]) b
  have kP' : IsP s'.K := by rw [eK]; exact growAll_isP I.kP _
  have Kup {x} (hx : s.K x = x) : s'.K x = x := by rw [eK]; exact growAll_fix I.kP _ hx
  have Kz (l : Fin d) : s'.K (fst₀ (ten w (s.r (unit l)))) = fst₀ (ten w (s.r (unit l))) := by
    have := growAll_self (f := fun l => if hl : l < d then fst₀ (ten (s.wp h) (s.r (unit ⟨l, hl⟩))) else 0) I.kP l.2
    rw [eK, rowK, hw]
    simpa only [l.2, dif_pos, Fin.eta] using this
  have hm : reach c s₀ s ≤ reach c s₀ s' := reach_mono (fun a => by rw [eq, I.qP.idem]) fun b hb => by rw [← PP', hb, map_zero]
  have la : ⟪w, marg s.rows w⟫ = ∑ l, ‖s.K (fst₀ (ten w (s.r (unit l))))‖ ^ 2 := by
    rw [inner_rows, G.fix]; simp only [real_inner_self_eq_norm_sq]
  have lb : ∑ l, ‖s.K (fst₀ (ten w (s.r (unit l))))‖ ^ 2 ≤ (c / s₀) ^ 2 * ∑ l, ‖s.q (ten w (s.r (unit l)))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => I.upper hs hc ?_
    have := I.P_fix w (unit l)
    rwa [G.fix] at this
  have q2 : (0:ℝ) ≤ h / c ^ 2 + 1 := by positivity
  refine ⟨⟨kP', by rw [eq]; exact I.qP, pP', by rw [er]; exact I.rP, fun b hb => ?_, fun a => by rw [eq]; exact Kup (I.seen a), fun x => ?_, fun u => ?_, fun v => ?_⟩,
    ⟨fun x => Kup (I.kP.idem x), Pdown, fun u => ?_, fun v => ?_, ?_⟩⟩
  · have e1 : b = (b - s.P b) + act (dyad w w) s.r b := by
      have := Pd b
      rw [hb] at this
      rw [← sub_eq_zero.1 this.symm]; abel
    have e2 : s'.K (fst₀ (b - s.P b)) = fst₀ (b - s.P b) := Kup (I.known _ (by rw [map_sub, I.PP.idem, sub_self]))
    have e3 : s'.K (fst₀ (act (dyad w w) s.r b)) = fst₀ (act (dyad w w) s.r b) := by
      rw [act_dyad_left]; simp only [map_sum, map_smul, Kz]
    rw [e1, map_add, map_add, e2, e3]
  · rw [eK]
    refine growAll_mem (fun x => hm (I.inside x)) (fun i => ?_) d x
    split_ifs with hi
    · refine reach_fst c s₀ s' ?_
      rw [← hw, act_ten, pz, ten_zero_left]
    · exact Submodule.zero_mem _
  · rw [eq, er]
    have := I.capR (s'.p u)
    simp only [rr] at this
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (pP'.norm_le u) 2) q2)
  · rw [eq, er]
    refine le_trans ?_ (I.capC v)
    let C : Vc n →ₗ[ℝ] Mx n d := { toFun := fun u => s.q (ten u (s.r v)), map_add' := fun v v' => by rw [ten_add_left, map_add], map_smul' := fun a v => by rw [ten_smul_left, map_smul]; rfl }
    have := trace_drop G.fix (Or.inr G.unit) C
    have e : ∑ i, ‖s.q (ten (s.p (unit i)) (s.r v))‖ ^ 2 = ∑ i, ‖s.q (ten (s'.p (unit i)) (s.r v))‖ ^ 2 + ‖s.q (ten w (s.r v))‖ ^ 2 := by rw [ep]; exact this
    rw [e]; linarith [sq_nonneg ‖s.q (ten w (s.r v))‖]
  · have e (l : Fin d) : ⟪s.K (fst₀ (s.P (ten u (unit l)))), s.K (fst₀ (s.P (ten u (unit l)) - s'.P (ten u (unit l))))⟫ =
        ⟪w, u⟫ * ⟪s.K (fst₀ (ten (s.p u) (s.r (unit l)))), s.K (fst₀ (ten (s.p w) (s.r (unit l))))⟫ := by
      have : s.P (ten u (unit l)) - s'.P (ten u (unit l)) = ⟪w, u⟫ • ten w (s.r (unit l)) := by
        rw [act_ten, act_ten, ep, er, ← ten_sub_left, sub_apply, sub_sub_cancel, dyad_apply, ten_smul_left]
      rw [this, map_smul, map_smul, act_ten, real_inner_smul_right, G.fix]
    simp only [e]
    rw [← Finset.mul_sum, ← inner_rows]
    obtain ⟨M, hM⟩ : ∃ M, M = marg s.rows := ⟨_, rfl⟩
    have b1 : ⟪w, M w⟫ ≤ (c / s₀) ^ 2 * (h / c ^ 2 + 1) := by
      rw [hM, la]
      refine lb.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have := I.capR w
      rwa [G.fix, G.unit, one_pow, mul_one] at this
    have b2 : ⟪u, M w⟫ = ⟪w, M w⟫ * ⟪w, u⟫ + ⟪u, M w - ⟪w, M w⟫ • w⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm w u]; ring
    have b3 : |⟪u, M w - ⟪w, M w⟫ • w⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by rw [hM]; exact G.eigen.le))
    have b4 : |⟪w, u⟫| ≤ ‖u‖ := (abs_real_inner_le_norm _ _).trans (by rw [G.unit, one_mul])
    have b5 : ⟪w, u⟫ * ⟪u, M w - ⟪w, M w⟫ • w⟫ ≤ ‖u‖ ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, pow_two]; exact mul_le_mul b4 b3 (abs_nonneg _) (norm_nonneg _)
    have b6 := proj_drop I.pP G.fix G.unit u
    rw [← hM, b2, ep, ← b6, em]
    have b7 := mul_le_mul_of_nonneg_right b1 (sq_nonneg ⟪w, u⟫)
    push_cast; nlinarith
  · rw [er, em, sub_self, mul_zero, zero_add]
    have e (i : Fin n) : ⟪s.K (fst₀ (s.P (ten (unit i) v))), s.K (fst₀ (s.P (ten (unit i) v) - s'.P (ten (unit i) v)))⟫ =
        ⟪w i • s.K (fst₀ (ten (s.p (unit i)) (s.r v))), s.K (fst₀ (ten w (s.r v)))⟫ := by
      have : s.P (ten (unit i) v) - s'.P (ten (unit i) v) = w i • ten w (s.r v) := by
        rw [act_ten, act_ten, ep, er, ← ten_sub_left, sub_apply, sub_sub_cancel, dyad_apply, ten_smul_left, EuclideanSpace.inner_single_right]; simp
      rw [this, map_smul, map_smul, act_ten, real_inner_smul_right, real_inner_smul_left]
    simp only [e]
    rw [← sum_inner]
    have e2 : ∑ i, w i • s.K (fst₀ (ten (s.p (unit i)) (s.r v))) = s.K (fst₀ (ten w (s.r v))) := by
      conv_rhs => rw [← G.fix, ten_map_left]
      simp only [map_sum, map_smul]
    rw [e2, real_inner_self_eq_norm_sq]
    have e3 : ‖s.K (fst₀ (ten w (s.r v)))‖ ≤ ‖v‖ := by
      refine (I.kP.norm_le _).trans ?_
      rw [fst₀.norm_map, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_ten, G.unit, one_pow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (I.rP.norm_le v) 2
    have e4 := pow_le_pow_left₀ (norm_nonneg _) e3 2
    push_cast; linarith
  · have a1 : phi s = phi s' + ∑ l, ‖s.q (ten w (s.r (unit l)))‖ ^ 2 := by
      unfold phi
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n)) (f := fun i l => ‖s'.q (ten (s'.p (unit i)) (s'.r (unit l)))‖ ^ 2), ← Finset.sum_add_distrib, eq, ep, er]
      refine Finset.sum_congr rfl fun l _ => ?_
      let C : Vc n →ₗ[ℝ] Mx n d := { toFun := fun u => s.q (ten u (s.r (unit l))), map_add' := fun v v' => by rw [ten_add_left, map_add], map_smul' := fun a v => by rw [ten_smul_left, map_smul]; rfl }
      exact trace_drop G.fix (Or.inr G.unit) C
    have a2 : h / 2 / (c / s₀) ^ 2 ≤ ∑ l, ‖s.q (ten w (s.r (unit l)))‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      have := G.big
      rw [la] at this
      exact this.le.trans lb
    rw [em, ej, a1]; push_cast; linarith

theorem start_inv (hh : 0 < h) : Inv c s₀ h (start : St n d) := by
  have q2 : (0:ℝ) ≤ h / c ^ 2 + 1 := by positivity
  have e : (start : St n d).P = ContinuousLinearMap.id ℝ _ := by
    ext1 b; exact act_ext (fun u v => act_ten _ _ u v) b
  refine ⟨IsP.zero, IsP.zero, IsP.one, IsP.one, fun b hb => ?_, fun a => ?_, fun x => ?_, fun u => ?_, fun v => ?_⟩
  · rw [e] at hb
    have : b = 0 := hb
    rw [this]; simp
  · change (0 : Pr n d) = tilt c s₀ 0; rw [map_zero]
  · exact Submodule.zero_mem _
  · refine le_trans (le_of_eq ?_) (mul_nonneg q2 (sq_nonneg _))
    exact Finset.sum_eq_zero fun i _ => by change ‖(0 : Mx n d)‖ ^ 2 = 0; simp
  · refine le_trans (le_of_eq ?_) (mul_nonneg q2 (sq_nonneg _))
    exact Finset.sum_eq_zero fun i _ => by change ‖(0 : Mx n d)‖ ^ 2 = 0; simp

theorem start_phi : phi (start : St n d) = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => by change ‖(0 : Mx n d)‖ ^ 2 = 0; simp

theorem phi_nonneg (s : St n d) : 0 ≤ phi s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
end Simulate
#print axioms Simulate.phi_nonneg
