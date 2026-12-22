import Positivity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! **Positivity of overlaps.** Tilting by all the small tensor powers of the feature maps makes an
overlap below `-δ` rare, uniformly in the weights, the states and the length of the features. -/

open MeasureTheory ProbabilityTheory Real Matrix Access.Exposure Polynomial
open scoped ENNReal Topology

namespace Access.Gibbs

variable {J : Type} [Fintype J] {T : J → Type} [∀ j, Fintype (T j)] {S : Type}

/-- The tensor powers of the feature maps, up to degree `D`. -/
def tensor (φ : (j : J) → S → T j → ℝ) (D : ℕ) (k : J × Fin D) (σ : S)
    (f : Fin (k.2.1 + 1) → T k.1) : ℝ := ∏ t, φ k.1 σ (f t)

omit [Fintype J] in
lemma ovl_tensor (φ : (j : J) → S → T j → ℝ) (D : ℕ) (k : J × Fin D) (σ τ : S) :
    ovl (tensor φ D) k σ τ = ovl φ k.1 σ τ ^ (k.2.1 + 1) := by
  classical
  unfold ovl tensor
  rw [← Fin.prod_const (k.2.1 + 1) (∑ i, φ k.1 σ i * φ k.1 τ i), Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib.symm

omit [Fintype J] in
lemma tensor_unit {φ : (j : J) → S → T j → ℝ} (hφ : ∀ j σ, ∑ i, φ j σ i ^ 2 = 1) (D : ℕ)
    (k : J × Fin D) (σ : S) : ∑ f, tensor φ D k σ f ^ 2 = 1 := by
  have h := ovl_tensor φ D k σ σ
  rw [ovl_self hφ, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun f _ => sq _

/-- Unit vectors cannot be pairwise at overlap at most `-d` once there are more than `1 + 1 / d`
of them. -/
lemma not_all_apart {ι : Type*} [Fintype ι] {n : ℕ} (v : Fin n → ι → ℝ)
    (hv : ∀ l, ∑ i, v l i ^ 2 = 1) {d : ℝ} (d0 : 0 < d) (hn : 1 < ((n : ℝ) - 1) * d)
    (h : ∀ l l', l ≠ l' → ∑ i, v l i * v l' i ≤ -d) : False := by
  have n0 : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      norm_num at hn
      linarith
    · exact_mod_cast h0
  have sq : 0 ≤ ∑ i, (∑ l, v l i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ i, (∑ l, v l i) ^ 2 = ∑ l, ∑ l', ∑ i, v l i * v l' i := by
    simp_rw [_root_.sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have row : ∀ l, ∑ l', ∑ i, v l i * v l' i ≤ 1 - ((n : ℝ) - 1) * d := fun l => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have h1 : ∑ i, v l i * v l i = 1 := by
      rw [← hv l]
      exact Finset.sum_congr rfl fun i _ => (_root_.sq _).symm
    have h2 := Finset.sum_le_sum (s := Finset.univ.erase l)
      (f := fun l' => ∑ i, v l i * v l' i) (g := fun _ => -d)
      fun l' hl => h l l' (Finset.ne_of_mem_erase hl).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by exact_mod_cast n0), Nat.cast_one] at h2
    rw [h1]
    linarith
  have total := Finset.sum_le_sum (s := Finset.univ) fun l (_ : l ∈ Finset.univ) => row l
  rw [← e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  nlinarith

variable [Fintype S] [Nonempty S] {w : S → ℝ}

/-- The indicator that two states have an overlap at most `-d`. -/
noncomputable def pairs (φ : (j : J) → S → T j → ℝ) (j : J) (d : ℝ) (σ : Fin 2 → S) : ℝ :=
  if ovl φ j (σ 0) (σ 1) ≤ -d then 1 else 0

/-- **Overlaps are nearly nonnegative.** -/
theorem overlaps_nonnegative (J : Type) [Fintype J] (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (D : ℕ) (s0 : ℝ), ∀ s, s0 ≤ s → ∀ (S : Type) [Fintype S] [Nonempty S] (w : S → ℝ),
      (∀ σ, 0 < w σ) → ∀ (T : J → Type) [∀ j, Fintype (T j)] (φ : (j : J) → S → T j → ℝ),
      (∀ j σ, ∑ i, φ j σ i ^ 2 = 1) → ∀ j,
        ∫ x, avg w (tensor φ D) s x (pairs φ j δ) ∂(flat (J × Fin D)) ≤ ε := by
  classical
  -- the levels
  set N : ℕ := ⌈2 / δ⌉₊ + 2 with hN
  have N2 : 2 ≤ N := by omega
  have N0 : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set d : ℕ → ℝ := fun n => δ - δ * ((n : ℝ) - 2) / (2 * N) with hd
  have step : ∀ n, d n - d (n + 1) = δ / (2 * N) := fun n => by
    simp only [hd, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have gap0 : 0 < δ / (2 * N) := div_pos hδ (by positivity)
  have d2 : d 2 = δ := by simp [hd]
  have d_le : ∀ n, 2 ≤ n → d n ≤ δ := fun n hn => by
    have : 0 ≤ δ * ((n : ℝ) - 2) / (2 * N) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
    simp only [hd]
    linarith
  have d_ge : ∀ n, n ≤ N → δ / 2 ≤ d n := fun n hn => by
    have h1 : (n : ℝ) - 2 ≤ N := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith
    have h2 : δ * ((n : ℝ) - 2) / (2 * N) ≤ δ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left h1 hδ.le
      nlinarith
    simp only [hd]
    linarith
  -- polynomial steps
  set ramp : ℕ → ℝ → ℝ := fun n r => max 0 (min 1 ((r + d n) / (δ / (2 * N)))) with hramp
  set η : ℝ := ε ^ (N - 1) / (4 * (N : ℝ) ^ 2) with hη
  have η0 : 0 < η := div_pos (pow_pos hε _) (by positivity)
  have poly : ∀ n, ∃ p : ℝ[X], ∀ r ∈ Set.Icc (-1 : ℝ) 1, |p.eval r - ramp n r| < η := fun n =>
    exists_polynomial_near_of_continuousOn (-1) 1 (ramp n)
      (by simp only [hramp]; fun_prop) η η0
  choose P hP using poly
  set D : ℕ := (Finset.range N).sup fun n => (P n).natDegree with hD
  set total : ℝ := ∑ n ∈ Finset.range N, ∑ p : Fin D, |(P n).coeff (p.1 + 1)| with htotal
  have total0 : 0 ≤ total :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set C : ℝ := 30 * √(Fintype.card (J × Fin D)) + 12 with hC
  have C0 : 0 ≤ C := by positivity
  set B : ℝ := 2 * N * total * C / ε ^ (N - 1) with hB
  have B0 : 0 ≤ B := div_nonneg (by positivity) (pow_pos hε _).le
  refine ⟨D, max 4 (B ^ 2), fun s hs S _ _ w hw T _ φ hφ j => ?_⟩
  have s4 : 4 ≤ s := (le_max_left _ _).trans hs
  have rs : 0 < √s := sqrt_pos.2 (by linarith)
  have Bs : B ≤ √s := by
    have := Real.sqrt_le_sqrt ((le_max_right _ _).trans hs)
    rwa [sqrt_sq B0] at this
  set Φ := tensor φ D with hΦdef
  have hΦ : ∀ k σ, ∑ f, Φ k σ f ^ 2 = 1 := tensor_unit hφ D
  set R : S → S → ℝ := ovl φ j with hR
  have R1 : ∀ σ τ, R σ τ ∈ Set.Icc (-1 : ℝ) 1 := fun σ τ => abs_le.1 (abs_ovl hφ j σ τ)
  have Rsymm : ∀ σ τ, R σ τ = R τ σ := fun σ τ =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- the three facts about the polynomial
  have above : ∀ n r, r ∈ Set.Icc (-1 : ℝ) 1 →
      (if r ≤ -d (n + 1) then (0 : ℝ) else 1) ≤ (P n).eval r + η := by
    intro n r hr
    have h := abs_lt.1 (hP n r hr)
    have r0 : 0 ≤ ramp n r := le_max_left _ _
    split_ifs with h1
    · linarith [h.1]
    · have h2 : ramp n r = 1 := by
        have h3 : 1 ≤ (r + d n) / (δ / (2 * N)) := by
          rw [le_div_iff₀ gap0, one_mul, ← step n]
          linarith [not_le.1 h1]
        simp only [hramp, min_eq_left h3, max_eq_right zero_le_one]
      linarith [h.1]
  have low : ∀ n r, r ∈ Set.Icc (-1 : ℝ) 1 → r ≤ -d n → (P n).eval r ≤ η := by
    intro n r hr h1
    have h := abs_lt.1 (hP n r hr)
    have h2 : ramp n r = 0 := by
      have h3 : (r + d n) / (δ / (2 * N)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) gap0.le
      simp only [hramp, max_eq_left ((min_le_right _ _).trans h3)]
    linarith [h.2]
  have below : ∀ n r, r ∈ Set.Icc (-1 : ℝ) 1 →
      (P n).eval r ≤ (if r ≤ -d n then (0 : ℝ) else 1) + η := by
    intro n r hr
    have h := abs_lt.1 (hP n r hr)
    split_ifs with h1
    · linarith [low n r hr h1]
    · have : ramp n r ≤ 1 := max_le zero_le_one (min_le_left _ _)
      linarith [h.2]
  -- the events
  set ind : (n : ℕ) → (Fin n → S) → ℝ := fun n σ =>
    if ∀ l l', l ≠ l' → R (σ l) (σ l') ≤ -d n then 1 else 0 with hind
  have ind01 : ∀ n σ, 0 ≤ ind n σ ∧ ind n σ ≤ 1 := fun n σ => by
    simp only [hind]
    split_ifs <;> norm_num
  have ind_abs : ∀ n σ, |ind n σ| ≤ 1 := fun n σ => by
    rw [abs_of_nonneg (ind01 n σ).1]
    exact (ind01 n σ).2
  set a : ℕ → (J × Fin D → ℝ) → ℝ := fun n x => avg w Φ s x (ind n) with ha
  -- integrability over the field
  have ig : ∀ (x : J × Fin D → ℝ) {n : ℕ} (F : (((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)) → ℝ)
      → (Fin n → S) → ℝ) (B : ℝ), (∀ σ, Continuous fun g => F g σ) → (∀ g σ, |F g σ| ≤ B) →
      Integrable (fun g => rep w (tilt Φ s x g) (F g))
        (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := fun x n F B c b =>
    field_integrable (rep_slice hw s x c) (B := B) fun g => abs_rep_le _ hw (b g)
  have a_nonneg : ∀ n x, 0 ≤ a n x := fun n x =>
    integral_nonneg fun g => by
      have := rep_mono (tilt Φ s x g) hw (f := fun _ => (0 : ℝ)) (g := ind n)
        fun σ => (ind01 n σ).1
      rwa [rep_const _ hw] at this
  have a_le : ∀ n x, a n x ≤ 1 := fun n x => by
    have h := integral_mono (ig x (fun _ => ind n) 1 (fun _ => continuous_const) fun _ => ind_abs n)
      (integrable_const (1 : ℝ)) fun g =>
        (rep_mono (tilt Φ s x g) hw (f := ind n) (g := fun _ => (1 : ℝ))
          fun σ => (ind01 n σ).2).trans_eq (rep_const _ hw 1)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  have a_pairs : ∀ x, avg w Φ s x (pairs φ j δ) = a 2 x := fun x => by
    refine congrArg (avg w Φ s x) (funext fun σ => ?_)
    simp only [hind, pairs, ← hR, d2]
    refine if_congr ⟨fun h l l' hl => ?_, fun h => h 0 1 (by decide)⟩ rfl rfl
    fin_cases l <;> fin_cases l'
    · exact absurd rfl hl
    · exact h
    · simpa only [Fin.mk_one, Fin.zero_eta, Rsymm (σ 1)] using h
    · exact absurd rfl hl
  have a_last : ∀ x, a N x = 0 := fun x => by
    have z : ind N = fun _ => 0 := by
      funext σ
      simp only [hind]
      refine if_neg fun h => ?_
      have hn : 1 < ((N : ℝ) - 1) * (δ / 2) := by
        have h1 := Nat.le_ceil (2 / δ)
        have h2 : 2 / δ + 1 ≤ (N : ℝ) - 1 := by
          rw [hN]
          push_cast
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ δ / 2 by linarith)
        have h4 : (2 / δ + 1) * (δ / 2) = 1 + δ / 2 := by field_simp
        linarith
      refine not_all_apart (fun l => φ j (σ l)) (fun l => hφ j (σ l)) (by linarith : 0 < δ / 2) hn
        fun l l' hl => ?_
      have h1 := h l l' hl
      have h2 := d_ge N le_rfl
      change R (σ l) (σ l') ≤ -(δ / 2)
      linarith
    simp only [ha, z, avg, rep_const _ hw, integral_const, smul_zero]
  -- one more state
  set G : ℕ → (J × Fin D → ℝ) → ℝ := fun n x =>
    ∑ l : Fin n, ∑ p : Fin D, |(P n).coeff (p.1 + 1)| * |gap w Φ s x (j, p) l (ind n)| with hG
  have expand : ∀ n ∈ Finset.range N, ∀ r : ℝ,
      (P n).eval r = (P n).coeff 0 + ∑ p : Fin D, (P n).coeff (p.1 + 1) * r ^ (p.1 + 1) := by
    intro n hn r
    have h : (P n).natDegree < D + 1 := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun n => (P n).natDegree) hn)
    rw [eval_eq_sum_range' h, Finset.sum_range_succ', pow_zero, mul_one, add_comm,
      ← Fin.sum_univ_eq_sum_range fun i => (P n).coeff (i + 1) * r ^ (i + 1)]
  have grow : ∀ n, 2 ≤ n → n < N → ∀ x, a n x * a 2 x - (2 * n * η + G n x) ≤ a (n + 1) x := by
    intro n n2 nN x
    have mem : n ∈ Finset.range N := Finset.mem_range.2 nN
    set nx : (((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)) → ℝ) → S → ℝ := fun g τ =>
      ev w (tilt Φ s x g) (fun υ => (P n).eval (R τ υ)) with hnx
    have cnx : ∀ τ, Continuous fun g => nx g τ := fun τ =>
      ev_slice hw s x fun _ => continuous_const
    have bP : ∀ σ τ, |(P n).eval (R σ τ)| ≤ 1 + η := fun σ τ => by
      have h1 := below n _ (R1 σ τ)
      have h2 := abs_lt.1 (hP n _ (R1 σ τ))
      have h3 : 0 ≤ ramp n (R σ τ) := le_max_left _ _
      refine abs_le.2 ⟨by linarith [h2.1], h1.trans ?_⟩
      split_ifs <;> linarith
    have bnx : ∀ g τ, |nx g τ| ≤ 1 + η := fun g τ => abs_ev_le _ hw fun υ => bP τ υ
    have i_n : Integrable (fun g => rep w (tilt Φ s x g) (ind n))
        (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
      ig x (fun _ => ind n) 1 (fun _ => continuous_const) fun _ => ind_abs n
    have i_nx : ∀ l : Fin n, Integrable (fun g => rep w (tilt Φ s x g)
        (fun σ => ind n σ * nx g (σ l))) (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
      fun l => ig x (fun g σ => ind n σ * nx g (σ l)) (1 + η)
        (fun σ => continuous_const.mul (cnx (σ l))) fun g σ => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (ind_abs n σ)).trans (bnx g _)
    -- the event for one more state
    have pointwise : ∀ g, rep w (tilt Φ s x g) (ind n) -
        ∑ l : Fin n, (rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l)) +
          η * rep w (tilt Φ s x g) (ind n)) ≤ rep w (tilt Φ s x g) (ind (n + 1)) := by
      intro g
      rw [rep_cons (tilt Φ s x g) (ind (n + 1))]
      have e : rep w (tilt Φ s x g) (ind n) -
          ∑ l : Fin n, (rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l)) +
            η * rep w (tilt Φ s x g) (ind n)) =
          rep w (tilt Φ s x g) (fun σ => ind n σ -
            ∑ l : Fin n, (ind n σ * nx g (σ l) + η * ind n σ)) := by
        rw [rep_sub, rep_sum]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [rep_add, rep_const_mul])
      rw [e]
      refine rep_mono _ hw fun σ => ?_
      set bad : Fin n → S → ℝ := fun l τ => if R (σ l) τ ≤ -d (n + 1) then 0 else 1 with hbad
      have h1 : ∀ τ, ind n σ - ∑ l, ind n σ * bad l τ ≤ ind (n + 1) (Fin.cons τ σ) := by
        intro τ
        have s0 : 0 ≤ ∑ l, ind n σ * bad l τ := Finset.sum_nonneg fun l _ =>
          mul_nonneg (ind01 n σ).1 (by simp only [hbad]; split_ifs <;> norm_num)
        by_cases h0 : ∀ l l', l ≠ l' → R (σ l) (σ l') ≤ -d n
        swap
        · have z : ind n σ = 0 := by simp only [hind, if_neg h0]
          rw [z]
          simp only [zero_mul, Finset.sum_const_zero, sub_zero]
          exact (ind01 _ _).1
        have o : ind n σ = 1 := by simp only [hind, if_pos h0]
        by_cases h2 : ∀ l, R (σ l) τ ≤ -d (n + 1)
        swap
        · obtain ⟨l, hl⟩ := not_forall.1 h2
          have h3 : 1 ≤ ∑ l, ind n σ * bad l τ := by
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum
              (f := fun l => ind n σ * bad l τ) (fun l _ => mul_nonneg (ind01 n σ).1
              (by simp only [hbad]; split_ifs <;> norm_num)) (Finset.mem_univ l))
            simp only [o, hbad, if_neg hl, mul_one]
          rw [o] at h3 ⊢
          linarith [(ind01 (n + 1) (Fin.cons τ σ)).1]
        have one : ind (n + 1) (Fin.cons τ σ) = 1 := by
          simp only [hind]
          refine if_pos fun l l' hl => ?_
          induction l using Fin.cases with
          | zero =>
            induction l' using Fin.cases with
            | zero => exact absurd rfl hl
            | succ l' =>
              rw [Fin.cons_zero, Fin.cons_succ, Rsymm]
              exact h2 l'
          | succ l =>
            induction l' using Fin.cases with
            | zero =>
              rw [Fin.cons_zero, Fin.cons_succ]
              exact h2 l
            | succ l' =>
              rw [Fin.cons_succ, Fin.cons_succ]
              refine (h0 l l' fun h => hl (by rw [h])).trans ?_
              have := step n
              linarith
        rw [one, o]
        rw [o] at s0
        linarith
      have h3 := ev_mono (tilt Φ s x g) hw h1
      rw [ev_sub, ev_const _ hw, ev_sum] at h3
      refine le_trans ?_ h3
      refine sub_le_sub_left (Finset.sum_le_sum fun l _ => ?_) _
      rw [ev_const_mul]
      have h4 : ev w (tilt Φ s x g) (bad l) ≤ nx g (σ l) + η := by
        have h5 := ev_mono (tilt Φ s x g) hw (f := bad l)
          (g := fun υ => (P n).eval (R (σ l) υ) + η) fun υ => above n _ (R1 _ _)
        rwa [ev_add, ev_const _ hw] at h5
      have h6 := mul_le_mul_of_nonneg_left h4 (ind01 n σ).1
      linarith
    have first : a n x - ∑ l : Fin n, ((∫ g, rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l))
        ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) + η * a n x) ≤ a (n + 1) x := by
      have il : ∀ l : Fin n, Integrable (fun g => rep w (tilt Φ s x g)
          (fun σ => ind n σ * nx g (σ l)) + η * rep w (tilt Φ s x g) (ind n))
          (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
        fun l => (i_nx l).add (i_n.const_mul η)
      have h := integral_mono (i_n.sub (integrable_finsetSum _ fun l _ => il l))
        (ig x (fun _ => ind (n + 1)) 1 (fun _ => continuous_const) fun _ => ind_abs _) pointwise
      rw [integral_sub' i_n (integrable_finsetSum _ fun l _ => il l),
        integral_finsetSum _ fun l _ => il l] at h
      have e : ∀ l : Fin n, ∫ g, (rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l)) +
          η * rep w (tilt Φ s x g) (ind n))
          ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) =
          (∫ g, rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l))
            ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) + η * a n x := fun l => by
        rw [integral_add (i_nx l) (i_n.const_mul η), integral_const_mul]
        rfl
      simp only [e] at h
      exact h
    -- the identity for the polynomial
    have each : ∀ l : Fin n, (∫ g, rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l))
        ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) ≤
        a n x * (1 - a 2 x) / n + η * a n x +
          ∑ p : Fin D, |(P n).coeff (p.1 + 1)| * |gap w Φ s x (j, p) l (ind n)| := by
      intro l
      have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      set c : Fin D → ℝ := fun p => (P n).coeff (p.1 + 1) with hc
      set c0 := (P n).coeff 0 with hc0
      have Rp : ∀ (p : Fin D) σ τ, ovl Φ (j, p) σ τ = R σ τ ^ (p.1 + 1) := fun p σ τ =>
        ovl_tensor φ D (j, p) σ τ
      have nx_eq : ∀ g τ, nx g τ = c0 + ∑ p, c p * next w Φ s x g (j, p) τ := fun g τ => by
        simp only [hnx, expand n mem]
        rw [ev_add, ev_const _ hw, ev_sum]
        refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
        rw [ev_const_mul]
        unfold next
        exact congrArg _ (congrArg _ (funext fun υ => (Rp p τ υ).symm))
      set E : (Fin n → S) → Fin n → ℝ := fun σ l' => (P n).eval (R (σ l) (σ l')) with hE
      set Y : ℝ := ∫ g, rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l))
        ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) with hY
      set Z : ℝ := ∫ g, ev w (tilt Φ s x g) (nx g)
        ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) with hZ
      set W : Fin n → ℝ := fun l' => avg w Φ s x (fun σ => ind n σ * E σ l') with hW
      have i_next : ∀ p : Fin D, Integrable (fun g => rep w (tilt Φ s x g)
          (fun σ => ind n σ * next w Φ s x g (j, p) (σ l)))
          (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := fun p =>
        ig x (fun g σ => ind n σ * next w Φ s x g (j, p) (σ l)) 1
          (fun σ => continuous_const.mul (next_slice hw s x (j, p) (σ l))) fun g σ => by
            rw [abs_mul]
            exact mul_le_one₀ (ind_abs n σ) (abs_nonneg _) (abs_next hw hΦ _ _ _ _ _)
      have i_ev : ∀ p : Fin D, Integrable (fun g => ev w (tilt Φ s x g) (next w Φ s x g (j, p)))
          (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := fun p =>
        field_integrable (ev_slice hw s x fun τ => next_slice hw s x (j, p) τ) (B := 1)
          fun g => abs_ev_le _ hw fun τ => abs_next hw hΦ _ _ _ _ _
      have i_ovl : ∀ (p : Fin D) (l' : Fin n), Integrable (fun g => rep w (tilt Φ s x g)
          (fun σ => ind n σ * ovl Φ (j, p) (σ l) (σ l')))
          (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := fun p l' =>
        ig x (fun _ σ => ind n σ * ovl Φ (j, p) (σ l) (σ l')) 1 (fun _ => continuous_const)
          fun _ σ => by
            rw [abs_mul]
            exact mul_le_one₀ (ind_abs n σ) (abs_nonneg _) (abs_ovl hΦ _ _ _)
      -- the three terms expanded in the powers
      have Ye : Y = c0 * a n x + ∑ p, c p * ∫ g, rep w (tilt Φ s x g)
          (fun σ => ind n σ * next w Φ s x g (j, p) (σ l))
          ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := by
        have pt : ∀ g, rep w (tilt Φ s x g) (fun σ => ind n σ * nx g (σ l)) =
            c0 * rep w (tilt Φ s x g) (ind n) + ∑ p, c p * rep w (tilt Φ s x g)
              (fun σ => ind n σ * next w Φ s x g (j, p) (σ l)) := fun g => by
          have e : (fun σ => ind n σ * nx g (σ l)) = fun σ => c0 * ind n σ +
              ∑ p, c p * (ind n σ * next w Φ s x g (j, p) (σ l)) := by
            funext σ
            rw [nx_eq, mul_add, Finset.mul_sum, mul_comm c0]
            exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
          rw [e, rep_add, rep_const_mul, rep_sum]
          exact congrArg _ (Finset.sum_congr rfl fun p _ => rep_const_mul _ _ _)
        rw [hY]
        simp only [pt]
        have i3 : ∀ p ∈ Finset.univ, Integrable (fun g => c p * rep w (tilt Φ s x g)
            (fun σ => ind n σ * next w Φ s x g (j, p) (σ l)))
            (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := fun p _ => (i_next p).const_mul _
        rw [integral_add (i_n.const_mul _) (integrable_finsetSum _ i3), integral_const_mul,
          integral_finsetSum _ i3]
        refine congrArg₂ _ rfl (Finset.sum_congr rfl fun p _ => integral_const_mul _ _)
      have Ze : Z = c0 + ∑ p, c p * ∫ g, ev w (tilt Φ s x g) (next w Φ s x g (j, p))
          ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := by
        have pt : ∀ g, ev w (tilt Φ s x g) (nx g) =
            c0 + ∑ p, c p * ev w (tilt Φ s x g) (next w Φ s x g (j, p)) := fun g => by
          have e : nx g = fun τ => c0 + ∑ p, c p * next w Φ s x g (j, p) τ := funext (nx_eq g)
          rw [e, ev_add, ev_const _ hw, ev_sum]
          exact congrArg _ (Finset.sum_congr rfl fun p _ => ev_const_mul _ _ _)
        rw [hZ]
        simp only [pt]
        have i3 : ∀ p ∈ Finset.univ, Integrable (fun g => c p *
            ev w (tilt Φ s x g) (next w Φ s x g (j, p)))
            (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := fun p _ => (i_ev p).const_mul _
        rw [integral_add (integrable_const _) (integrable_finsetSum _ i3), integral_const,
          probReal_univ, one_smul, integral_finsetSum _ i3]
        exact congrArg _ (Finset.sum_congr rfl fun p _ => integral_const_mul _ _)
      have We : ∀ l', W l' = c0 * a n x + ∑ p, c p *
          avg w Φ s x (fun σ => ind n σ * ovl Φ (j, p) (σ l) (σ l')) := fun l' => by
        have pt : ∀ g, rep w (tilt Φ s x g) (fun σ => ind n σ * E σ l') =
            c0 * rep w (tilt Φ s x g) (ind n) + ∑ p, c p * rep w (tilt Φ s x g)
              (fun σ => ind n σ * ovl Φ (j, p) (σ l) (σ l')) := fun g => by
          have e : (fun σ => ind n σ * E σ l') = fun σ => c0 * ind n σ +
              ∑ p, c p * (ind n σ * ovl Φ (j, p) (σ l) (σ l')) := by
            funext σ
            simp only [hE, expand n mem, Rp]
            rw [mul_add, Finset.mul_sum, mul_comm ((P n).coeff 0)]
            exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
          rw [e, rep_add, rep_const_mul, rep_sum]
          exact congrArg _ (Finset.sum_congr rfl fun p _ => rep_const_mul _ _ _)
        rw [hW]
        simp only [avg, pt]
        have i3 : ∀ p ∈ Finset.univ, Integrable (fun g => c p * rep w (tilt Φ s x g)
            (fun σ => ind n σ * ovl Φ (j, p) (σ l) (σ l')))
            (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
          fun p _ => (i_ovl p l').const_mul _
        rw [integral_add (i_n.const_mul _) (integrable_finsetSum _ i3), integral_const_mul,
          integral_finsetSum _ i3]
        refine congrArg₂ _ rfl (Finset.sum_congr rfl fun p _ => integral_const_mul _ _)
      have gg : (n : ℝ) * Y = a n x * Z + (∑ l' ∈ Finset.univ.erase l, W l') +
          ∑ p, c p * gap w Φ s x (j, p) l (ind n) := by
        have g1 : ∀ p : Fin D, (n : ℝ) * (∫ g, rep w (tilt Φ s x g)
              (fun σ => ind n σ * next w Φ s x g (j, p) (σ l))
              ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) =
            a n x * (∫ g, ev w (tilt Φ s x g) (next w Φ s x g (j, p))
              ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) +
            (∑ l' ∈ Finset.univ.erase l,
              avg w Φ s x (fun σ => ind n σ * ovl Φ (j, p) (σ l) (σ l'))) +
            gap w Φ s x (j, p) l (ind n) := fun p => by
          unfold gap
          simp only [ha]
          ring
        have card : ((Finset.univ.erase l).card : ℝ) = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [Ye, Ze, Finset.sum_congr rfl fun l' _ => We l', Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, card, Finset.sum_comm, mul_add, Finset.mul_sum]
        have h : ∑ p, (n : ℝ) * (c p * ∫ g, rep w (tilt Φ s x g)
              (fun σ => ind n σ * next w Φ s x g (j, p) (σ l))
              ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) =
            a n x * (∑ p, c p * ∫ g, ev w (tilt Φ s x g) (next w Φ s x g (j, p))
              ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1)))) +
            (∑ p, ∑ l' ∈ Finset.univ.erase l, c p *
              avg w Φ s x (fun σ => ind n σ * ovl Φ (j, p) (σ l) (σ l'))) +
            ∑ p, c p * gap w Φ s x (j, p) l (ind n) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_left_comm, g1, ← Finset.mul_sum]
          ring
        rw [h]
        ring
      have Wle : ∀ l' ∈ Finset.univ.erase l, W l' ≤ η * a n x := by
        intro l' hl
        have ne : l ≠ l' := (Finset.ne_of_mem_erase hl).symm
        have i1 : Integrable (fun g => rep w (tilt Φ s x g) (fun σ => ind n σ * E σ l'))
            (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
          ig x (fun _ σ => ind n σ * E σ l') (1 + η) (fun _ => continuous_const) fun _ σ => by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (ind_abs n σ)).trans (bP _ _)
        have h := integral_mono i1 (i_n.const_mul η) fun g => by
          rw [← rep_const_mul]
          refine rep_mono _ hw fun σ => ?_
          by_cases h0 : ∀ l l', l ≠ l' → R (σ l) (σ l') ≤ -d n
          · have o : ind n σ = 1 := by simp only [hind, if_pos h0]
            rw [o, one_mul, mul_one]
            exact low n _ (R1 _ _) (h0 l l' ne)
          · have z : ind n σ = 0 := by simp only [hind, if_neg h0]
            rw [z, zero_mul, mul_zero]
        rw [integral_const_mul] at h
        exact h
      have Zle : Z ≤ 1 - a 2 x + η := by
        have i1 : Integrable (fun g => ev w (tilt Φ s x g) (nx g))
            (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
          field_integrable (ev_slice hw s x cnx) (B := 1 + η)
            fun g => abs_ev_le _ hw fun τ => bnx g τ
        have i2 : Integrable (fun g => rep w (tilt Φ s x g) (ind 2))
            (gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) :=
          ig x (fun _ => ind 2) 1 (fun _ => continuous_const) fun _ => ind_abs 2
        have pt : ∀ g, ev w (tilt Φ s x g) (nx g) ≤ 1 + η - rep w (tilt Φ s x g) (ind 2) := by
          intro g
          have two : rep w (tilt Φ s x g) (ind 2) = ev w (tilt Φ s x g) (fun τ =>
              ev w (tilt Φ s x g) (fun υ => if R τ υ ≤ -δ then 1 else 0)) := by
            have e : ind 2 = fun σ => (fun τ υ => if R τ υ ≤ -δ then (1 : ℝ) else 0) (σ 0) (σ 1) := by
              funext σ
              simp only [hind, d2]
              refine if_congr ⟨fun h => h 0 1 (by decide), fun h l l' hl => ?_⟩ rfl rfl
              fin_cases l <;> fin_cases l'
              · exact absurd rfl hl
              · exact h
              · simpa only [Fin.mk_one, Fin.zero_eta, Rsymm (σ 1)] using h
              · exact absurd rfl hl
            rw [e, rep_cons, rep_cons]
            unfold rep
            simp only [Finset.univ_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
              Finset.sum_singleton, Fin.cons_zero, Fin.cons_one]
            unfold ev
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
          have h1 : ∀ τ, nx g τ ≤ 1 + η -
              ev w (tilt Φ s x g) (fun υ => if R τ υ ≤ -δ then 1 else 0) := by
            intro τ
            have h2 := ev_mono (tilt Φ s x g) hw (f := fun υ => (P n).eval (R τ υ))
              (g := fun υ => (1 + η) - (if R τ υ ≤ -δ then 1 else 0)) fun υ => by
                have h3 := below n _ (R1 τ υ)
                by_cases h4 : R τ υ ≤ -δ
                · have h5 : R τ υ ≤ -d n := h4.trans (neg_le_neg (d_le n n2))
                  rw [if_pos h5] at h3
                  rw [if_pos h4]
                  linarith
                · rw [if_neg h4]
                  split_ifs at h3 <;> linarith
            rwa [ev_sub, ev_const _ hw] at h2
          have h6 := ev_mono (tilt Φ s x g) hw h1
          rw [ev_sub, ev_const _ hw, ← two] at h6
          exact h6
        have h := integral_mono i1 ((integrable_const (1 + η)).sub i2) pt
        rw [integral_sub' (integrable_const _) i2, integral_const, probReal_univ, one_smul] at h
        have e : a 2 x = ∫ g, rep w (tilt Φ s x g) (ind 2)
            ∂(gv ((k : J × Fin D) × (Fin (k.2.1 + 1) → T k.1))) := rfl
        rw [← hZ, ← e] at h
        linarith
      -- collect
      have s1 : ∑ l' ∈ Finset.univ.erase l, W l' ≤ (n - 1) * (η * a n x) := by
        refine (Finset.sum_le_sum Wle).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ l),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have s2 : ∑ p, c p * gap w Φ s x (j, p) l (ind n) ≤
          ∑ p, |c p| * |gap w Φ s x (j, p) l (ind n)| :=
        Finset.sum_le_sum fun p _ => (le_abs_self _).trans (abs_mul _ _).le
      have s3 := mul_le_mul_of_nonneg_left Zle (a_nonneg n x)
      set Q : ℝ := ∑ p, |c p| * |gap w Φ s x (j, p) l (ind n)| with hQ
      have Q0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have key : (n : ℝ) * Y ≤ a n x * (1 - a 2 x) + n * (η * a n x) + Q := by
        rw [gg]
        linarith
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have e : a n x * (1 - a 2 x) / n + η * a n x + Q =
          (a n x * (1 - a 2 x) + n * (η * a n x) + n * Q) / n := by
        rw [eq_div_iff n0.ne', add_mul, add_mul, div_mul_cancel₀ _ n0.ne']
        ring
      rw [e, le_div_iff₀ n0, mul_comm]
      have := le_mul_of_one_le_left Q0 n1
      linarith
    have sum := Finset.sum_le_sum (s := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
      add_le_add (each l) (le_refl (η * a n x))
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have e : ∑ l : Fin n, (a n x * (1 - a 2 x) / n + η * a n x +
          (∑ p : Fin D, |(P n).coeff (p.1 + 1)| * |gap w Φ s x (j, p) l (ind n)|) + η * a n x) =
        a n x * (1 - a 2 x) + 2 * n * η * a n x + G n x := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hG]
      rw [mul_div_cancel₀ _ n0.ne']
      ring
    rw [e] at sum
    have h1 : 2 * (n : ℝ) * η * a n x ≤ 2 * n * η :=
      mul_le_of_le_one_right (by positivity) (a_le n x)
    linarith [first]
  -- induction on the number of states
  have induct : ∀ n, 2 ≤ n → n ≤ N → ∀ x,
      a 2 x ^ (n - 1) - ∑ m ∈ Finset.Ico 2 n, (2 * m * η + G m x) ≤ a n x := by
    intro n n2
    induction n, n2 using Nat.le_induction with
    | base =>
      intro _ x
      simp
    | succ n n2 ih =>
      intro nN x
      have h1 := ih (by omega) x
      have h2 := grow n n2 (by omega) x
      have e0 : 0 ≤ ∑ m ∈ Finset.Ico 2 n, (2 * (m : ℝ) * η + G m x) :=
        Finset.sum_nonneg fun m _ => add_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h3 := mul_le_mul_of_nonneg_right h1 (a_nonneg 2 x)
      have h4 := mul_le_of_le_one_right e0 (a_le 2 x)
      have e : a 2 x ^ (n + 1 - 1) = a 2 x ^ (n - 1) * a 2 x := by
        rw [← pow_succ]
        congr 1
        omega
      rw [Finset.sum_Ico_succ_top n2, e]
      nlinarith
  -- integrate over the strengths
  have a_cont : ∀ n, Continuous (a n) := fun n =>
    field_cont (rep_cont hw s fun _ => continuous_const) (B := 1)
      fun x g => abs_rep_le _ hw (ind_abs n)
  have ia : ∀ {F : (J × Fin D → ℝ) → ℝ} {B : ℝ}, Continuous F → (∀ x, |F x| ≤ B) →
      Integrable F (flat (J × Fin D)) := fun c b =>
    Integrable.of_bound c.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact b x)
  have gi : ∀ n (p : Fin D) (l : Fin n), Integrable (fun x => |gap w Φ s x (j, p) l (ind n)|)
      (flat (J × Fin D)) := fun n p l =>
    ia (gap_cont hw hΦ s (j, p) l (ind_abs n)).abs (B := n + 1 + n) fun x => by
      rw [abs_abs]
      exact gap_bound hw hΦ s x (j, p) l (ind_abs n)
  have Gi : ∀ n, Integrable (G n) (flat (J × Fin D)) := fun n =>
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun p _ => (gi n p l).const_mul _
  have G_total : ∀ n, n ∈ Finset.range N → ∫ x, G n x ∂(flat (J × Fin D)) ≤
      N * (∑ p : Fin D, |(P n).coeff (p.1 + 1)|) * (C / √s) := by
    intro n hn
    have nN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn).le
    have h : ∫ x, G n x ∂(flat (J × Fin D)) ≤
        ∑ _l : Fin n, ∑ p : Fin D, |(P n).coeff (p.1 + 1)| * (C / √s) := by
      simp only [hG]
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun p _ => (gi n p l).const_mul _]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [integral_finsetSum _ fun p _ => (gi n p l).const_mul _]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gap_mean hw hΦ s4 (j, p) l (ind_abs n)) (abs_nonneg _)
    refine h.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nN
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (div_nonneg C0 rs.le)
  have final : ∫ x, a 2 x ^ (N - 1) ∂(flat (J × Fin D)) ≤ ε ^ (N - 1) := by
    have pt : ∀ x, a 2 x ^ (N - 1) ≤ ∑ m ∈ Finset.Ico 2 N, (2 * m * η + G m x) := fun x => by
      have h := induct N N2 le_rfl x
      rw [a_last] at h
      linarith
    have i1 : Integrable (fun x => a 2 x ^ (N - 1)) (flat (J × Fin D)) :=
      ia ((a_cont 2).pow _) (B := 1) fun x => by
        rw [abs_of_nonneg (pow_nonneg (a_nonneg 2 x) _)]
        exact pow_le_one₀ (a_nonneg 2 x) (a_le 2 x)
    have i2 : ∀ m ∈ Finset.Ico 2 N, Integrable (fun x => 2 * (m : ℝ) * η + G m x)
        (flat (J × Fin D)) := fun m _ => (integrable_const _).add (Gi m)
    have h := integral_mono i1 (integrable_finsetSum _ i2) pt
    rw [integral_finsetSum _ i2] at h
    have h1 : ∀ m ∈ Finset.Ico 2 N, ∫ x, (2 * (m : ℝ) * η + G m x) ∂(flat (J × Fin D)) ≤
        2 * N * η + N * (∑ p : Fin D, |(P m).coeff (p.1 + 1)|) * (C / √s) := by
      intro m hm
      have mN := (Finset.mem_Ico.1 hm).2
      have mN' : (m : ℝ) ≤ N := by exact_mod_cast mN.le
      rw [integral_add (integrable_const _) (Gi m), integral_const, probReal_univ, one_smul]
      exact add_le_add (by nlinarith) (G_total m (Finset.mem_range.2 mN))
    refine h.trans ((Finset.sum_le_sum h1).trans ?_)
    have sub : Finset.Ico 2 N ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.2 (Finset.mem_Ico.1 hm).2
    have h2 : ∑ m ∈ Finset.Ico 2 N, (2 * (N : ℝ) * η +
          N * (∑ p : Fin D, |(P m).coeff (p.1 + 1)|) * (C / √s)) ≤
        N * (2 * N * η) + N * total * (C / √s) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      have hc : ((Finset.Ico 2 N).card : ℝ) ≤ N := by
        have := Finset.card_le_card sub
        rw [Finset.card_range] at this
        exact_mod_cast this
      refine add_le_add ?_ ?_
      · have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ 2 * N * η by positivity)
        linarith
      · rw [← Finset.sum_mul, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ N0.le)
          (div_nonneg C0 rs.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine h2.trans ?_
    have h3 : (N : ℝ) * (2 * N * η) = ε ^ (N - 1) / 2 := by
      rw [hη]
      field_simp
      ring
    have h4 : (N : ℝ) * total * (C / √s) ≤ ε ^ (N - 1) / 2 := by
      have e : 2 * (N : ℝ) * total * C ≤ ε ^ (N - 1) * √s := by
        have h5 := mul_le_mul_of_nonneg_left Bs (pow_pos hε (N - 1)).le
        rw [hB, mul_div_cancel₀ _ (pow_pos hε _).ne'] at h5
        exact h5
      rw [← mul_div_assoc, div_le_div_iff₀ rs (by norm_num)]
      linarith
    linarith
  have jensen := (convexOn_pow (N - 1)).map_integral_le (μ := flat (J × Fin D)) (f := a 2)
    (continuous_pow _).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => a_nonneg 2 x)
    (ia (a_cont 2) (B := 1) fun x => by
      rw [abs_of_nonneg (a_nonneg 2 x)]; exact a_le 2 x)
    (ia ((a_cont 2).pow _) (B := 1) fun x => by
      rw [Function.comp_apply, abs_of_nonneg (pow_nonneg (a_nonneg 2 x) _)]
      exact pow_le_one₀ (a_nonneg 2 x) (a_le 2 x))
  simp only [a_pairs]
  have h := jensen.trans final
  exact (pow_le_pow_iff_left₀ (integral_nonneg fun x => a_nonneg 2 x) hε.le
    (by omega : N - 1 ≠ 0)).1 h

end Access.Gibbs
#print axioms Access.Gibbs.not_all_apart
#print axioms Access.Gibbs.overlaps_nonnegative
