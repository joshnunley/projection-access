import Nearby
import Reach

/-! On typical transcripts the algorithm of a plan never normalizes a short vector. -/

-- Copied from the empty-bands companion, commit b8ae4b0, lean/FirmPlan.lean.

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius

namespace Access.Near
open Access.Exposure Simulate

noncomputable section

/-- The length after orthogonalization is the product with the new unit vector. -/
lemma past_length {κ : Type*} [Fintype κ] {k : ℕ} {b : ℕ → κ → ℝ} {x : κ → ℝ}
    (h : ∀ l < k, b l ⬝ᵥ nrm (past k b x) = 0) : x ⬝ᵥ nrm (past k b x) = nm (past k b x) := by
  have h1 : x = past k b x + ∑ l ∈ Finset.range k, (b l ⬝ᵥ x) • b l := by
    rw [past, sub_add_cancel]
  have h2 : (∑ l ∈ Finset.range k, (b l ⬝ᵥ x) • b l) ⬝ᵥ nrm (past k b x) = 0 := by
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [smul_dotProduct, h l (Finset.mem_range.1 hl), smul_zero]
  have h3 := congrArg (fun y => y ⬝ᵥ nrm (past k b x)) h1
  simp only [add_dotProduct, h2, add_zero] at h3
  rw [h3, nrm_nm, dotProduct_smul, ← nm_sq, smul_eq_mul]
  rcases (nm_nonneg (past k b x)).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · field_simp

variable {r m w : ℕ} {p : Plan r m w}

section single
variable {n d : ℕ} {ω : Fin n → unitInterval} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {M : Matrix (Fin n) (Fin d) ℝ}

lemma known_image (hM : ∀ i ≤ (m + 1) * w, Fits (sim (p.machine ω) ξ i) M) {k : ℕ}
    (hk : k < (m + 1) * w) : M *ᵥ rgt (p.machine ω) ξ k = img (p.machine ω) ξ k := by
  have h1 := (hM _ le_rfl).right (C_rgt (p.machine ω) ξ hk)
  rw [h1, K_rgt (p.machine ω) ξ hk, img_unit]

lemma known_raw (hM : ∀ i ≤ (m + 1) * w, Fits (sim (p.machine ω) ξ i) M) {k : ℕ}
    (hk : k < (m + 1) * w) : rawL p ω M k = p.rows ω (fun l => img (p.machine ω) ξ l -
      √d • lft (p.machine ω) ξ l) k := by
  refine p.rows_congr ω fun l hl => ?_
  have hl' : l < (m + 1) * w := (hl.trans_le (Plan.block_le w k)).trans hk
  rw [p.dirs_eq ω ξ l M fun i hi => hM i (by omega), known_image hM hl']

/-- Length of the vector which gives left direction `k`. -/
lemma left_length (hM : ∀ i ≤ (m + 1) * w, Fits (sim (p.machine ω) ξ i) M) {k : ℕ}
    (hk : k < (m + 1) * w) (hw : w ≤ k) :
    nm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k)) =
      rawL p ω M k ⬝ᵥ lft (p.machine ω) ξ k := by
  have h1 : ∀ l < (m + 1) * w, (p.dirs ω M l).1 = lft (p.machine ω) ξ l := fun l hl => by
    rw [p.dirs_eq ω ξ l M fun i hi => hM i (by omega)]
  have h2 := left_eq p ω M hw
  rw [h1 k hk] at h2
  rw [h2, ← past_length]
  intro l hl
  rw [← h2, h1 l (hl.trans hk)]
  exact lft_orthogonal _ _ hl.ne

/-- Length of the vector which gives right direction `k`. -/
lemma right_length (hM : ∀ i ≤ (m + 1) * w, Fits (sim (p.machine ω) ξ i) M) {k : ℕ}
    (hk : k < (m + 1) * w) (hw : w ≤ k)
    (h1 : lft (p.machine ω) ξ k ⬝ᵥ lft (p.machine ω) ξ k = 1)
    (h2 : rgt (p.machine ω) ξ k ⬝ᵥ rgt (p.machine ω) ξ k = 1) :
    nm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k)) = len (p.machine ω) ξ k := by
  have e1 : ∀ l < (m + 1) * w, p.dirs ω M l = (lft (p.machine ω) ξ l, rgt (p.machine ω) ξ l) :=
    fun l hl => p.dirs_eq ω ξ l M fun i hi => hM i (by omega)
  have e2 := right_eq p ω M hw
  rw [e1 k hk] at e2
  have e2 : rgt (p.machine ω) ξ k = nrm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k)) := e2
  rw [← past_length, ← e2, rawR, e1 k hk, mulVec_transpose, ← dotProduct_mulVec, known_image hM hk,
    lft_img _ _ le_rfl, h1, h2]
  · ring
  intro l hl
  rw [← e2, e1 l (hl.trans hk)]
  exact rgt_orthogonal _ _ hl.ne

end single

section track
variable {n d : ℕ → ℕ} {u : ℝ} {τ : ℕ → ℝ} {ω : ∀ t, Fin (n t) → unitInterval}
  {ξ : ∀ t, ℕ → (Fin (d t) → ℝ) × (Fin (n t) → ℝ)}

lemma noise_near (h : p.Track u τ ω ξ) {l : ℕ} (hl : l < (m + 1) * w) (hA : p.Active l) :
    Small atTop fun t => (img (p.machine (ω t)) (ξ t) l -
      √(d t) • lft (p.machine (ω t)) (ξ t) l) - (ξ t l).2 := by
  obtain ⟨h1, h2⟩ := h.follow l hl
  have h3 := Plan.Track.small_scale h1 (h.tame hl) h.ratio
  refine ((h2 hA).2.sub h3).congr ?_
  filter_upwards [h.rows] with t hn
  have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
  have h4 : √(d t / n t : ℝ) * √(n t) = √(d t) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
  rw [smul_smul, h4]; abel

/-- Along a sequence of good transcripts the algorithm is firm in the end. -/
theorem firm_track (h : p.Track u τ ω ξ) (hu : 0 < u) : ∀ᶠ t in atTop, ∀ M : Matrix (Fin (n t)) (Fin (d t)) ℝ,
    (∀ i ≤ (m + 1) * w, Fits (sim (p.machine (ω t)) (ξ t) i) M) →
      Firm p (min (1 / 2) (u / 4)) (ω t) M := by
  have key : ∀ᶠ t in atTop, ∀ k ∈ Finset.range ((m + 1) * w), w ≤ k → p.φ k ≠ 0 →
      1 / 2 < ip (√(n t) • lft (p.machine (ω t)) (ξ t) k) (p.rows (ω t) (fun l =>
        img (p.machine (ω t)) (ξ t) l - √(d t) • lft (p.machine (ω t)) (ξ t) l) k) ∧
      (rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ rgt (p.machine (ω t)) (ξ t) k = 1) := by
    rw [Finset.eventually_all]
    intro k hk
    have hk' := Finset.mem_range.1 hk
    by_cases hkw : w ≤ k ∧ p.φ k ≠ 0
    · obtain ⟨hw, h0⟩ := hkw
      obtain ⟨h1, h2⟩ := h.follow k hk'
      have h3 := h.rows_near (k := k) fun l hl hA => noise_near h (hl.trans hk') hA
      have h4 := ip_near h1 (h.tame hk') h3 (h.tame hk') (h.unit k hk' h0)
      filter_upwards [h4.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
        (h2 (Or.inr h0)).1] with t a1 a2 _ _
      exact ⟨a1, a2⟩
    · exact Eventually.of_forall fun t a1 a2 => absurd ⟨a1, a2⟩ hkw
  have hτ := h.small.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have hr := h.ratio.eventually_const_lt (show u / 2 < u by linarith)
  filter_upwards [key, h.framed, h.rows, hτ, hr] with t k1 k2 hn hτ hr M hM
  have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
  have hs : 0 < √(n t : ℝ) := Real.sqrt_pos.2 hn'
  have e1 : ∀ l < (m + 1) * w, p.dirs (ω t) M l =
      (lft (p.machine (ω t)) (ξ t) l, rgt (p.machine (ω t)) (ξ t) l) :=
    fun l hl => p.dirs_eq (ω t) (ξ t) l M fun i hi => hM i (by omega)
  have hleft : ∀ k < (m + 1) * w, w ≤ k → p.φ k ≠ 0 →
      1 / 2 * √(n t) ≤ nm (past k (fun l => (p.dirs (ω t) M l).1) (rawL p (ω t) M k)) := by
    intro k hk hw h0
    have h1 := (k1 k (Finset.mem_range.2 hk) hw h0).1
    rw [← known_raw hM hk, ip, smul_dotProduct, dotProduct_comm, ← left_length hM hk hw,
      smul_eq_mul] at h1
    set N := nm (past k (fun l => (p.dirs (ω t) M l).1) (rawL p (ω t) M k))
    have h2 : (n t : ℝ)⁻¹ * (√(n t) * N) = N / √(n t) := by
      have := Real.mul_self_sqrt hn'.le
      field_simp
      rw [sq, this]
    rw [h2, lt_div_iff₀ hs] at h1
    exact h1.le
  refine ⟨fun k hk hw h0 => ?_, fun k hk hw h0 => ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans (hleft k hk hw h0)
  · have h1 : lft (p.machine (ω t)) (ξ t) k ≠ 0 := by
      intro h2
      have h3 := hleft k hk hw h0
      rw [left_length hM hk hw, h2, dotProduct_zero] at h3
      linarith
    have h2 := (h.good t).len k hk h1
    rw [right_length hM hk hw ((lft_unit _ _ k).resolve_left h1)
      (k1 k (Finset.mem_range.2 hk) hw h0).2]
    rw [Fintype.card_fin] at h2
    have h3 := (abs_le.1 h2).1
    rw [Real.sqrt_div (Nat.cast_nonneg _), lt_div_iff₀ hs] at hr
    have h4 : 0 ≤ √(d t : ℝ) := Real.sqrt_nonneg _
    have h5 : τ t * √(d t) ≤ 1 / 2 * √(d t) := mul_le_mul_of_nonneg_right hτ.le h4
    calc min (1 / 2) (u / 4) * √(n t) ≤ u / 4 * √(n t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
      _ ≤ _ := by linarith
  · rw [p.combine_congr fun k hk => congrArg Prod.snd (e1 k hk)]
    exact k2

end track

/-- The algorithm is firm on good transcripts with typical row data, uniformly in the size. -/
theorem firm_uniform (p : Plan r m w) {u : ℝ} (hu : 0 < u) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ n d : ℕ, 0 < n → δ⁻¹ ≤ d → |√(d / n : ℝ) - u| ≤ δ → ∀ (ω : Fin n → unitInterval)
      (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)), Good (p.machine ω) ((m + 1) * w) δ ξ →
      p.Typical u δ (data ω ξ) → ∀ M : Matrix (Fin n) (Fin d) ℝ,
      (∀ i ≤ (m + 1) * w, Fits (sim (p.machine ω) ξ i) M) →
        Firm p (min (1 / 2) (u / 4)) ω M := by
  by_contra hcon
  push Not at hcon
  let τ : ℕ → ℝ := fun t => ((t : ℝ) + 2)⁻¹
  have h0 : ∀ t, 0 < τ t := fun t => by positivity
  have h1 : ∀ t, τ t < 1 := fun t => inv_lt_one_of_one_lt₀ (by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith)
  choose n d hn hd hu' ω ξ hG hT M hM hbad using fun t => hcon (τ t) (h0 t) (h1 t)
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hsq : ∀ {f : ℕ → ℝ} {x : ℝ}, (∀ t, |f t - x| ≤ τ t) → Tendsto f atTop (𝓝 x) := by
    intro f x h
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) h hτ)
  have H : p.Track u τ ω ξ := by
    refine ⟨hG, hτ, Eventually.of_forall hn, ?_, hsq hu', fun k hk l hl hkl => ?_,
      fun k hk h => ?_⟩
    · refine tendsto_atTop.2 fun D => ?_
      filter_upwards [eventually_ge_atTop D] with t ht
      have h2 := hd t
      simp only [τ, inv_inv] at h2
      have h3 : (D : ℝ) ≤ t := by exact_mod_cast ht
      exact_mod_cast (show (D : ℝ) ≤ d t by linarith)
    · refine hsq fun t => ?_
      rw [sub_zero]
      exact ((hT t).1 k hk l hl hkl).le
    · exact hsq fun t => ((hT t).2.1 k hk h).le
  obtain ⟨t, ht⟩ := (firm_track H hu).exists
  exact hbad t (ht (M t) (hM t))

end

end Access.Near

#print axioms Access.Near.firm_uniform
