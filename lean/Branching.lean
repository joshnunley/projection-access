import Thicket

/-! One cell and one overlap path for all leaves of a tree. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Grove

universe u

variable {m d r b : ℕ}

/-- Cells of the first `L` coordinates along the path. -/
noncomputable def cells {E : Type u} (O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ)
    (q : (Fin m → E) → Fin d → Fin r → ℝ) (G L : ℕ) (g : Fin m → E) :
    Fin (m + 1) → Fin L → Fin r → Fin (2 * G + 1) :=
  fun j i k => grid G (pad L (turned (O j g) (col (q g) k)) i)

/-- Approximate properties of an overlap path. -/
structure Track (m r : ℕ) (κ θ : ℝ) (R : ℕ → Matrix (Fin r) (Fin r) ℝ) : Prop where
  symm : ∀ j k l, R j k l = R j l k
  nonneg : ∀ j v, 0 ≤ v ⬝ᵥ R j *ᵥ v
  mono : ∀ j < m, ∀ v, v ⬝ᵥ R j *ᵥ v ≤ v ⬝ᵥ R (j + 1) *ᵥ v + θ * (v ⬝ᵥ v)
  step : ∀ j < m, (R (j + 1)).trace ≤ (R j).trace + ((r + 10) * κ + 10 * κ ^ 2 + θ)
  last : ∀ k l, |R m k l - if k = l then 1 else 0| ≤ θ

/-- Requirements on the tail at one scale. -/
noncomputable def need (m r b : ℕ) (e θ : ℝ) (L : ℕ) (c : ℝ) : ℝ :=
  min (θ / 4) (min (c * e ^ 2 / (4 * (m + 1) * (L + 1)))
    (c ^ b ^ m * (θ / 4) ^ 2 / (2 * (m + 1) * ((b ^ m) ^ 2 + 1) * (r + 1))))

lemma need_pos (m r b : ℕ) {e θ : ℝ} (he : 0 < e) (hθ : 0 < θ) (L : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < need m r b e θ L c := by
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

section one
variable {E : Type u} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
  {q a : (Fin m → E) → Fin d → Fin r → ℝ} {τ : ℕ → ℝ}
  {O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ}

omit [IsProbabilityMeasure ν] in
lemma measurableSet_cells (F : Frames ν q a τ O) (hq : Measurable q) (G L : ℕ)
    (v : Fin (m + 1) → Fin L → Fin r → Fin (2 * G + 1)) :
    MeasurableSet (cells O q G L ⁻¹' {v}) := by
  have h1 : Measurable (cells O q G L) := by
    refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    refine (measurable_grid G).comp ?_
    unfold pad
    split_ifs with h
    · exact measurable_turned F hq j k _
    · exact measurable_const
  exact h1 (measurableSet_singleton v)

/-- The path of overlaps read at one good input. -/
lemma track_of (F : Frames ν q a τ O) (hτ : ∀ M, 0 ≤ τ M)
    (hq1 : ∀ g k l, col (q g) k ⬝ᵥ col (q g) l = if k = l then 1 else 0) {κ θ e : ℝ} (he : 0 < e)
    (heκ : e ≤ κ) (he1 : e ≤ 1) (heθ : e ≤ θ / 8) {L M : ℕ} (hLM : L ≤ M) (hτM : τ M ≤ θ / 4)
    {g : Fin m → E} (hE : energy O q M g - energy O q L g ≤ θ / (4 * (r + 1)))
    (h1 : ∑ x, ∑ k, (q g x k - a g x k) ^ 2 ≤ κ ^ 2)
    (h2 : ∀ i, ∑ x, ∑ k, (a g x k - without ν a i g x k) ^ 2 ≤ κ ^ 2)
    (h3 : ∀ i : Fin m, leak O i.1 (i.1 + 1) L M q g ≤ e ^ 2)
    (h4 : ∀ i : Fin m, leak O (i.1 + 1) i.1 L M (without ν a i) g ≤ e ^ 2) :
    Track m r κ θ fun j => sketch (O j g) L (q g) := by
  have hθ : 0 < θ := by linarith
  have hκ : 0 < κ := he.trans_le heκ
  have hq1' : ∀ k, col (q g) k ⬝ᵥ col (q g) k ≤ 1 := fun k => by rw [hq1]; simp
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hsmall : θ / (4 * (r + 1)) ≤ θ / 4 := by
    refine div_le_div_of_nonneg_left hθ.le (by norm_num) ?_
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  -- sketches at the two scales
  have close : ∀ j ≤ m, ∀ v, v ⬝ᵥ sketch (O j g) M (q g) *ᵥ v ≤
      v ⬝ᵥ sketch (O j g) L (q g) *ᵥ v + θ / 4 * (v ⬝ᵥ v) := by
    intro j hj v
    have a2 : v ⬝ᵥ sketch (O j g) M (q g) *ᵥ v - v ⬝ᵥ sketch (O j g) L (q g) *ᵥ v ≤
        θ / 4 * (v ⬝ᵥ v) := by
      rw [sketch_form, sketch_form, turned_sum, keep_comb, keep_comb]
      have b1 : ∀ N, (∑ k, v k • keep N (turned (O j g) (col (q g) k))) ⬝ᵥ
          (∑ k, v k • keep N (turned (O j g) (col (q g) k))) =
          ∑ k, ∑ l, v k * v l * (keep N (turned (O j g) (col (q g) k)) ⬝ᵥ
            keep N (turned (O j g) (col (q g) l))) := fun N => by
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [b1, b1, ← Finset.sum_sub_distrib]
      have b2 : ∀ k ∈ (Finset.univ : Finset (Fin r)), ∑ l, v k * v l *
          (keep M (turned (O j g) (col (q g) k)) ⬝ᵥ keep M (turned (O j g) (col (q g) l))) -
          ∑ l, v k * v l * (keep L (turned (O j g) (col (q g) k)) ⬝ᵥ
            keep L (turned (O j g) (col (q g) l))) ≤
          ∑ l, θ / (4 * (r + 1)) * ((v k ^ 2 + v l ^ 2) / 2) := fun k _ => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← mul_sub]
        have c1 := keep_diff hLM (turned (O j g) (col (q g) k)) (turned (O j g) (col (q g) l))
        have c2 := energy_part hLM hE hj k
        have c3 := energy_part hLM hE hj l
        have c4 := c1.trans (show _ ≤ θ / (4 * (r + 1)) by linarith)
        refine (le_abs_self _).trans ?_
        rw [abs_mul, mul_comm (θ / (4 * (r + 1)))]
        refine mul_le_mul ?_ c4 (abs_nonneg _) (by positivity)
        rw [abs_mul]
        nlinarith [sq_nonneg (|v k| - |v l|), sq_abs (v k), sq_abs (v l)]
      refine (Finset.sum_le_sum b2).trans ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have b3 : ∑ i, v i ^ 2 = v ⬝ᵥ v := Finset.sum_congr rfl fun i _ => sq _
      rw [b3]
      have b4 := len_nonneg v
      have b5 : θ / (4 * (r + 1)) * ((r * (v ⬝ᵥ v) + r * (v ⬝ᵥ v)) / 2) =
          θ / 4 * (v ⬝ᵥ v) * (r / (r + 1)) := by field_simp; ring
      rw [b5]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one hr]; linarith
    linarith
  have tr_close : ∀ j ≤ m, (sketch (O j g) M (q g)).trace ≤
      (sketch (O j g) L (q g)).trace + θ / 4 := by
    intro j hj
    rw [sketch_trace, sketch_trace, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (θ / (4 * (r + 1)))
      fun k _ => energy_part hLM hE hj k).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have b5 : (r : ℝ) * (θ / (4 * (r + 1))) = θ / 4 * (r / (r + 1)) := by field_simp
    rw [b5]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one hr]; linarith
  refine ⟨fun j => sketch_symm _ _ _, fun j => sketch_nonneg _ _ _, fun j hj v => ?_,
    fun j hj => ?_, fun k l => ?_⟩
  · have a1 := sketch_mono (F.left (j + 1) g) (F.right (j + 1) g) (F.right j g) (hq1 g) he L M
      (h3 ⟨j, hj⟩) v
    have a2 := close (j + 1) hj v
    have a3 := len_nonneg v
    have a4 : 2 * e + e ^ 2 ≤ θ / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right a4 a3]
  · have a1 : ∑ k, (col (q g) k - col (without ν a ⟨j, hj⟩ g) k) ⬝ᵥ
        (col (q g) k - col (without ν a ⟨j, hj⟩ g) k) ≤ 4 * κ ^ 2 := by
      have b1 : ∑ k, (col (q g) k - col (without ν a ⟨j, hj⟩ g) k) ⬝ᵥ
          (col (q g) k - col (without ν a ⟨j, hj⟩ g) k) ≤
          ∑ x, ∑ k, (2 * (q g x k - a g x k) ^ 2 +
            2 * (a g x k - without ν a ⟨j, hj⟩ g x k) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x _ => ?_
        simp only [Pi.sub_apply, col]
        nlinarith [sq_nonneg ((q g x k - a g x k) - (a g x k - without ν a ⟨j, hj⟩ g x k))]
      refine b1.trans ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [h2 ⟨j, hj⟩]
    have a2 : leak O (j + 1) j L M (without ν a ⟨j, hj⟩) g ≤ κ ^ 2 :=
      (h4 ⟨j, hj⟩).trans (pow_le_pow_left₀ he.le heκ 2)
    have a3 := sketch_step (F.left j g) (F.right j g) (F.right (j + 1) g) hq1' hκ L M a2 a1
    have a4 := tr_close j hj.le
    linarith
  · have a1 := overlap_split (F.right m g) M (col (q g) k) (col (q g) l)
    rw [hq1, outer_dot] at a1
    have a2 := keep_diff hLM (turned (O m g) (col (q g) k)) (turned (O m g) (col (q g) l))
    have a3 := energy_part hLM hE le_rfl k
    have a4 := energy_part hLM hE le_rfl l
    have a5 := last_node F hτ M g k
    have a6 := last_node F hτ M g l
    set x := cut M (turned (O m g) (col (q g) k))
    set y := cut M (turned (O m g) (col (q g) l))
    have a7 : |x ⬝ᵥ y| ≤ (x ⬝ᵥ x + y ⬝ᵥ y) / 2 := by
      have c1 := len_nonneg (x - y)
      have c2 := len_nonneg (x + y)
      simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
        dotProduct_comm y x] at c1 c2
      rw [abs_le]; constructor <;> linarith
    have a8 : sketch (O m g) L (q g) k l = keep L (turned (O m g) (col (q g) k)) ⬝ᵥ
      keep L (turned (O m g) (col (q g) l)) := rfl
    rw [a8]
    rw [abs_le] at a2 a7 ⊢
    constructor <;> linarith [a2.1, a2.2, a7.1, a7.2]

end one

/-- Cells of all recorded quantities. -/
abbrev Cells (m r G L : ℕ) (C : Type) := (Fin (m + 1) → Fin L → Fin r → Fin (2 * G + 1)) × C

/-- **Branching lemma, one path.** The constant depends on the depth, the branching number, the
tolerances and the number of cells, but not on the dimension. -/
theorem branching (m r b : ℕ) {κ θ δ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hδ : 0 < δ)
    (C : Type) [Fintype C] [Nonempty C] :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type u} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
      {d : ℕ} {q a : (Fin m → E) → Fin d → Fin r → ℝ}, Measurable q → Measurable a →
      (∀ g k l, col (q g) k ⬝ᵥ col (q g) l = if k = l then 1 else 0) →
      (∀ g, ∑ x, ∑ k, a g x k ^ 2 ≤ r) →
      ∀ {S : Set (Fin m → E)}, MeasurableSet S → δ ≤ (Measure.pi fun _ : Fin m => ν).real S →
      (∀ g ∈ S, ∑ x, ∑ k, (q g x k - a g x k) ^ 2 ≤ κ ^ 2) →
      (∀ g ∈ S, ∀ i, ∑ x, ∑ k, (a g x k - without ν a i g x k) ^ 2 ≤ κ ^ 2) →
      ∀ {cell : (Fin m → E) → C}, (∀ v, MeasurableSet (cell ⁻¹' {v})) →
      ∃ v R, Track m r κ θ R ∧ c ≤ (Measure.pi fun _ : Site m b => ν).real
        {ω | (∀ α : Leaf m b, path ω α ∈ S ∧ cell (path ω α) = v) ∧
          ∀ j (α γ : Leaf m b), Splits α γ j → ∀ k l,
            |col (q (path ω α)) k ⬝ᵥ col (q (path ω γ)) l - R j k l| ≤ θ} := by
  classical
  -- constants
  set e := min κ (min 1 (θ / 8)) with he_def
  have he : 0 < e := lt_min hκ (lt_min one_pos (by positivity))
  have heκ : e ≤ κ := min_le_left _ _
  have he1 : e ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have heθ : e ≤ θ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set ε₁ := θ / (4 * ((r : ℝ) + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁θ : ε₁ ≤ θ / 4 := div_le_div_of_nonneg_left hθ.le (by norm_num) (by
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  let G : ℕ → ℕ := fun L => ⌈8 * L / θ⌉₊ + 1
  have hG : ∀ L, 0 < G L := fun L => Nat.succ_pos _
  have hGL : ∀ L : ℕ, (L : ℝ) * (2 / G L) ≤ θ / 4 := fun L => by
    have h1 : 8 * L / θ ≤ G L := (Nat.le_ceil _).trans (by simp [G])
    have h2 : (0 : ℝ) < G L := by exact_mod_cast hG L
    rw [div_le_iff₀ hθ] at h1
    rw [← mul_div_assoc, div_le_iff₀ h2]
    nlinarith
  let NN : ℕ → ℝ := fun L => Fintype.card (Cells m r (G L) L C)
  have hNN : ∀ L, 0 < NN L := fun L => by
    have h : 0 < Fintype.card (Cells m r (G L) L C) := Fintype.card_pos
    exact Nat.cast_pos.2 h
  let c₂ : ℕ → ℝ → ℝ := fun L c => c / NN L
  have hc₂ : ∀ L {c : ℝ}, 0 < c → 0 < c₂ L c := fun L c hc => div_pos hc (hNN L)
  let Φ : ℕ → ℝ → ℕ := fun L c => max L ⌈2 * (2 * r) / need m r b e θ L (c₂ L c)⌉₊
  obtain ⟨K, hK⟩ := exists_nat_gt (((m : ℝ) + 1) * r / ε₁)
  let ls : ℕ → ℕ := scale Φ δ 0
  let cs : ℕ → ℝ := fun k => δ / 2 ^ (k + 1)
  have hcs : ∀ k, 0 < cs k := fun k => by positivity
  obtain ⟨ε', hε', hε'K⟩ := finite_floor
    (f := fun k => need m r b e θ (ls k) (c₂ (ls k) (cs k)) / 2)
    (fun k => half_pos (need_pos m r b he hθ _ (hc₂ _ (hcs k)))) K
  obtain ⟨c, hc, hcK⟩ := finite_floor (f := fun k => (c₂ (ls k) (cs k)) ^ b ^ m / 2)
    (fun k => half_pos (pow_pos (hc₂ _ (hcs k)) _)) K
  refine ⟨c, hc, ?_⟩
  intro E _ ν _ d q a hq ha hq1 ha1 S hS hSδ hqa hinf cell hcell
  have hq1' : ∀ g k, col (q g) k ⬝ᵥ col (q g) k ≤ 1 := fun g k => by rw [hq1]; simp
  have hB : ∀ g, ∑ x, ∑ k, (q g x k ^ 2 + a g x k ^ 2) ≤ 2 * r := fun g => by
    have h1 : ∑ x, ∑ k, q g x k ^ 2 = r := by
      rw [Finset.sum_comm]
      have h2 : ∀ k, ∑ x, q g x k ^ 2 = 1 := fun k => by
        have h3 := hq1 g k k
        rw [if_pos rfl] at h3
        rw [← h3]
        exact Finset.sum_congr rfl fun x _ => sq _
      simp_rw [h2]; simp
    simp_rw [Finset.sum_add_distrib]
    linarith [ha1 g]
  have haB : ∀ g x k, |a g x k| ≤ √r := fun g x k => by
    refine Real.abs_le_sqrt (le_trans ?_ (ha1 g))
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ k, a g x k ^ 2)
      (fun x _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ x))
    exact Finset.single_le_sum (f := fun k => a g x k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ k)
  obtain ⟨O, F⟩ := exists_frames (ν := ν) hq ha hB hε'
  set τ : ℕ → ℝ := fun L => 2 * r / (L + 1) + ε' with hτdef
  have hτ : ∀ M, 0 ≤ τ M := fun M => by positivity
  -- one scale
  obtain ⟨k, hkK, hk⟩ := select Φ (ε := ε₁) hδ 0 (Measure.pi fun _ : Fin m => ν) hSδ
    (e := energy O q) (measurable_energy F hq) (fun L g => energy_nonneg L g) (K := K)
    fun L g => by
      rw [div_lt_iff₀ hε₁0] at hK
      exact (energy_le F hq1' L g).trans_lt hK
  set L := ls k with hL
  set c₁ := cs k with hc₁
  set M := Φ L c₁ with hM
  have hLM : L ≤ M := le_max_left _ _
  set p := c₂ L c₁ with hp
  have hp0 : 0 < p := hc₂ _ (hcs k)
  have hneed := need_pos m r b he hθ L hp0
  have hτM : τ M ≤ need m r b e θ L p := by
    have h1 : 2 * (2 * r) / need m r b e θ L p ≤ M :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    have h2 : (2 * r : ℝ) / (M + 1) ≤ need m r b e θ L p / 2 := by
      rw [div_le_iff₀ hneed] at h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : ε' ≤ need m r b e θ L p / 2 := hε'K k hkK
    simp only [hτdef]
    linarith
  have hτ1 : τ M ≤ θ / 4 := hτM.trans (min_le_left _ _)
  have hτ2 : τ M ≤ p * e ^ 2 / (4 * (m + 1) * (L + 1)) :=
    hτM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ3 : τ M ≤ p ^ b ^ m * (θ / 4) ^ 2 / (2 * (m + 1) * ((b ^ m) ^ 2 + 1) * (r + 1)) :=
    hτM.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- one cell
  obtain ⟨⟨v, w⟩, hvw⟩ := share (C := Cells m r (G L) L C) (Measure.pi fun _ : Fin m => ν)
    (fun g => (cells O q (G L) L g, cell g)) hk
  set S₂ := (S ∩ {g | energy O q M g - energy O q L g ≤ ε₁}) ∩
    (fun g => (cells O q (G L) L g, cell g)) ⁻¹' {(v, w)} with hS₂
  have mS₂ : MeasurableSet S₂ := by
    refine (hS.inter (measurableSet_le ((measurable_energy F hq M).sub (measurable_energy F hq L))
      measurable_const)).inter ?_
    have h1 : (fun g => (cells O q (G L) L g, cell g)) ⁻¹' {(v, w)} =
        cells O q (G L) L ⁻¹' {v} ∩ cell ⁻¹' {w} := by
      ext g; simp [Prod.ext_iff]
    rw [h1]
    exact (measurableSet_cells F hq _ _ v).inter (hcell w)
  have hpS : p ≤ (Measure.pi fun _ : Fin m => ν).real S₂ := hvw
  -- a good input
  have good : ∃ g ∈ S₂, (∀ i : Fin m, leak O i.1 (i.1 + 1) L M q g ≤ e ^ 2) ∧
      ∀ i : Fin m, leak O (i.1 + 1) i.1 L M (without ν a i) g ≤ e ^ 2 := by
    by_contra hbad
    push Not at hbad
    let U : Fin m → Set (Fin m → E) := fun i => {g | e ^ 2 < leak O i.1 (i.1 + 1) L M q g}
    let V : Fin m → Set (Fin m → E) := fun i =>
      {g | e ^ 2 < leak O (i.1 + 1) i.1 L M (without ν a i) g}
    have hsub : S₂ ⊆ (⋃ i, U i) ∪ ⋃ i, V i := fun g hg => by
      by_cases h1 : ∀ i : Fin m, leak O i.1 (i.1 + 1) L M q g ≤ e ^ 2
      · obtain ⟨i, hi⟩ := hbad g hg h1
        exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
      · push Not at h1
        obtain ⟨i, hi⟩ := h1
        exact Or.inl (Set.mem_iUnion.2 ⟨i, hi⟩)
    have hA : (L : ℝ) * τ M / e ^ 2 ≤ p / (4 * (m + 1)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hτ2 (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
      refine h1.trans ?_
      have h2 : (L : ℝ) * (p * e ^ 2 / (4 * (m + 1) * (L + 1))) =
          p / (4 * (m + 1)) * e ^ 2 * (L / (L + 1)) := by field_simp
      rw [h2]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    have hLτ : (L : ℝ≥0∞) * ENNReal.ofReal (τ M) = ENNReal.ofReal (L * τ M) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
    have hU : ∀ i, (Measure.pi fun _ : Fin m => ν).real (U i) ≤ p / (4 * (m + 1)) := fun i =>
      (markov _ (measurable_leak F _ _ L M hq) (mul_nonneg (Nat.cast_nonneg L) (hτ M))
        (by positivity) ((leak_past F hτ hq (Nat.le_succ i.1) L M).trans hLτ.le)).trans hA
    have hV : ∀ i, (Measure.pi fun _ : Fin m => ν).real (V i) ≤ p / (4 * (m + 1)) := fun i =>
      (markov _ (measurable_leak F _ _ L M (measurable_without ha i))
        (mul_nonneg (Nat.cast_nonneg L) (hτ M)) (by positivity)
        ((leak_next F hτ ha haB i L M).trans hLτ.le)).trans hA
    have hsum : ∀ W : Fin m → Set (Fin m → E),
        (∀ i, (Measure.pi fun _ : Fin m => ν).real (W i) ≤ p / (4 * (m + 1))) →
        (Measure.pi fun _ : Fin m => ν).real (⋃ i, W i) ≤ p / 4 := fun W hW => by
      refine (measureReal_iUnion_fintype_le W).trans ((Finset.sum_le_sum fun i _ => hW i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (m : ℝ) * (p / (4 * (m + 1))) = p / 4 * (m / (m + 1)) := by field_simp
      rw [h2]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    have h1 := (measureReal_mono hsub (μ := Measure.pi fun _ : Fin m => ν)).trans
      (measureReal_union_le _ _)
    linarith [hsum U hU, hsum V hV]
  obtain ⟨g₀, hg₀, hleak1, hleak2⟩ := good
  refine ⟨w, fun j => sketch (O j g₀) L (q g₀), track_of F hτ hq1 he heκ he1 heθ hLM hτ1 hg₀.1.2
    (hqa g₀ hg₀.1.1) (hinf g₀ hg₀.1.1) hleak1 hleak2, ?_⟩
  -- all leaves
  set P := (Measure.pi fun _ : Site m b => ν) with hP
  have hT : p ^ b ^ m ≤ P.real {ω | ∀ α : Leaf m b, path ω α ∈ S₂} := by
    have h1 := ENNReal.toReal_mono (measure_ne_top P _) (leaves_event (b := b) ν mS₂)
    rw [ENNReal.toReal_pow] at h1
    exact (pow_le_pow_left₀ hp0.le hpS _).trans h1
  let D : Fin m × Leaf m b × Leaf m b → Set (Site m b → E) := fun x =>
    if Splits x.2.1 x.2.2 x.1.1 then
      {ω | (θ / 4) ^ 2 < clash O q x.1.1 M (path ω x.2.1, path ω x.2.2)} else ∅
  have hD : P.real (⋃ x, D x) ≤ p ^ b ^ m / 2 := by
    have h1 : ∀ x, P.real (D x) ≤ r * τ M / (θ / 4) ^ 2 := fun x => by
      simp only [D]
      split_ifs with h
      · exact clash_rare F hτ hq hq1' M h (by positivity)
      · rw [measureReal_empty]
        have := hτ M
        positivity
    refine (measureReal_iUnion_fintype_le D).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card (Fin m × Leaf m b × Leaf m b) : ℝ) = m * (b ^ m) ^ 2 := by
      simp [Fintype.card_prod, sq]
    rw [h2, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h3 : (r : ℝ) * τ M ≤ (r + 1) *
        (p ^ b ^ m * (θ / 4) ^ 2 / (2 * (m + 1) * ((b ^ m) ^ 2 + 1) * (r + 1))) :=
      mul_le_mul (by linarith) hτ3 (hτ M) (by positivity)
    have h4 : ((r : ℝ) + 1) *
        (p ^ b ^ m * (θ / 4) ^ 2 / (2 * (m + 1) * ((b ^ m) ^ 2 + 1) * (r + 1))) =
        p ^ b ^ m / 2 * (θ / 4) ^ 2 / ((m + 1) * ((b ^ m) ^ 2 + 1)) := by field_simp
    rw [h4, le_div_iff₀ (by positivity)] at h3
    have h5 : (m : ℝ) * (b ^ m) ^ 2 ≤ (m + 1) * ((b ^ m) ^ 2 + 1) := by
      have : (0 : ℝ) ≤ (b ^ m) ^ 2 := by positivity
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc _ ≤ (m + 1) * ((b ^ m) ^ 2 + 1) * (r * τ M) :=
          mul_le_mul_of_nonneg_right h5 (mul_nonneg (Nat.cast_nonneg r) (hτ M))
      _ = r * τ M * ((m + 1) * ((b ^ m) ^ 2 + 1)) := by ring
      _ ≤ _ := h3
  have hsub : {ω | ∀ α : Leaf m b, path ω α ∈ S₂} ⊆
      {ω | (∀ α : Leaf m b, path ω α ∈ S ∧ cell (path ω α) = w) ∧
          ∀ j (α γ : Leaf m b), Splits α γ j → ∀ k l,
            |col (q (path ω α)) k ⬝ᵥ col (q (path ω γ)) l -
              sketch (O j g₀) L (q g₀) k l| ≤ θ} ∪ ⋃ x, D x := by
    intro ω hω
    by_cases hx : ω ∈ ⋃ x, D x
    · exact Or.inr hx
    · refine Or.inl ⟨fun α => ⟨(hω α).1.1, ?_⟩, fun j α γ hs k l => ?_⟩
      · have h1 := (hω α).2
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h1
        exact h1.2
      · obtain ⟨i, hi, _⟩ := hs.2
        have hjm : j ≤ m := hi ▸ i.2.le
        have h1 : clash O q j M (path ω α, path ω γ) ≤ (θ / 4) ^ 2 := by
          by_contra h
          push Not at h
          refine hx (Set.mem_iUnion.2 ⟨(i, α, γ), ?_⟩)
          simp only [D, hi, if_pos hs]
          exact h
        have hO : O j (path ω γ) = O j (path ω α) := by rw [path_mix hs ω, F.past]
        have h2 : |outer (O j (path ω α)) M (col (q (path ω α)) k) ⬝ᵥ col (q (path ω γ)) l| ≤
            θ / 4 := by
          refine abs_le_of_sq_le_sq (le_trans ?_ h1) (by positivity)
          refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l,
            (outer (O j (path ω α)) M (col (q (path ω α)) k) ⬝ᵥ col (q (path ω γ)) l) ^ 2)
            (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ k))
          exact Finset.single_le_sum (f := fun l =>
            (outer (O j (path ω α)) M (col (q (path ω α)) k) ⬝ᵥ col (q (path ω γ)) l) ^ 2)
            (fun l _ => sq_nonneg _) (Finset.mem_univ l)
        have h3 := overlap_split (F.right j (path ω α)) M (col (q (path ω α)) k)
          (col (q (path ω γ)) l)
        have h4 := keep_diff hLM (turned (O j (path ω α)) (col (q (path ω α)) k))
          (turned (O j (path ω α)) (col (q (path ω γ)) l))
        have h5 := energy_part hLM (hω α).1.2 hjm k
        have h6 := energy_part hLM (hω γ).1.2 hjm l
        rw [hO] at h6
        have hcα : cells O q (G L) L (path ω α) = v := by
          have h1 := (hω α).2
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          exact h1.1
        have hcγ : cells O q (G L) L (path ω γ) = v := by
          have h1 := (hω γ).2
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          exact h1.1
        have hc0 : cells O q (G L) L g₀ = v := by
          have h1 := hg₀.2
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          exact h1.1
        have len : ∀ g k, turned (O j g) (col (q g) k) ⬝ᵥ turned (O j g) (col (q g) k) ≤ 1 :=
          fun g k => by rw [turned_len (F.right j g)]; exact hq1' g k
        have hsame : ∀ {g g' : Fin m → E}, cells O q (G L) L g = cells O q (G L) L g' →
            ∀ k i, grid (G L) (pad L (turned (O j g) (col (q g) k)) i) =
              grid (G L) (pad L (turned (O j g') (col (q g') k)) i) := fun {g g'} h k i =>
          congrFun (congrFun (congrFun h ⟨j, Nat.lt_succ_of_le hjm⟩) i) k
        have h7 := keep_close (hG L) (len (path ω α) k) (len (path ω γ) l) (len g₀ k) (len g₀ l)
          (hsame (hcα.trans hc0.symm) k) (hsame (hcγ.trans hc0.symm) l)
        rw [hO] at h7
        have h8 : sketch (O j g₀) L (q g₀) k l = keep L (turned (O j g₀) (col (q g₀) k)) ⬝ᵥ
          keep L (turned (O j g₀) (col (q g₀) l)) := rfl
        have h9 := hGL L
        rw [h3, h8]
        rw [abs_le] at h2 h4 h7 ⊢
        constructor <;> linarith [h2.1, h2.2, h4.1, h4.2, h7.1, h7.2]
  have h1 := (hT.trans (measureReal_mono hsub)).trans (measureReal_union_le _ _)
  have h2 : c ≤ p ^ b ^ m / 2 := hcK k hkK
  linarith

end Access.Grove

#print axioms Access.Grove.track_of
#print axioms Access.Grove.branching
