import Gauge
import Twin
import Confine

/-! Noise-stable rules: the deterministic end of the argument. Given an accurate tree, the law of
an output of the rule lies near the region. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access.Steady

open Access.Hull Access.Grove Access.Exposure Access.Canopy Access.Lift Access.Timber
  Access.Arbor Access.Gauge

variable {m b r n : ℕ}

/-! ### Averages over a finite set -/

/-- The average of a function on a finite set. -/
noncomputable def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

section avg
variable {ι : Type*} [Fintype ι]

lemma avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (inv_nonneg.2 (Nat.cast_nonneg _))

lemma avg_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => h i)

lemma avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

lemma avg_sub (f g : ι → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

lemma avg_mul_left (c : ℝ) (f : ι → ℝ) : avg (fun i => c * f i) = c * avg f := by
  simp only [avg, ← Finset.mul_sum]; ring

lemma avg_const [Nonempty ι] (c : ℝ) : avg (fun _ : ι => c) = c := by
  have : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

lemma avg_le [Nonempty ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

lemma abs_avg_le (f : ι → ℝ) : |avg f| ≤ avg fun i => |f i| := by
  have h : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  rw [avg, avg, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h

lemma avg_mul_sq (f g : ι → ℝ) :
    (avg fun i => f i * g i) ^ 2 ≤ (avg fun i => f i ^ 2) * avg fun i => g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [avg]
  refine (le_of_eq (mul_pow _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  ring

lemma avg_abs_mul_le {f g : ι → ℝ} {A B : ℝ} (hf : (avg fun i => f i ^ 2) ≤ A)
    (hg : (avg fun i => g i ^ 2) ≤ B) : (avg fun i => |f i * g i|) ≤ √A * √B := by
  have A0 : 0 ≤ A := (avg_nonneg fun i => sq_nonneg _).trans hf
  rw [← Real.sqrt_mul A0]
  refine Real.le_sqrt_of_sq_le ?_
  have h := avg_mul_sq (fun i => |f i|) (fun i => |g i|)
  simp only [sq_abs, ← abs_mul] at h
  exact h.trans (mul_le_mul hf hg (avg_nonneg fun i => sq_nonneg _) A0)

lemma avg_abs_le [Nonempty ι] {f : ι → ℝ} {A : ℝ} (hf : (avg fun i => f i ^ 2) ≤ A) :
    (avg fun i => |f i|) ≤ √A := by
  have h := avg_abs_mul_le (g := fun _ => (1 : ℝ)) (B := 1) hf (avg_le fun _ => (one_pow 2).le)
  simpa using h

lemma avg_prod {κ : Type*} [Fintype κ] (F : ι → κ → ℝ) :
    (avg fun p : ι × κ => F p.1 p.2) = avg fun a => avg (F a) := by
  simp only [avg]
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc]
  congr 1
  rw [Finset.mul_sum]

lemma avg_sum {κ : Type*} [Fintype κ] (F : κ → ι → ℝ) :
    (avg fun i => ∑ a, F a i) = ∑ a, avg (F a) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.mul_sum]

end avg

lemma dot_sq (a c : Fin r → ℝ) : (a ⬝ᵥ c) ^ 2 ≤ (a ⬝ᵥ a) * (c ⬝ᵥ c) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
  have e : ∀ x : Fin r → ℝ, x ⬝ᵥ x = ∑ i, x i ^ 2 := fun x =>
    Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [e, e]
  exact h

lemma dot_add_le (x y : Fin r → ℝ) : (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  have h : 0 ≤ (x - y) ⬝ᵥ (x - y) := dot_nonneg' _
  have e1 : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]; ring
  have e2 : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
  linarith

/-! ### Statistics of an output matrix -/

/-- The two phases of the trigonometric tests. -/
noncomputable def turn : Fin 2 → ℝ := ![0, -(Real.pi / 2)]

/-- A trigonometric average over the rows. -/
noncomputable def cstat (y : Matrix (Fin n) (Fin r) ℝ) (v : Fin r → ℝ) (θ : ℝ) : ℝ :=
  avg fun i => Real.cos (θ + v ⬝ᵥ y i)

/-- A second moment over the rows. -/
noncomputable def mstat (y : Matrix (Fin n) (Fin r) ℝ) (k l : Fin r) : ℝ :=
  avg fun i => y i k * y i l

/-- The matrices whose statistics are close to those of a given one. -/
def box (N : Finset (Fin r → ℝ)) (w1 w2 : ℝ) (y0 : Matrix (Fin n) (Fin r) ℝ) :
    Set (Matrix (Fin n) (Fin r) ℝ) :=
  {y | (∀ v ∈ N, ∀ t, |cstat y v (turn t) - cstat y0 v (turn t)| ≤ w1) ∧
    ∀ k l, |mstat y k l - mstat y0 k l| ≤ w2}

lemma continuous_cstat (v : Fin r → ℝ) (θ : ℝ) :
    Continuous fun y : Matrix (Fin n) (Fin r) ℝ => cstat y v θ := by
  unfold cstat avg dotProduct
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => Real.continuous_cos.comp
    (continuous_const.add (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)))
  exact (continuous_apply k).comp (continuous_apply i)

lemma continuous_mstat (k l : Fin r) :
    Continuous fun y : Matrix (Fin n) (Fin r) ℝ => mstat y k l := by
  unfold mstat avg
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_)
  · exact (continuous_apply k).comp (continuous_apply i)
  · exact (continuous_apply l).comp (continuous_apply i)

lemma isClosed_box (N : Finset (Fin r → ℝ)) (w1 w2 : ℝ) (y0 : Matrix (Fin n) (Fin r) ℝ) :
    IsClosed (box N w1 w2 y0) := by
  unfold box
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_le ((continuous_cstat v (turn t)).sub continuous_const).abs continuous_const
  · exact isClosed_iInter fun k => isClosed_iInter fun l =>
      isClosed_le ((continuous_mstat k l).sub continuous_const).abs continuous_const

lemma quad_mstat (y : Matrix (Fin n) (Fin r) ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ (Matrix.of (mstat y)) *ᵥ a = avg fun i => (a ⬝ᵥ y i) ^ 2 := by
  have e : ∀ i, (a ⬝ᵥ y i) ^ 2 = ∑ k, ∑ l, a k * y i k * (a l * y i l) := fun i => by
    rw [sq]
    exact Finset.sum_mul_sum _ _ _ _
  have e2 : a ⬝ᵥ (Matrix.of (mstat y)) *ᵥ a = ∑ k, ∑ l, a k * (mstat y k l * a l) := by
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
  have e3 : (avg fun i => (a ⬝ᵥ y i) ^ 2) =
      ∑ k, ∑ l, avg fun i => a k * y i k * (a l * y i l) := by
    simp only [e, avg_sum]
  rw [e2, e3]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have e4 : (avg fun i => a k * y i k * (a l * y i l)) =
      a k * a l * avg fun i => y i k * y i l := by
    rw [← avg_mul_left]
    exact congrArg avg (funext fun i => by ring)
  rw [e4, mstat]
  ring

lemma normsq_avg (y : Matrix (Fin n) (Fin r) ℝ) :
    (avg fun i => y i ⬝ᵥ y i) = ∑ k, mstat y k k := by
  unfold dotProduct mstat
  exact avg_sum fun k i => y i k * y i k

/-! ### Comparing the statistics of the output with those of the tree -/

lemma cos_avg {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    |(avg fun i => Real.cos (f i)) - avg fun i => Real.cos (g i)| ≤ avg fun i => |f i - g i| := by
  rw [← avg_sub]
  exact (abs_avg_le _).trans (avg_mono fun i => cos_lip _ _)

section compare
variable {A : Type*} [Fintype A] [Nonempty A] (hn : 0 < n) (y0 : Matrix (Fin n) (Fin r) ℝ)
  (Y O : A → Matrix (Fin n) (Fin r) ℝ) (N : Finset (Fin r → ℝ)) {τ β w1 w2 T D : ℝ}
  (hD : (avg fun p : A × Fin n => (O p.1 p.2 - Y p.1 p.2) ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)) ≤ D)
  (hY : ∀ α, Y α ∈ box N w1 w2 y0) (h0 : ∀ k, mstat y0 k k ≤ T) (hw2 : w2 ≤ T) (D1 : D ≤ 1)

include hn hY h0 hw2 in
lemma sq_Y : (avg fun p : A × Fin n => Y p.1 p.2 ⬝ᵥ Y p.1 p.2) ≤ 2 * r * T := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  rw [avg_prod fun α i => Y α i ⬝ᵥ Y α i]
  refine avg_le fun α => ?_
  rw [normsq_avg]
  have h : ∀ k, mstat (Y α) k k ≤ 2 * T := fun k => by
    have h1 := (abs_le.1 ((hY α).2 k k)).2
    have h2 := h0 k
    linarith
  refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

include hn hD hY h0 hw2 in
lemma sq_O : (avg fun p : A × Fin n => O p.1 p.2 ⬝ᵥ O p.1 p.2) ≤ 4 * r * T + 2 * D := by
  have h : ∀ p : A × Fin n, O p.1 p.2 ⬝ᵥ O p.1 p.2 ≤
      2 * (Y p.1 p.2 ⬝ᵥ Y p.1 p.2) +
      2 * ((O p.1 p.2 - Y p.1 p.2) ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)) := by
    intro p
    have := dot_add_le (Y p.1 p.2) (O p.1 p.2 - Y p.1 p.2)
    rwa [add_sub_cancel] at this
  refine (avg_mono h).trans ?_
  rw [avg_add, avg_mul_left, avg_mul_left]
  have h1 := sq_Y hn y0 Y N hY h0 hw2
  linarith

set_option maxHeartbeats 1000000 in
include hn hD hY h0 hw2 D1 in
/-- The trigonometric tests of the output agree with those of the tree. -/
lemma compare_cos (hτ : 0 < τ) (hβ : 0 ≤ β)
    (hN : ∀ v : Fin r → ℝ, v ⬝ᵥ v ≤ τ⁻¹ →
      ∃ w ∈ N, (v - w) ⬝ᵥ (v - w) ≤ β ^ 2 ∧ w ⬝ᵥ w ≤ r * τ⁻¹)
    (B1 : β * √(r * T) ≤ τ / 6) (B2 : β * √(4 * r * T + 2) ≤ τ / 6) (B3 : w1 ≤ τ / 3)
    (B4 : √(r * τ⁻¹) * √D ≤ τ / 3) (v : Fin r → ℝ) (t : Fin 2) (hv : v ⬝ᵥ v ≤ τ⁻¹) :
    |cstat y0 v (turn t) -
      avg fun p : A × Fin n => Real.cos (turn t + v ⬝ᵥ O p.1 p.2)| ≤ τ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  obtain ⟨w, hw, h1, h2⟩ := hN v hv
  set θ := turn t with hθ
  have vw : ∀ c : Fin r → ℝ, ((v - w) ⬝ᵥ c) ^ 2 ≤ β ^ 2 * (c ⬝ᵥ c) := fun c =>
    (dot_sq _ _).trans (mul_le_mul_of_nonneg_right h1 (dot_nonneg' c))
  -- moving the frequency at the output
  have t1 : |cstat y0 v θ - cstat y0 w θ| ≤ β * √(r * T) := by
    unfold cstat
    refine (cos_avg _ _).trans ?_
    have e : (fun i => |θ + v ⬝ᵥ y0 i - (θ + w ⬝ᵥ y0 i)|) = fun i => |(v - w) ⬝ᵥ y0 i| := by
      funext i; rw [sub_dotProduct]; ring_nf
    rw [e]
    have h3 : (avg fun i => ((v - w) ⬝ᵥ y0 i) ^ 2) ≤ β ^ 2 * (r * T) := by
      refine (avg_mono fun i => vw (y0 i)).trans ?_
      rw [avg_mul_left, normsq_avg]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ => h0 k).trans_eq ?_)
        (sq_nonneg _)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (avg_abs_le h3).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
  -- the box
  have t2 : |cstat y0 w θ - avg fun p : A × Fin n => Real.cos (θ + w ⬝ᵥ Y p.1 p.2)| ≤ w1 := by
    rw [avg_prod fun α i => Real.cos (θ + w ⬝ᵥ Y α i)]
    have e : cstat y0 w θ = avg fun _ : A => cstat y0 w θ := (avg_const _).symm
    rw [e, ← avg_sub]
    refine (abs_avg_le _).trans (avg_le fun α => ?_)
    rw [abs_sub_comm]
    exact (hY α).1 w hw t
  -- from the lifted matrix to the rows of the tree
  have t3 : |(avg fun p : A × Fin n => Real.cos (θ + w ⬝ᵥ Y p.1 p.2)) -
      avg fun p : A × Fin n => Real.cos (θ + w ⬝ᵥ O p.1 p.2)| ≤ √(r * τ⁻¹) * √D := by
    refine (cos_avg _ _).trans ?_
    have e : (fun p : A × Fin n => |θ + w ⬝ᵥ Y p.1 p.2 - (θ + w ⬝ᵥ O p.1 p.2)|) =
        fun p => |w ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)| := by
      funext p
      rw [dotProduct_sub, abs_sub_comm (w ⬝ᵥ O p.1 p.2)]
      ring_nf
    rw [e]
    have rt : (0 : ℝ) ≤ r * τ⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hτ.le)
    have h3 : (avg fun p : A × Fin n => (w ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)) ^ 2) ≤
        r * τ⁻¹ * D := by
      refine (avg_mono fun p => (dot_sq _ _).trans
        (mul_le_mul_of_nonneg_right h2 (dot_nonneg' _))).trans ?_
      rw [avg_mul_left]
      exact mul_le_mul_of_nonneg_left hD rt
    refine (avg_abs_le h3).trans_eq ?_
    rw [Real.sqrt_mul rt]
  -- moving the frequency at the tree
  have t4 : |(avg fun p : A × Fin n => Real.cos (θ + w ⬝ᵥ O p.1 p.2)) -
      avg fun p : A × Fin n => Real.cos (θ + v ⬝ᵥ O p.1 p.2)| ≤ β * √(4 * r * T + 2) := by
    refine (cos_avg _ _).trans ?_
    have e : (fun p : A × Fin n => |θ + w ⬝ᵥ O p.1 p.2 - (θ + v ⬝ᵥ O p.1 p.2)|) =
        fun p => |(v - w) ⬝ᵥ O p.1 p.2| := by
      funext p
      rw [sub_dotProduct, abs_sub_comm (v ⬝ᵥ O p.1 p.2)]
      ring_nf
    rw [e]
    have h3 : (avg fun p : A × Fin n => ((v - w) ⬝ᵥ O p.1 p.2) ^ 2) ≤
        β ^ 2 * (4 * r * T + 2) := by
      refine (avg_mono fun p => vw _).trans ?_
      rw [avg_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := sq_O hn y0 Y O N hD hY h0 hw2
      linarith
    refine (avg_abs_le h3).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
  have a1 := abs_le.1 t1
  have a2 := abs_le.1 t2
  have a3 := abs_le.1 t3
  have a4 := abs_le.1 t4
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

include hn hD hY h0 hw2 D1 in
/-- The second moments of the output agree with those of the tree. -/
lemma compare_sq (B5 : r * w2 ≤ τ / 2) (B6 : √D * √(16 * r * T + 2) ≤ τ / 2)
    (a : Fin r → ℝ) :
    |(avg fun i => (a ⬝ᵥ y0 i) ^ 2) - avg fun p : A × Fin n => (a ⬝ᵥ O p.1 p.2) ^ 2| ≤
      τ * (a ⬝ᵥ a) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have aa : 0 ≤ a ⬝ᵥ a := dot_nonneg' a
  have t1 : |(avg fun i => (a ⬝ᵥ y0 i) ^ 2) -
      avg fun p : A × Fin n => (a ⬝ᵥ Y p.1 p.2) ^ 2| ≤ r * w2 * (a ⬝ᵥ a) := by
    rw [avg_prod fun α i => (a ⬝ᵥ Y α i) ^ 2]
    have e : (avg fun i => (a ⬝ᵥ y0 i) ^ 2) = avg fun _ : A => avg fun i => (a ⬝ᵥ y0 i) ^ 2 :=
      (avg_const _).symm
    rw [e, ← avg_sub]
    refine (abs_avg_le _).trans (avg_le fun α => ?_)
    rw [← quad_mstat, ← quad_mstat]
    refine quad_close (fun k l => ?_) a
    rw [of_apply, of_apply, abs_sub_comm]
    exact (hY α).2 k l
  have t2 : |(avg fun p : A × Fin n => (a ⬝ᵥ Y p.1 p.2) ^ 2) -
      avg fun p : A × Fin n => (a ⬝ᵥ O p.1 p.2) ^ 2| ≤
      (a ⬝ᵥ a) * (√D * √(16 * r * T + 2)) := by
    rw [← avg_sub]
    refine (abs_avg_le _).trans ?_
    have e : (fun p : A × Fin n => |(a ⬝ᵥ Y p.1 p.2) ^ 2 - (a ⬝ᵥ O p.1 p.2) ^ 2|) =
        fun p => |(a ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)) * (a ⬝ᵥ (O p.1 p.2 + Y p.1 p.2))| := by
      funext p
      rw [dotProduct_sub, dotProduct_add, abs_sub_comm]
      ring_nf
    rw [e]
    have h1 : (avg fun p : A × Fin n => (a ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)) ^ 2) ≤
        (a ⬝ᵥ a) * D := by
      refine (avg_mono fun p => dot_sq _ _).trans ?_
      rw [avg_mul_left]
      exact mul_le_mul_of_nonneg_left hD aa
    have h2 : (avg fun p : A × Fin n => (a ⬝ᵥ (O p.1 p.2 + Y p.1 p.2)) ^ 2) ≤
        (a ⬝ᵥ a) * (16 * r * T + 2) := by
      refine (avg_mono fun p => dot_sq _ _).trans ?_
      rw [avg_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ aa
      have h : ∀ p : A × Fin n, (O p.1 p.2 + Y p.1 p.2) ⬝ᵥ (O p.1 p.2 + Y p.1 p.2) ≤
          8 * (Y p.1 p.2 ⬝ᵥ Y p.1 p.2) +
          2 * ((O p.1 p.2 - Y p.1 p.2) ⬝ᵥ (O p.1 p.2 - Y p.1 p.2)) := by
        intro p
        have e : O p.1 p.2 + Y p.1 p.2 =
            (2 : ℝ) • Y p.1 p.2 + (O p.1 p.2 - Y p.1 p.2) := by
          rw [two_smul]; abel
        have h3 := dot_add_le ((2 : ℝ) • Y p.1 p.2) (O p.1 p.2 - Y p.1 p.2)
        rw [← e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h3
        linarith
      refine (avg_mono h).trans ?_
      rw [avg_add, avg_mul_left, avg_mul_left]
      have h3 := sq_Y hn y0 Y N hY h0 hw2
      linarith
    refine (avg_abs_mul_le h1 h2).trans_eq ?_
    rw [Real.sqrt_mul aa, Real.sqrt_mul aa]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt aa]
  have a1 := abs_le.1 t1
  have a2 := abs_le.1 t2
  have b1 := mul_le_mul_of_nonneg_right B5 aa
  have b2 := mul_le_mul_of_nonneg_left B6 aa
  have b3 : (a ⬝ᵥ a) * (τ / 2) = τ / 2 * (a ⬝ᵥ a) := mul_comm _ _
  have b4 : τ * (a ⬝ᵥ a) = τ / 2 * (a ⬝ᵥ a) + τ / 2 * (a ⬝ᵥ a) := by ring
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end compare

/-! ### The node averages at all frequencies -/

/-- The variance factor of one increment changes slowly with the frequency. -/
lemma lam_close {M : Matrix (Fin r) (Fin r) ℝ} (hs : Mᵀ = M) (h0 : ∀ a, 0 ≤ a ⬝ᵥ M *ᵥ a)
    (h1 : ∀ a, a ⬝ᵥ M *ᵥ a ≤ a ⬝ᵥ a) (v w : Fin r → ℝ) :
    |Real.exp (-(v ⬝ᵥ M *ᵥ v) / 2) - Real.exp (-(w ⬝ᵥ M *ᵥ w) / 2)| ≤
      √((v - w) ⬝ᵥ (v - w)) * √((v + w) ⬝ᵥ (v + w)) / 2 := by
  refine (exp_half_lip (h0 v) (h0 w)).trans (div_le_div_of_nonneg_right ?_ zero_le_two)
  obtain ⟨C, hC⟩ := psd_factor (psd_of_form hs h0)
  have form : ∀ x y : Fin r → ℝ, x ⬝ᵥ M *ᵥ y = (C *ᵥ x) ⬝ᵥ (C *ᵥ y) := by
    intro x y
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have sym : v ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ v := by
    rw [form, form, dotProduct_comm]
  have e : v ⬝ᵥ M *ᵥ v - w ⬝ᵥ M *ᵥ w = (v - w) ⬝ᵥ M *ᵥ (v + w) := by
    rw [sub_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, sym]; ring
  rw [e, form, ← Real.sqrt_mul (dot_nonneg' _)]
  refine Real.abs_le_sqrt ((dot_sq _ _).trans ?_)
  rw [← form, ← form]
  exact mul_le_mul (h1 _) (h1 _) (h0 _) (dot_nonneg' _)

/-- Accuracy at the points of a net gives accuracy at every bounded frequency. -/
lemma test_all (B R : ℕ → Matrix (Fin r) (Fin r) ℝ) (hm : 0 < m) (hb : 0 < b) (hn : 0 < n)
    (hsym : ∀ j, (R j)ᵀ = R j) (hpsd : ∀ j ≤ m, ∀ a, 0 ≤ a ⬝ᵥ R j *ᵥ a)
    (hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a)
    (hlast : R m = 1) {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 ≤ β) (N : Finset (Fin r → ℝ))
    (hN : ∀ v : Fin r → ℝ, v ⬝ᵥ v ≤ τ⁻¹ →
      ∃ w ∈ N, (v - w) ⬝ᵥ (v - w) ≤ β ^ 2 ∧ w ⬝ᵥ w ≤ r * τ⁻¹)
    (ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ)
    (hdev : ∀ (j : Fin m) (α : Leaf m b), ∀ w ∈ N, (avg fun i => ‖dev B R j α w (ξ i)‖) ≤ τ / 2)
    (hinc : ∀ (j : Fin m) (α : Leaf m b),
      (avg fun i => inc B j α (ξ i) ⬝ᵥ inc B j α (ξ i)) ≤ 2 * r)
    (B1 : β * √(2 * r) ≤ τ / 4) (B2 : β * √((2 + 2 * r) * τ⁻¹) ≤ τ / 4)
    (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ) (hv : v ⬝ᵥ v ≤ τ⁻¹) :
    (avg fun i => ‖dev B R j α v (ξ i)‖) ≤ τ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  obtain ⟨w, hw, h1, h2⟩ := hN v hv
  set M := qc R m (j.val + 1) - qc R m j.val with hM
  have Ms : Mᵀ = M := by
    rw [hM, transpose_sub, qc, qc, transpose_smul, transpose_smul, hsym, hsym]
  have Mb := fun a => increment_le hm hlast hpsd hmono j.2 a
  set lam := |Real.exp (-(v ⬝ᵥ M *ᵥ v) / 2) - Real.exp (-(w ⬝ᵥ M *ᵥ w) / 2)| with hlam
  have lam1 : lam ≤ τ / 4 := by
    have h3 := lam_close Ms (fun a => (Mb a).1) (fun a => (Mb a).2) v w
    have h4 : √((v - w) ⬝ᵥ (v - w)) ≤ β := by
      refine (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hβ)
    have h5 : (v + w) ⬝ᵥ (v + w) ≤ (2 + 2 * r) * τ⁻¹ := by
      refine (dot_add_le v w).trans ?_
      have e : ((2 : ℝ) + 2 * r) * τ⁻¹ = 2 * τ⁻¹ + 2 * (r * τ⁻¹) := by ring
      rw [e]
      linarith
    have h6 := mul_le_mul h4 (Real.sqrt_le_sqrt h5) (Real.sqrt_nonneg _) hβ
    have h7 : 0 ≤ τ / 4 := by positivity
    linarith
  set F : Fin b → Fin n → ℝ := fun a i => |(v - w) ⬝ᵥ inc B j (Function.update α j a) (ξ i)|
    with hF
  have each : ∀ a, avg (F a) ≤ τ / 4 := by
    intro a
    have h3 : (avg fun i => ((v - w) ⬝ᵥ inc B j (Function.update α j a) (ξ i)) ^ 2) ≤
        β ^ 2 * (2 * r) := by
      refine (avg_mono fun i => (dot_sq _ _).trans
        (mul_le_mul_of_nonneg_right h1 (dot_nonneg' _))).trans ?_
      rw [avg_mul_left]
      exact mul_le_mul_of_nonneg_left (hinc j _) (sq_nonneg _)
    refine (avg_abs_le h3).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
    exact B1
  have close : ∀ i, ‖dev B R j α v (ξ i)‖ ≤
      ‖dev B R j α w (ξ i)‖ + (b : ℝ)⁻¹ * ∑ a, F a i + lam := fun i =>
    dev_close B hb j α v w (ξ i)
  refine (avg_mono close).trans ?_
  rw [avg_add, avg_add, avg_const, avg_mul_left, avg_sum]
  have s : (b : ℝ)⁻¹ * ∑ a, avg (F a) ≤ τ / 4 := by
    have h3 : avg (fun a => avg (F a)) ≤ τ / 4 := avg_le each
    rwa [avg, Fintype.card_fin] at h3
  have h4 := hdev j α w hw
  linarith

/-! ### The end of the argument -/

lemma memLp_rowLaw (y : Matrix (Fin n) (Fin r) ℝ) (hn : 0 < n) :
    MemLp (fun x => x) 2 (rowLaw y) := by
  have := unif_prob hn
  unfold rowLaw
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_of_countable _).aemeasurable).2 ?_
  exact MemLp.of_discrete

lemma integral_rows (y : Matrix (Fin n) (Fin r) ℝ) {f : (Fin r → ℝ) → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(rowLaw y) = avg fun i => f (y i) := by
  rw [rowLaw, integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    integral_unif, avg, Fintype.card_fin]

/-- An accurate tree places the law of the output near the region. -/
lemma finish {u ε τ e σ : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m) (hb : 0 < b) (hn : 0 < n)
    (hcells : ∀ (κ : Measure (Rows r (m + 1))) (ν : Measure (Fin r → ℝ)) S,
      Cell r m 0 e u (6 * r * (m + 1)) τ κ (κ.map (out u)) S → IsProbabilityMeasure ν →
      MemLp (fun y => y) 2 ν →
      (∀ a : Fin r → ℝ,
        |∫ y, (a ⬝ᵥ y) ^ 2 ∂ν - ∫ x, (a ⬝ᵥ out u x) ^ 2 ∂κ| ≤ τ * (a ⬝ᵥ a)) →
      (∀ (v : Fin r → ℝ) (θ : ℝ), θ = 0 ∨ θ = -(Real.pi / 2) → v ⬝ᵥ v ≤ τ⁻¹ →
        |∫ y, Real.cos (θ + v ⬝ᵥ y) ∂ν - ∫ x, Real.cos (θ + v ⬝ᵥ out u x) ∂κ| ≤ τ) →
      ∃ S' D, Schedule (m + 1) S' ∧ Delayed (m + 1) S' 1 D ∧
        W2 ν (outputLaw (m + 1) S' u D) ≤ ENNReal.ofReal ε)
    {d : Type} [Fintype d] (U : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ)
    (H Q : Matrix d (Leaf m b × Fin r) ℝ) (B R : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ) (c h : ℝ) (h0 : 0 ≤ h) (hc : c ≠ 0)
    (hcn : h / (u ^ 2 * n) ≤ c ^ 2)
    (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hsym : ∀ j, (R j)ᵀ = R j)
    (hpsd : ∀ j ≤ m, ∀ a, 0 ≤ a ⬝ᵥ R j *ᵥ a)
    (hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a)
    (hstep : ∀ j < m, ∀ a : Fin r → ℝ, a ⬝ᵥ R (j + 1) *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a + σ * (a ⬝ᵥ a))
    (hlast : R m = 1) (he : σ + 3 / √(b : ℝ) ≤ e)
    (htest : ∀ (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ), v ⬝ᵥ v ≤ τ⁻¹ →
      (avg fun i => ‖dev B R j α v (ξ i)‖) ≤ τ)
    (hZ : ∀ (α : Leaf m b) (a : Fin r → ℝ),
      (avg fun i => (a ⬝ᵥ ∑ j : Fin m, inc B j α (ξ i)) ^ 2) ≤ (1 + τ) * (a ⬝ᵥ a))
    (hg : ∀ (j : Fin m) (α : Leaf m b),
      (avg fun i => inc B j α (ξ i) ⬝ᵥ inc B j α (ξ i)) ≤ 2 * r)
    (y0 : Matrix (Fin n) (Fin r) ℝ)
    (hsq : ∀ a : Fin r → ℝ, |(avg fun i => (a ⬝ᵥ y0 i) ^ 2) -
      avg fun p : Leaf m b × Fin n => (a ⬝ᵥ out u (Access.Arbor.row u U H Q B ξ c p)) ^ 2| ≤
        τ * (a ⬝ᵥ a))
    (hcos : ∀ (v : Fin r → ℝ) (t : Fin 2), v ⬝ᵥ v ≤ τ⁻¹ → |cstat y0 v (turn t) -
      avg fun p : Leaf m b × Fin n =>
        Real.cos (turn t + v ⬝ᵥ out u (Access.Arbor.row u U H Q B ξ c p))| ≤ τ) :
    ∃ ν ∈ outputs r u, W2 (rowLaw y0) ν ≤ ENNReal.ofReal ε := by
  have htest' : ∀ (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ), v ⬝ᵥ v ≤ τ⁻¹ →
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(b : ℂ)⁻¹ * ∑ a : Fin b,
          Complex.exp ((v ⬝ᵥ inc B j (Function.update α j a) (ξ i) : ℝ) * Complex.I) -
          (Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) : ℂ)‖ ≤ τ := by
    intro j α v hv
    have h1 := htest j α v hv
    rw [avg, Fintype.card_fin] at h1
    exact h1
  have hZ' : ∀ (α : Leaf m b) (a : Fin r → ℝ),
      (n : ℝ)⁻¹ * ∑ i, (a ⬝ᵥ ∑ j : Fin m, inc B j α (ξ i)) ^ 2 ≤ (1 + τ) * (a ⬝ᵥ a) := by
    intro α a
    have h1 := hZ α a
    rwa [avg, Fintype.card_fin] at h1
  have hg' : ∀ (j : Fin m) (α : Leaf m b),
      (n : ℝ)⁻¹ * ∑ i, ∑ k, inc B j α (ξ i) k ^ 2 ≤ 2 * r := by
    intro j α
    have h1 := hg j α
    rw [avg, Fintype.card_fin] at h1
    have e : ∀ i, (∑ k, inc B j α (ξ i) k ^ 2) = inc B j α (ξ i) ⬝ᵥ inc B j α (ξ i) :=
      fun i => Finset.sum_congr rfl fun k _ => sq _
    simpa only [e] using h1
  have cell := cell_tree u U H Q B ξ c hm hb hn h0 hτ hc hcn hU hH hQ hsym hpsd hmono hstep
    hlast htest' hZ' hg'
  have cell' : Cell r m 0 e u (6 * r * (m + 1)) τ (Access.Arbor.law u U H Q B ξ c)
      ((Access.Arbor.law u U H Q B ξ c).map (out u)) (sched R m) :=
    { cell with
      late := fun i hi a => (cell.late i hi a).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (dot_nonneg' a))) }
  have mean : ∀ f : Rows r (m + 1) → ℝ, Measurable f →
      ∫ x, f x ∂(Access.Arbor.law u U H Q B ξ c) =
        avg fun p : Leaf m b × Fin n => f (Access.Arbor.row u U H Q B ξ c p) :=
    fun f hf => integral_law u U H Q B ξ c hf
  obtain ⟨S', D, hS, hD, hW⟩ := hcells _ (rowLaw y0) _ cell' (rowLaw_prob hn y0)
    (memLp_rowLaw y0 hn) (fun a => by
      have m1 : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by
        unfold dotProduct; fun_prop
      have m2 : Measurable fun x : Rows r (m + 1) => (a ⬝ᵥ out u x) ^ 2 :=
        m1.comp (measurable_out u)
      rw [integral_rows y0 m1, mean _ m2]
      exact hsq a) (fun v θ hθ hv => by
      have m1 : Measurable fun y : Fin r → ℝ => Real.cos (θ + v ⬝ᵥ y) := by
        unfold dotProduct; fun_prop
      have m2 : Measurable fun x : Rows r (m + 1) => Real.cos (θ + v ⬝ᵥ out u x) :=
        m1.comp (measurable_out u)
      rw [integral_rows y0 m1, mean _ m2]
      obtain ⟨t, ht⟩ : ∃ t, θ = turn t := by
        rcases hθ with rfl | rfl
        · exact ⟨0, by simp [turn]⟩
        · exact ⟨1, by simp [turn]⟩
      rw [ht]
      exact hcos v t hv)
  exact ⟨_, ⟨m + 1, S', D, hS, hD, rfl⟩, hW⟩

end Access.Steady

#print axioms Access.Steady.compare_cos
#print axioms Access.Steady.compare_sq
#print axioms Access.Steady.test_all
#print axioms Access.Steady.finish
