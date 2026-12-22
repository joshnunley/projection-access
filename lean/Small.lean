import Replay

/-! Vectors of growing length that are negligible, or bounded, in root mean square. -/

open Matrix Filter Topology

namespace Access

/-- Mean of the products of the entries. -/
noncomputable def ip {n : ℕ} (a b : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * (a ⬝ᵥ b)

section ip
variable {n : ℕ} (a b c : Fin n → ℝ)

lemma ip_comm : ip a b = ip b a := by rw [ip, ip, dotProduct_comm]

lemma ip_nonneg : 0 ≤ ip a a := mul_nonneg (by positivity) (dot_nonneg' a)

lemma ip_sum : ip a a = (n : ℝ)⁻¹ * ∑ i, a i ^ 2 := by
  rw [ip, dotProduct]; congr 1; exact Finset.sum_congr rfl fun i _ => (sq _).symm

lemma ip_smul_self (t : ℝ) : ip (t • a) (t • a) = t ^ 2 * ip a a := by
  simp only [ip, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma ip_add_le : ip (a + b) (a + b) ≤ 2 * ip a a + 2 * ip b b := by
  have h := mul_le_mul_of_nonneg_left (dot_add_le a b) (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
  simp only [ip]; linarith

lemma ip_sq_le : ip a b ^ 2 ≤ ip a a * ip b b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [ip_sum, ip_sum, ip, mul_pow, dotProduct]
  calc (n : ℝ)⁻¹ ^ 2 * (∑ i, a i * b i) ^ 2 ≤
      (n : ℝ)⁻¹ ^ 2 * ((∑ i, a i ^ 2) * ∑ i, b i ^ 2) := by gcongr
    _ = _ := by ring

lemma ip_sub_left : ip (a - b) c = ip a c - ip b c := by
  simp only [ip, sub_dotProduct]; ring

lemma ip_sub_right : ip a (b - c) = ip a b - ip a c := by
  simp only [ip, dotProduct_sub]; ring

end ip

section calculus
variable {T : Type*} {l : Filter T} {n : T → ℕ}

/-- Negligible in root mean square. -/
def Small (l : Filter T) (a : ∀ t, Fin (n t) → ℝ) : Prop :=
  Tendsto (fun t => ip (a t) (a t)) l (𝓝 0)

/-- Bounded in root mean square. -/
def Tame (l : Filter T) (a : ∀ t, Fin (n t) → ℝ) : Prop := ∃ M, ∀ᶠ t in l, ip (a t) (a t) ≤ M

variable {a b a' b' : ∀ t, Fin (n t) → ℝ}

lemma small_of_le {f : T → ℝ} (h : ∀ᶠ t in l, ip (a t) (a t) ≤ f t) (hf : Tendsto f l (𝓝 0)) :
    Small l a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun _ => ip_nonneg _) h

lemma Small.congr (h : Small l a) (e : ∀ᶠ t in l, a t = b t) : Small l b :=
  Tendsto.congr' (by filter_upwards [e] with t ht; rw [ht]) h

lemma small_zero : Small l (fun t => (0 : Fin (n t) → ℝ)) := by
  simp only [Small, ip, zero_dotProduct, mul_zero]
  exact tendsto_const_nhds

lemma Small.add (ha : Small l a) (hb : Small l b) : Small l fun t => a t + b t := by
  refine small_of_le (Eventually.of_forall fun t => ip_add_le (a t) (b t)) ?_
  simpa using (ha.const_mul 2).add (hb.const_mul 2)

lemma Small.smul (ha : Small l a) {c : T → ℝ} {C : ℝ} (hc : Tendsto c l (𝓝 C)) :
    Small l fun t => c t • a t := by
  refine small_of_le (Eventually.of_forall fun t => (ip_smul_self (a t) (c t)).le) ?_
  simpa using (hc.pow 2).mul ha

lemma Small.neg (ha : Small l a) : Small l fun t => -a t := by
  have h := ha.smul (tendsto_const_nhds (x := (-1 : ℝ)))
  exact h.congr (Eventually.of_forall fun _ => by simp)

lemma Small.sub (ha : Small l a) (hb : Small l b) : Small l fun t => a t - b t :=
  (ha.add hb.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)

lemma Small.sum {ι : Type*} {s : Finset ι} {a : ι → ∀ t, Fin (n t) → ℝ}
    (h : ∀ i ∈ s, Small l (a i)) : Small l fun t => ∑ i ∈ s, a i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h1.congr (Eventually.of_forall fun t => ?_)
    exact (Finset.sum_insert (f := fun i => a i t) hi).symm

lemma Tame.smul_small (hb : Tame l b) {c : T → ℝ} (hc : Tendsto c l (𝓝 0)) :
    Small l fun t => c t • b t := by
  obtain ⟨M, hM⟩ := hb
  refine small_of_le (f := fun t => c t ^ 2 * M) ?_ (by simpa using (hc.pow 2).mul_const M)
  filter_upwards [hM] with t ht
  rw [ip_smul_self]
  gcongr

lemma tame_of_tendsto {x : ℝ} (h : Tendsto (fun t => ip (a t) (a t)) l (𝓝 x)) : Tame l a :=
  ⟨x + 1, (h.eventually_lt_const (lt_add_one x)).mono fun _ h => h.le⟩

lemma Small.tame (h : Small l a) : Tame l a := tame_of_tendsto h

lemma Tame.of_near (hb : Tame l b) (h : Small l fun t => a t - b t) : Tame l a := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨M', hM'⟩ := h.tame
  refine ⟨2 * M' + 2 * M, ?_⟩
  filter_upwards [hM, hM'] with t h1 h2
  have h3 := ip_add_le (a t - b t) (b t)
  rw [sub_add_cancel] at h3
  linarith

lemma small_ip (ha : Small l a) (hb : Tame l b) : Tendsto (fun t => ip (a t) (b t)) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  have h1 : Tendsto (fun t => ip (a t) (b t) ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t => ip (a t) (a t) * M) l (𝓝 0) by simpa using ha.mul_const M)
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [hM] with t ht
    exact (ip_sq_le _ _).trans (mul_le_mul_of_nonneg_left ht (ip_nonneg _))
  have h2 := h1.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-- Means of products only depend on the vectors up to negligible errors. -/
lemma ip_near (ha : Small l fun t => a t - a' t) (ha' : Tame l a')
    (hb : Small l fun t => b t - b' t) (hb' : Tame l b') {x : ℝ}
    (h : Tendsto (fun t => ip (a' t) (b' t)) l (𝓝 x)) :
    Tendsto (fun t => ip (a t) (b t)) l (𝓝 x) := by
  have h1 := small_ip ha (hb'.of_near hb)
  have h2 := small_ip hb ha'
  have h3 := (h1.add h2).add h
  simp only [zero_add] at h3
  refine h3.congr fun t => ?_
  rw [ip_sub_left, ip_sub_left, ip_comm (b t), ip_comm (b' t)]; ring

end calculus

/-- A bounded uniformly continuous function changes little in mean square. -/
lemma uniform_sq {K : ℕ} {φ : Datum K → ℝ} (hc : UniformContinuous φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ s x y, (φ (s, x) - φ (s, y)) ^ 2 ≤ ε + C * ∑ l, (x l - y l) ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hc (√ε) (Real.sqrt_pos.2 hε)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  refine ⟨(2 * M) ^ 2 / δ ^ 2, by positivity, fun s x y => ?_⟩
  have h0 : ∀ l, 0 ≤ (x l - y l) ^ 2 := fun l => sq_nonneg _
  by_cases hd : dist x y < δ
  · have h1 : dist (φ (s, x)) (φ (s, y)) < √ε := h (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hd)
    rw [Real.dist_eq] at h1
    have h2 : (φ (s, x) - φ (s, y)) ^ 2 ≤ ε := by
      rw [← sq_abs, ← Real.sq_sqrt hε.le]
      exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    have h3 : 0 ≤ (2 * M) ^ 2 / δ ^ 2 * ∑ l, (x l - y l) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => h0 l)
    linarith
  · obtain ⟨l, hl⟩ : ∃ l, δ ≤ dist (x l) (y l) := by
      by_contra hcon
      push Not at hcon
      exact hd ((dist_pi_lt_iff hδ).2 hcon)
    rw [Real.dist_eq] at hl
    have h1 : δ ^ 2 ≤ ∑ l, (x l - y l) ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => h0 l) (Finset.mem_univ l))
      rw [← sq_abs (x l - y l)]
      exact pow_le_pow_left₀ hδ.le hl 2
    have h2 : (φ (s, x) - φ (s, y)) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      linarith [hM (s, x), hM (s, y)]
    have h3 : (2 * M) ^ 2 ≤ (2 * M) ^ 2 / δ ^ 2 * ∑ l, (x l - y l) ^ 2 := by
      calc (2 * M) ^ 2 = (2 * M) ^ 2 / δ ^ 2 * δ ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    linarith

end Access

#print axioms Access.ip_near
#print axioms Access.uniform_sq
