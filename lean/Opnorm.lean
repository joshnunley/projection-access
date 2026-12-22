import Rounding
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Opnorm.lean.
/-! An operator norm bound from exponential moments. Suppose that a random matrix has Gaussian exponential moments for
every fixed test matrix, with a variance that is itself random, bounded, and small on average over the rows and over the
columns. Then its operator norm is small except with exponentially small probability. The proof rounds the two test
vectors at random and pays for each grid vector with its own weight. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Simulate
variable {n d : ℕ}

theorem norm_grid_mean {c : ℝ} (hc : c ≠ 0) (u : Vc n) (hu : ‖u‖ ≤ 1) :
    Integrable (fun x : Fin n → ℤ => ‖grid c x‖ ^ 2) (rounds fun i => u i / c) ∧ ∫ x, ‖grid c x‖ ^ 2 ∂(rounds fun i => u i / c) ≤ 2 + c ^ 2 * n / 2 := by
  have h (i) := rounds_one (fun i => u i / c) i fun x => ((x:ℝ) - u i / c) ^ 2
  have e (x : Fin n → ℤ) : ‖grid c x - u‖ ^ 2 = ∑ i, c ^ 2 * ((x i : ℝ) - u i / c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (grid c x - u) i = c * ((x i : ℝ) - u i / c) := by simp [grid]; field_simp
    rw [this, Real.norm_eq_abs, sq_abs]; ring
  have i1 : Integrable (fun x : Fin n → ℤ => ‖grid c x - u‖ ^ 2) (rounds fun i => u i / c) := by
    simp_rw [e]; exact integrable_finsetSum _ fun i _ => (h i).1.const_mul _
  have h1 : ∫ x, ‖grid c x - u‖ ^ 2 ∂(rounds fun i => u i / c) ≤ c ^ 2 * n / 4 := by
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => (h i).1.const_mul _]
    calc _ ≤ ∑ _i : Fin n, c ^ 2 * (1 / 4) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_const_mul, (h i).2]
          exact mul_le_mul_of_nonneg_left (rnd_square _) (sq_nonneg c)
      _ = _ := by simp; ring
  have h2 (x : Fin n → ℤ) : ‖grid c x‖ ^ 2 ≤ 2 * ‖grid c x - u‖ ^ 2 + 2 := by
    have h3 : ‖grid c x‖ ≤ ‖grid c x - u‖ + 1 := by
      have := norm_add_le (grid c x - u) u
      rw [sub_add_cancel] at this; linarith
    nlinarith [norm_nonneg (grid c x), sq_nonneg (‖grid c x - u‖ - 1)]
  have i2 : Integrable (fun x : Fin n → ℤ => ‖grid c x‖ ^ 2) (rounds fun i => u i / c) := by
    refine ((i1.const_mul 2).add (integrable_const 2)).mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h2 x
  refine ⟨i2, (integral_mono i2 ((i1.const_mul 2).add (integrable_const 2)) h2).trans ?_⟩
  have : ∫ x, (2 * ‖grid c x - u‖ ^ 2 + 2) ∂(rounds fun i => u i / c) = 2 * ∫ x, ‖grid c x - u‖ ^ 2 ∂(rounds fun i => u i / c) + 2 := by
    rw [integral_add (i1.const_mul 2) (integrable_const 2), integral_const_mul]; simp
  exact this.le.trans (by linarith)

/-- Averages of an affine bound. -/
theorem average {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f p q : X → ℝ} {A B P Q : ℝ} (hB : 0 ≤ B) (hf : Integrable f μ) (hp : Integrable p μ)
    (hq : Integrable q μ) (h : ∀ x, f x ≤ A + p x + B * q x) (hP : ∫ x, p x ∂μ ≤ P) (hQ : ∫ x, q x ∂μ ≤ Q) : ∫ x, f x ∂μ ≤ A + P + B * Q := by
  have h1 : Integrable (fun x => A + p x) μ := (integrable_const A).add hp
  have h2 : Integrable (fun x => B * q x) μ := hq.const_mul B
  have h3 := integral_mono hf (h1.add h2) h
  have h4 : ∫ x, (A + p x + B * q x) ∂μ = A + ∫ x, p x ∂μ + B * ∫ x, q x ∂μ := by
    rw [integral_add h1 h2, integral_add (integrable_const A) hp, integral_const_mul]; simp
  have h5 := mul_le_mul_of_nonneg_left hQ hB
  refine (h3.trans h4.le).trans (by linarith)

/-- **From the grid to all vectors.** -/
theorem grid_bound {Δ : Mx n d} {S : Mx n d →L[ℝ] Mx n d} {C₁ β c l a c₁ L : ℝ} (hc : 0 < c) (hC : 0 ≤ C₁) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hS0 : ∀ b, 0 ≤ form S b)
    (hS1 : ∀ b, form S b ≤ C₁ * ‖b‖ ^ 2) (hrow : ∀ v : Vc d, ∑ i, form S (ten (unit i) v) ≤ β * ‖v‖ ^ 2) (hcol : ∀ u : Vc n, ∑ j, form S (ten u (unit j)) ≤ β * ‖u‖ ^ 2)
    (h : ∀ (x : Fin n → ℤ) (y : Fin d → ℤ), l * ⟪ten (grid c x) (grid c y), Δ⟫ - l ^ 2 / 2 * form S (ten (grid c x) (grid c y)) ≤ a + pen c₁ L x + pen c₁ L y)
    {u : Vc n} {v : Vc d} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    l * ⟪ten u v, Δ⟫ ≤ a + (n * c₁ + L * √n / c) + (d * c₁ + L * √d / c) + l ^ 2 / 2 * (2 * C₁ + c ^ 2 * β + c ^ 2 * β * (2 + c ^ 2 * n / 2)) := by
  have hc' := hc.ne'
  have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have hv2 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hl : 0 ≤ l ^ 2 / 2 := by positivity
  have q (x : Fin n → ℤ) (y : Fin d → ℤ) : form S (ten (grid c x) (grid c y)) ≤ 2 * C₁ + 4 * form S (ten (grid c x - u) v) + 4 * form S (ten (grid c x) (grid c y - v)) := by
    have e : ten (grid c x) (grid c y) = ten u v + (ten (grid c x - u) v + ten (grid c x) (grid c y - v)) := by
      rw [ten_sub_left, ten_sub_right]; abel
    have h1 := form_add_le hS0 (ten u v) (ten (grid c x - u) v + ten (grid c x) (grid c y - v))
    have h2 := form_add_le hS0 (ten (grid c x - u) v) (ten (grid c x) (grid c y - v))
    have h3 : form S (ten u v) ≤ C₁ := by
      refine (hS1 _).trans (mul_le_of_le_one_right hC ?_)
      rw [norm_ten]; exact mul_le_one₀ hu2 (sq_nonneg _) hv2
    rw [e]; linarith
  have p2 := pen_mean c₁ hc hL v hv
  have p1 := pen_mean c₁ hc hL u hu
  -- average over the second vector
  have s1 (x : Fin n → ℤ) : l * ⟪ten (grid c x) v, Δ⟫ ≤ (a + pen c₁ L x + l ^ 2 / 2 * (2 * C₁ + 4 * form S (ten (grid c x - u) v))) + (d * c₁ + L * √d / c) +
      (l ^ 2 / 2 * 4) * (c ^ 2 * (β * ‖grid c x‖ ^ 2) / 4) := by
    let f : Vc d →ₗ[ℝ] ℝ := { toFun := fun w => ⟪ten (grid c x) w, Δ⟫, map_add' := fun w w' => by rw [ten_add_right, inner_add_left], map_smul' := fun r w => by rw [ten_smul_right, real_inner_smul_left]; rfl }
    have g1 := grid_mean hc' v f
    have g2 := quad_right hS0 hc' (grid c x) v (hcol (grid c x))
    have m := average (by positivity : (0:ℝ) ≤ l ^ 2 / 2 * 4) (g1.1.const_mul l) p2.1 g2.1 (A := a + pen c₁ L x + l ^ 2 / 2 * (2 * C₁ + 4 * form S (ten (grid c x - u) v)))
      (fun y => by
        have h1 := h x y
        have h2 := mul_le_mul_of_nonneg_left (q x y) hl
        show l * ⟪ten (grid c x) (grid c y), Δ⟫ ≤ _
        linarith) p2.2 g2.2
    rwa [integral_const_mul, g1.2] at m
  -- average over the first vector
  let f : Vc n →ₗ[ℝ] ℝ := { toFun := fun w => ⟪ten w v, Δ⟫, map_add' := fun w w' => by rw [ten_add_left, inner_add_left], map_smul' := fun r w => by rw [ten_smul_left, real_inner_smul_left]; rfl }
  have g1 := grid_mean hc' u f
  have g2 := quad_left hS0 hc' u v (hrow v)
  have g3 := norm_grid_mean hc' u hu
  have b1 : c ^ 2 * (β * ‖v‖ ^ 2) / 4 ≤ c ^ 2 * β / 4 := by
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hβ hv2) (sq_nonneg c); linarith
  have g4 : ∫ x, (4 * form S (ten (grid c x - u) v) + c ^ 2 * β * ‖grid c x‖ ^ 2) ∂(rounds fun i => u i / c) ≤ c ^ 2 * β + c ^ 2 * β * (2 + c ^ 2 * n / 2) := by
    rw [integral_add (g2.1.const_mul 4) (g3.1.const_mul _), integral_const_mul, integral_const_mul]
    have b2 := mul_le_mul_of_nonneg_left g3.2 (mul_nonneg (sq_nonneg c) hβ)
    linarith [g2.2]
  have m := average hl (g1.1.const_mul l) p1.1 ((g2.1.const_mul 4).add (g3.1.const_mul (c ^ 2 * β))) (A := a + (d * c₁ + L * √d / c) + l ^ 2 / 2 * (2 * C₁))
    (fun x => by
      have h1 := s1 x
      show l * ⟪ten (grid c x) v, Δ⟫ ≤ _ + _ + l ^ 2 / 2 * (4 * form S (ten (grid c x - u) v) + c ^ 2 * β * ‖grid c x‖ ^ 2)
      linarith) p1.2 g4
  rw [integral_const_mul, g1.2] at m
  have : l * f u = l * ⟪ten u v, Δ⟫ := rfl
  rw [this] at m
  linarith
end Simulate
#print axioms Simulate.grid_bound
