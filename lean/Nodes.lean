import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! A regular tree whose nodes carry independent inputs. Nodes are labelled by a depth and a word.
Words of the tree avoid the last letter, so there are unused labels, which are harmless. -/

open MeasureTheory
open scoped ENNReal

namespace Access.Grove

variable {E : Type*} [MeasurableSpace E]

/-- Reading independent inputs at distinct places gives independent inputs. -/
lemma pi_comp {A κ : Type*} [Fintype A] [Fintype κ] (ν : Measure E) [IsProbabilityMeasure ν]
    {f : A → κ} (hf : Function.Injective f) :
    (Measure.pi fun _ : κ => ν).map (fun ω a => ω (f a)) = Measure.pi fun _ : A => ν := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  let t : κ → Set E := fun k => if h : ∃ a, f a = k then s h.choose else Set.univ
  have ht : ∀ a, t (f a) = s a := fun a => by
    have h : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [t, dif_pos h, hf h.choose_spec]
  have e1 : (fun (ω : κ → E) a => ω (f a)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h k => ?_, fun h a => by have := h (f a); rwa [ht] at this⟩
    by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [ht]; exact h a
    · simp only [t, dif_neg hk, Set.mem_univ]
  rw [e1, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.prod_image fun a _ b _ h => hf h]
  · exact Finset.prod_congr rfl fun a _ => by rw [ht]
  · intro k _ hk
    have h : ¬∃ a, f a = k := fun ⟨a, ha⟩ => hk (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
    simp only [t, dif_neg h, measure_univ]

variable {m b : ℕ}

/-- Labels of nodes. -/
abbrev Site (m b : ℕ) := Fin m × (Fin m → Fin (b + 1))

/-- Leaves. -/
abbrev Leaf (m b : ℕ) := Fin m → Fin b

/-- The first letters of a leaf, up to and including position `i`. -/
def stem (α : Leaf m b) (i : Fin m) : Fin m → Fin (b + 1) := fun k =>
  if k ≤ i then (α k).castSucc else Fin.last b

/-- The node of a leaf at step `i`. -/
def site (α : Leaf m b) (i : Fin m) : Site m b := (i, stem α i)

/-- The inputs along the path of a leaf. -/
def path (ω : Site m b → E) (α : Leaf m b) : Fin m → E := fun i => ω (site α i)

lemma measurable_path (α : Leaf m b) : Measurable fun ω : Site m b → E => path ω α := by
  unfold path; fun_prop

lemma stem_inj {α γ : Leaf m b} {i : Fin m} (h : stem α i = stem γ i) {k : Fin m} (hk : k ≤ i) :
    α k = γ k := by
  have h1 := congrFun h k
  simp only [stem, if_pos hk] at h1
  exact Fin.castSucc_injective b h1

lemma site_injective (α : Leaf m b) : Function.Injective (site α) := fun _ _ h =>
  congrArg Prod.fst h

lemma path_law (ν : Measure E) [IsProbabilityMeasure ν] (α : Leaf m b) :
    (Measure.pi fun _ : Site m b => ν).map (fun ω => path ω α) = Measure.pi fun _ : Fin m => ν :=
  pi_comp ν (site_injective α)

/-- Keep the first `j` inputs of `h` and take the others from `s`. -/
def mix {m : ℕ} {E : Type*} (j : ℕ) (h s : Fin m → E) : Fin m → E := fun i =>
  if i.1 < j then h i else s i

@[fun_prop] lemma measurable_mix (j : ℕ) :
    Measurable fun p : (Fin m → E) × (Fin m → E) => mix j p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold mix
  by_cases h : i.1 < j
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

omit [MeasurableSpace E] in
lemma mix_mix (j : ℕ) (h s t : Fin m → E) : mix j (mix j h s) t = mix j h t := by
  funext i; unfold mix; split_ifs <;> rfl

/-- Two leaves split after `j` steps. -/
def Splits (α γ : Leaf m b) (j : ℕ) : Prop :=
  (∀ i : Fin m, i.1 < j → α i = γ i) ∧ ∃ i : Fin m, i.1 = j ∧ α i ≠ γ i

omit [MeasurableSpace E] in
/-- Leaves which split after `j` steps share the first `j` inputs. -/
lemma path_mix {α γ : Leaf m b} {j : ℕ} (h : Splits α γ j) (ω : Site m b → E) :
    path ω γ = mix j (path ω α) (path ω γ) := by
  funext i
  unfold mix
  by_cases hi : i.1 < j
  · rw [if_pos hi]
    unfold path site
    congr 2
    funext k
    unfold stem
    by_cases hk : k ≤ i
    · rw [if_pos hk, if_pos hk, h.1 k (lt_of_le_of_lt hk hi)]
    · rw [if_neg hk, if_neg hk]
  · rw [if_neg hi]

/-- Two copies of the inputs, read from one family. -/
lemma bool_law (ν : Measure E) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Bool × Fin m => ν).map
      (fun x => ((fun i => x (false, i)), fun i => x (true, i))) =
      (Measure.pi fun _ : Fin m => ν).prod (Measure.pi fun _ : Fin m => ν) := by
  refine (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi (isPiSystem_pi)
    (isPiSystem_pi) (Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  rw [Measure.map_apply (by fun_prop)
    ((MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht')), Measure.pi_pi, Measure.pi_pi]
  have h3 : (fun x : Bool × Fin m → E => ((fun i => x (false, i)), fun i => x (true, i))) ⁻¹'
      (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi fun y : Bool × Fin m => if y.1 then t y.2 else s y.2 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      Prod.forall, Bool.forall_bool, if_true, Bool.false_eq_true, if_false]
  rw [h3, Measure.pi_pi, Fintype.prod_prod_type]
  simp [mul_comm]

/-- A mixture of two copies has the same law. -/
lemma mix_law (ν : Measure E) [IsProbabilityMeasure ν] (j : ℕ) :
    ((Measure.pi fun _ : Fin m => ν).prod (Measure.pi fun _ : Fin m => ν)).map
      (fun p => mix j p.1 p.2) = Measure.pi fun _ : Fin m => ν := by
  let f : Fin m → Bool × Fin m := fun i => (if i.1 < j then false else true, i)
  have hf : Function.Injective f := fun i i' h => congrArg Prod.snd h
  rw [← bool_law, Measure.map_map (by fun_prop) (by fun_prop), ← pi_comp ν hf]
  congr 1
  funext x i
  simp only [Function.comp_apply, mix, f]
  split_ifs <;> rfl

/-- Joint law of the inputs of two leaves. -/
lemma pair_law (ν : Measure E) [IsProbabilityMeasure ν] {α γ : Leaf m b} {j : ℕ}
    (h : Splits α γ j) :
    (Measure.pi fun _ : Site m b => ν).map (fun ω => (path ω α, path ω γ)) =
      ((Measure.pi fun _ : Fin m => ν).prod (Measure.pi fun _ : Fin m => ν)).map
        fun p => (p.1, mix j p.1 p.2) := by
  -- the second copy is read at unused labels before the split
  let g : Fin m → Site m b := fun i => if i.1 < j then (i, fun _ => Fin.last b) else site γ i
  let f : Bool × Fin m → Site m b := fun x => if x.1 then g x.2 else site α x.2
  have hfst : ∀ x, (f x).1 = x.2 := fun ⟨c, i⟩ => by
    cases c <;> simp only [f, g, site] <;> split_ifs <;> rfl
  have hne : ∀ i, g i ≠ site α i := fun i hi => by
    have h1 := congrArg Prod.snd hi
    simp only [g] at h1
    by_cases hij : i.1 < j
    · rw [if_pos hij] at h1
      have h2 := congrFun h1 i
      simp only [site, stem, le_refl, if_true] at h2
      exact absurd h2.symm (Fin.castSucc_lt_last _).ne
    · rw [if_neg hij] at h1
      obtain ⟨k, hk, hk'⟩ := h.2
      exact hk' (stem_inj h1.symm (Fin.le_def.2 (by omega)))
  have hf : Function.Injective f := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ hx
    have h1 : i = i' := by
      have := congrArg Prod.fst hx
      rwa [hfst, hfst] at this
    subst h1
    cases c <;> cases c'
    · rfl
    · exact absurd (by simpa [f] using hx.symm) (hne i)
    · exact absurd (by simpa [f] using hx) (hne i)
    · rfl
  have h1 := pi_comp ν hf
  have h2 := bool_law (m := m) ν
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext ω
  refine Prod.ext rfl ?_
  rw [path_mix h ω]
  funext i
  simp only [mix, Function.comp_apply, f, g, if_true, Bool.false_eq_true, if_false, path]
  split_ifs <;> rfl

end Access.Grove

#print axioms Access.Grove.pi_comp
#print axioms Access.Grove.pair_law
