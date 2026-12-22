import Nodes
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! All leaves of the tree can satisfy an event at the same time. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Access.Grove

variable {E : Type*} [MeasurableSpace E]

/-- Jensen's inequality for powers. -/
lemma pow_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (k : ℕ) : (∫⁻ x, f x ∂μ) ^ k ≤ ∫⁻ x, f x ^ k ∂μ := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · have hk' : (1 : ℝ) < k := by exact_mod_cast hk
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hk')
      hf.aemeasurable (g := fun _ => 1) aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h1
    calc _ ≤ ((∫⁻ x, f x ^ (k : ℝ) ∂μ) ^ (1 / (k : ℝ))) ^ k := pow_le_pow_left' h1 k
      _ = _ := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div,
            inv_mul_cancel₀ (by positivity), ENNReal.rpow_one]
          simp_rw [ENNReal.rpow_natCast]
  · interval_cases k <;> simp

variable {m b : ℕ}

/-- The labels in the subtree of a first letter, with the first node. -/
def graft (x : Fin b × Option (Site m b)) : Site (m + 1) b :=
  match x with
  | (a, none) => (0, Fin.cons a.castSucc fun _ => Fin.last b)
  | (a, some s) => (s.1.succ, Fin.cons a.castSucc s.2)

lemma graft_injective : Function.Injective (graft : Fin b × Option (Site m b) → _) := by
  rintro ⟨a, x⟩ ⟨a', x'⟩ h
  have h0 : a = a' := by
    have h1 := congrFun (congrArg Prod.snd h) 0
    rcases x with _ | s <;> rcases x' with _ | s' <;>
      exact Fin.castSucc_injective b (by simpa [graft] using h1)
  subst h0
  rcases x with _ | ⟨i, w⟩ <;> rcases x' with _ | ⟨i', w'⟩
  · rfl
  · exact absurd (congrArg Prod.fst h) (Fin.succ_ne_zero _).symm
  · exact absurd (congrArg Prod.fst h) (Fin.succ_ne_zero _)
  · have h1 : i = i' := Fin.succ_injective _ (congrArg Prod.fst h)
    have h2 : w = w' := funext fun k => by
      have h3 := congrFun (congrArg Prod.snd h) k.succ
      simpa [graft] using h3
    rw [h1, h2]

lemma site_zero (a : Fin b) (α : Leaf m b) :
    site (Fin.cons a α : Leaf (m + 1) b) 0 = graft (a, none) := by
  refine Prod.ext rfl (funext fun k => ?_)
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [site, stem, graft]
  · simp [site, stem, graft, Fin.succ_ne_zero]

lemma site_succ (a : Fin b) (α : Leaf m b) (i : Fin m) :
    site (Fin.cons a α : Leaf (m + 1) b) i.succ = graft (a, some (site α i)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [site, stem, graft]
  · simp [site, stem, graft, Fin.succ_le_succ_iff]

omit [MeasurableSpace E] in
lemma path_cons (ω : Site (m + 1) b → E) (a : Fin b) (α : Leaf m b) :
    path ω (Fin.cons a α : Leaf (m + 1) b) =
      Fin.cons (ω (graft (a, none))) (path (fun s => ω (graft (a, some s))) α) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [path, site_zero, Fin.cons_zero]
  · simp only [path, site_succ, Fin.cons_succ]

/-- The subtrees of the first letters are independent. -/
lemma graft_law (ν : Measure E) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Site (m + 1) b => ν).map (fun ω a o => ω (graft (a, o))) =
      Measure.pi fun _ : Fin b => Measure.pi fun _ : Option (Site m b) => ν := by
  have h1 := pi_comp ν (graft_injective (m := m) (b := b))
  have h2 := Measure.infinitePi_map_curry (ι := Fin b) (κ := Option (Site m b)) (X := E)
    (μ := fun _ _ => ν)
  simp only [Measure.infinitePi_eq_pi] at h2
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The first node and the rest of the subtree are independent. -/
lemma option_law {S : Type*} [Fintype S] (ν : Measure E) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Option S => ν).map (fun z => (z none, fun s => z (some s))) =
      ν.prod (Measure.pi fun _ : S => ν) := by
  refine (Measure.prod_eq_generateFrom (C := {s | MeasurableSet s})
    MeasurableSpace.generateFrom_measurableSet generateFrom_pi MeasurableSpace.isPiSystem_measurableSet
    isPiSystem_pi ν.toFiniteSpanningSetsIn
    (Measure.FiniteSpanningSetsIn.pi fun _ => ν.toFiniteSpanningSetsIn) ?_).symm
  rintro s hs _ ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  rw [Measure.map_apply (by fun_prop) (hs.prod (MeasurableSet.univ_pi ht')), Measure.pi_pi]
  have h3 : (fun z : Option S → E => (z none, fun s => z (some s))) ⁻¹' (s ×ˢ Set.univ.pi t) =
      Set.univ.pi fun o : Option S => o.elim s t := by
    ext z
    simp [Option.forall]
  rw [h3, Measure.pi_pi, Fintype.prod_option]
  rfl

lemma cons_law (ν : Measure E) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi fun _ : Fin m => ν)).map
      (fun p => (Fin.cons p.1 p.2 : Fin (m + 1) → E)) = Measure.pi fun _ : Fin (m + 1) => ν := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm.map_eq
  rw [← h1]
  congr 1
  funext p
  exact (Fin.insertNth_zero' p.1 p.2).symm

/-- **Leaves together.** The mean of a product over leaves is at least the product of the means. -/
theorem leaves (ν : Measure E) [IsProbabilityMeasure ν] :
    ∀ (m : ℕ) {F : (Fin m → E) → ℝ≥0∞}, Measurable F →
      (∫⁻ g, F g ∂(Measure.pi fun _ : Fin m => ν)) ^ b ^ m ≤
        ∫⁻ ω, ∏ α : Leaf m b, F (path ω α) ∂(Measure.pi fun _ : Site m b => ν)
  | 0, F, _ => by
      have h1 : ∀ g : Fin 0 → E, F g = F Fin.elim0 := fun g => by rw [Subsingleton.elim g Fin.elim0]
      simp_rw [h1]
      simp
  | m + 1, F, hF => by
      let G : (Option (Site m b) → E) → ℝ≥0∞ := fun z =>
        ∏ α : Leaf m b, F (Fin.cons (z none) (path (fun s => z (some s)) α))
      have mcons : Measurable fun p : E × (Fin m → E) => (Fin.cons p.1 p.2 : Fin (m + 1) → E) := by
        refine measurable_pi_iff.2 fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]; fun_prop
        · simp only [Fin.cons_succ]; fun_prop
      have mG2 : Measurable fun p : E × (Site m b → E) =>
          ∏ α : Leaf m b, F (Fin.cons p.1 (path p.2 α)) := by
        refine Finset.measurable_prod _ fun α _ => ?_
        have h := hF.comp (mcons.comp
          (measurable_fst.prodMk ((measurable_path (E := E) α).comp measurable_snd)))
        exact h
      have mo : Measurable fun z : Option (Site m b) → E => (z none, fun s => z (some s)) := by
        fun_prop
      have mG : Measurable G := mG2.comp mo
      have e1 : ∀ ω : Site (m + 1) b → E, ∏ α : Leaf (m + 1) b, F (path ω α) =
          ∏ a, G (fun o => ω (graft (a, o))) := fun ω => by
        rw [← Fintype.prod_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin b)
          (fun p => F (path ω (Fin.cons p.1 p.2 : Leaf (m + 1) b))) _ fun p => rfl,
          Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun α _ => by
          rw [path_cons]
      have mprod : Measurable fun z : Fin b → Option (Site m b) → E => ∏ a, G (z a) :=
        Finset.measurable_prod _ fun a _ => mG.comp (measurable_pi_apply a)
      simp_rw [e1]
      have mg : Measurable fun (ω : Site (m + 1) b → E) (a : Fin b) (o : Option (Site m b)) =>
          ω (graft (a, o)) := by fun_prop
      rw [← lintegral_map (f := fun z : Fin b → Option (Site m b) → E => ∏ a, G (z a)) mprod mg,
        graft_law,
        lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
          (fun (a : Fin b) (z : Fin b → Option (Site m b) → E) => G (z a))
          (iIndepFun_pi (X := fun _ : Fin b => G) fun _ => mG.aemeasurable)
          fun a => mG.comp (measurable_pi_apply a)]
      have e2 : ∀ a : Fin b, ∫⁻ z, G (z a) ∂(Measure.pi fun _ : Fin b =>
          Measure.pi fun _ : Option (Site m b) => ν) =
          ∫⁻ x, ∫⁻ ω, ∏ α : Leaf m b, F (Fin.cons x (path ω α))
            ∂(Measure.pi fun _ : Site m b => ν) ∂ν := fun a => by
        have h1 := (measurePreserving_eval
          (fun _ : Fin b => Measure.pi fun _ : Option (Site m b) => ν) a).lintegral_comp mG
        refine h1.trans ?_
        rw [← lintegral_prod (fun p : E × (Site m b → E) =>
          ∏ α : Leaf m b, F (Fin.cons p.1 (path p.2 α))) mG2.aemeasurable, ← option_law,
          lintegral_map mG2 mo]
      simp_rw [e2]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ b m, pow_mul]
      refine pow_le_pow_left' ?_ b
      have mF : ∀ x, Measurable fun g : Fin m → E => F (Fin.cons x g) := fun x =>
        hF.comp (mcons.comp measurable_prodMk_left)
      have mF2 : Measurable fun x => ∫⁻ g, F (Fin.cons x g) ∂(Measure.pi fun _ : Fin m => ν) :=
        (hF.comp mcons).lintegral_prod_right'
      calc _ = (∫⁻ x, ∫⁻ g, F (Fin.cons x g) ∂(Measure.pi fun _ : Fin m => ν) ∂ν) ^ b ^ m := by
            rw [← cons_law, lintegral_map hF mcons, lintegral_prod
              (fun p : E × (Fin m → E) => F (Fin.cons p.1 p.2)) (hF.comp mcons).aemeasurable]
        _ ≤ ∫⁻ x, (∫⁻ g, F (Fin.cons x g) ∂(Measure.pi fun _ : Fin m => ν)) ^ b ^ m ∂ν :=
            pow_lintegral ν mF2 _
        _ ≤ _ := lintegral_mono fun x => leaves ν m (mF x)

/-- All leaves lie in an event with at least the matching power of its probability. -/
theorem leaves_event (ν : Measure E) [IsProbabilityMeasure ν] {S : Set (Fin m → E)}
    (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin m => ν) S) ^ b ^ m ≤
      Measure.pi (fun _ : Site m b => ν) {ω | ∀ α : Leaf m b, path ω α ∈ S} := by
  have h1 := leaves (b := b) ν m (F := S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  refine h1.trans (le_of_eq ?_)
  have hm : MeasurableSet {ω : Site m b → E | ∀ α : Leaf m b, path ω α ∈ S} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun α => measurable_path α hS
  rw [← lintegral_indicator_one hm]
  refine lintegral_congr fun ω => ?_
  by_cases h : ∀ α : Leaf m b, path ω α ∈ S
  · rw [Set.indicator_of_mem (by exact h)]
    exact Finset.prod_eq_one fun α _ => by rw [Set.indicator_of_mem (h α)]; rfl
  · rw [Set.indicator_of_notMem (by exact h)]
    push Not at h
    obtain ⟨α, hα⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ α) (Set.indicator_of_notMem hα _)

end Access.Grove

#print axioms Access.Grove.leaves
#print axioms Access.Grove.leaves_event
