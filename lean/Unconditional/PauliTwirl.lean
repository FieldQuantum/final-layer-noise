import Unconditional.LightCone
import Unconditional.LayerInput
import Unconditional.Backward
import Unconditional.Schedules
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Concrete single-qubit and two-qubit Haar Pauli-twirl identities,
last-gate rotation absorption on arbitrary proper gate lists,
the `HaarPass` witness for serialized terminal circuits, and explicit
non-vacuity witnesses for `LayerInput 0` and `Round`. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section

/-! ### 1. Explicit non-vacuity witnesses -/

/-- `LayerInput 0 loss 1` is inhabited with `V = Empty`, `t = 0`, `e = fun _ => none`. -/
theorem layerInput_zero_inhabited (loss : ℝ) : LayerInput 0 loss 1 := by
  let ψ : Unit → Config Empty → Unit → ℂ := fun _ _ _ => 1
  let z : Unit → Unit → ℝ := fun _ _ => 1
  let f : Unit → ℕ → Word Empty → ℝ :=
    fun _ _ p => ∫ u, measuredSquare ψ (z ()) p u ∂(Measure.dirac ())
  have hrun : LayerInput 0 loss
      (∑ d : Unit, ∑ p : Word Empty, selected (∅ : Finset Empty) Fin.elim0 {∅} p * f d 0 p) := by
    refine LayerInput.run (V := Empty) (A := Unit) (Ξ := Unit) (D := Unit)
      (Measure.dirac ()) ψ ?_ z ?_ ?_ Empty.elim ∅ (fun _ => none) 0
      (fun j hj => by omega) (fun j hj => by omega) Fin.elim0 (fun i => i.elim0)
      (fun _ => {∅}) f (fun _ j hj => by omega) (fun _ _ => rfl)
      Fin.elim0 (by simp) (fun i => i.elim0)
    · intro _; simp [ψ]
    · intro _ _; simp [z]
    · intro _ _
      exact (integrable_const (μ := Measure.dirac ()) (1 : ℝ)).mono'
        (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => by
          haveI : Unique (Word Empty) := ⟨⟨Empty.elim⟩, fun p => funext fun x => x.elim⟩
          haveI : Unique (Config Empty) := ⟨⟨Empty.elim⟩, fun x => funext fun y => y.elim⟩
          simp [measuredSquare, form, reduced, stringEntry, ψ, z])
  have heq : (∑ d : Unit, ∑ p : Word Empty,
      selected (∅ : Finset Empty) Fin.elim0 {∅} p * f d 0 p) = 1 := by
    haveI : Unique (Word Empty) := ⟨⟨Empty.elim⟩, fun p => funext fun x => x.elim⟩
    haveI : Unique (Config Empty) := ⟨⟨Empty.elim⟩, fun x => funext fun y => y.elim⟩
    have hs : wordSupport (Empty.elim : Word Empty) = ∅ := by
      ext x; exact x.elim
    have hh : hitsAll (Fin.elim0 : Fin 0 → Set (Set Empty)) ∅ := fun i => i.elim0
    have hr : relaxed (∅ : Finset Empty) Empty.elim = 1 := by
      simp [relaxed]
    have hsel : selected (∅ : Finset Empty) Fin.elim0 {∅} Empty.elim = 1 := by
      simp [selected, hs, hh, hr]
    have hf0 : f () 0 Empty.elim = 1 := by
      simp [f, measuredSquare, form, reduced, stringEntry, ψ, z]
    rw [Finset.sum_eq_single () (fun b _ hb => absurd (Subsingleton.elim b ()) hb) (fun h => absurd (mem_univ _) h)]
    rw [Finset.sum_eq_single Empty.elim (fun b _ hb => absurd (funext fun x => x.elim) hb) (fun h => absurd (mem_univ _) h)]
    rw [hsel, hf0, mul_one]
  rwa [heq] at hrun

/-- `Round` is inhabited on a concrete `2 × 2` grid rectangle. -/
theorem round_grid2_inhabited : Nonempty (Round (grid 2)) := by
  let e0 : Edge := ((0, 0), (1, 0))
  let e1 : Edge := ((0, 1), (1, 1))
  let e2 : Edge := ((0, 0), (0, 1))
  let e3 : Edge := ((1, 0), (1, 1))
  let E : Finset Edge := {e0, e1, e2, e3}
  have hlink : ∀ x ∈ grid 2, linked side (grid 2) x (0, 0) := by
    intro x hx f hf
    have h00 : (0, 0) ∈ grid 2 := by simp [grid]
    have h10 : (1, 0) ∈ grid 2 := by simp [grid]
    have h01 : (0, 1) ∈ grid 2 := by simp [grid]
    have h11 : (1, 1) ∈ grid 2 := by simp [grid]
    have s1 : side (1, 0) (0, 0) := by simp [side, touch]
    have s2 : side (0, 1) (0, 0) := by simp [side, touch]
    have s3 : side (1, 1) (1, 0) := by simp [side, touch]
    rcases x with ⟨a, b⟩
    rcases grid_mem.mp hx with ⟨ha, hb⟩
    interval_cases a <;> interval_cases b
    · rfl
    · exact hf _ h01 _ h00 s2
    · exact hf _ h10 _ h00 s1
    · exact (hf _ h11 _ h10 s3).trans (hf _ h10 _ h00 s1)
  refine ⟨⟨[], E, {(0, 0)}, 4, fun t => match t with | 0 => e0 | 1 => e1 | 2 => e2 | _ => e3,
    ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨?_, fun x hx => ⟨(0, 0), mem_singleton_self _, hlink x hx⟩⟩
    intro ⟨a, b⟩ hx ⟨c, d⟩ hy hne hs
    rcases grid_mem.mp hx with ⟨ha, hb⟩
    rcases grid_mem.mp hy with ⟨hc, hd⟩
    simp only [side, touch] at hs
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
      simp_all [E, e0, e1, e2, e3]
  · intro p _; simp
  · intro p hp
    simp only [E, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
  · intro x
    calc (incident E x).card ≤ E.card := card_le_card (filter_subset _ _)
      _ ≤ 4 := by decide

/-! ### 2. Measure-splitting helpers for finite product spaces -/

private theorem int_of_bound {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {f : α → E}
    (hm : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hm (Filter.Eventually.of_forall hC)

private theorem integral_pi_split {ι α : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) (f : (ι → α) → ℝ) (hf : Integrable f (Measure.pi μ)) :
    (∫ u, f u ∂Measure.pi μ) =
      ∫ r : {i : ι // i ≠ i₀} → α, ∫ a : α,
        f (fun i => if h : i = i₀ then a else r ⟨i, h⟩)
        ∂μ i₀ ∂Measure.pi (fun i : {i : ι // i ≠ i₀} => μ i.1) := by
  let p : ι → Prop := fun i => i = i₀
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p
  let ν₀ : Measure ({i : ι // p i} → α) :=
    @Measure.pi {i : ι // p i} (fun _ => α) (Subtype.fintype p) (fun _ => inferInstance)
      (fun i => μ i.1)
  let ν₁ : Measure ({i : ι // ¬ p i} → α) := Measure.pi (fun i => μ i.1)
  haveI : IsProbabilityMeasure ν₀ := by
    letI : Fintype {i : ι // p i} := Subtype.fintype p
    exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let e2 : ({i : ι // p i} → α) ≃ᵐ α :=
    { toFun := fun g => g ⟨i₀, rfl⟩
      invFun := fun a _ => a
      left_inv := fun g => funext fun ⟨i, hi⟩ => by cases hi; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun _ => measurable_id }
  let e3 := e2.prodCongr (MeasurableEquiv.refl ({i : ι // ¬ p i} → α))
  let e := (e1.trans e3).trans MeasurableEquiv.prodComm
  have mp1 : MeasurePreserving e1 (Measure.pi μ) (ν₀.prod ν₁) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  have mp2 : MeasurePreserving e2 ν₀ (μ i₀) := by
    refine ⟨e2.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply e2.measurable hs]
    letI : Fintype {i : ι // p i} := Subtype.fintype p
    have hpre : e2 ⁻¹' s = Set.univ.pi (fun _ : {i : ι // p i} => s) := by
      ext g; simp only [Set.mem_preimage, Set.mem_univ_pi, e2, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      exact ⟨fun h ⟨i, hi⟩ => by cases hi; exact h, fun h => h ⟨i₀, rfl⟩⟩
    rw [hpre, Measure.pi_pi, Finset.prod_eq_single ⟨i₀, rfl⟩]
    · intro ⟨i, hi⟩ _ hne; exact absurd (Subtype.ext hi) hne
    · intro h; exact absurd (mem_univ _) h
  have mp3 : MeasurePreserving e3 (ν₀.prod ν₁) ((μ i₀).prod ν₁) :=
    mp2.prod (MeasurePreserving.id ν₁)
  have mp : MeasurePreserving e (Measure.pi μ) (ν₁.prod (μ i₀)) :=
    (Measure.measurePreserving_swap (μ := μ i₀) (ν := ν₁)).comp (mp3.comp mp1)
  have hmap_symm : Measure.map e.symm (ν₁.prod (μ i₀)) = Measure.pi μ := by
    rw [← mp.map_eq, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hf' : Integrable (f ∘ e.symm) (ν₁.prod (μ i₀)) := by
    refine (integrable_map_measure ?_ e.symm.measurable.aemeasurable).mp ?_
    · rw [hmap_symm]; exact hf.aestronglyMeasurable
    · rw [hmap_symm]; exact hf
  have heq : (∫ u, f u ∂Measure.pi μ) = ∫ q, (f ∘ e.symm) q ∂(ν₁.prod (μ i₀)) := by
    rw [← mp.integral_comp']
    congr 1; funext u; simp
  rw [heq, integral_prod _ hf']
  have he_symm : ∀ (r : {i : ι // i ≠ i₀} → α) (a : α),
      e.symm (r, a) = fun i => if h : i = i₀ then a else r ⟨i, h⟩ := by
    intro r a; apply e.injective
    rw [MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · funext ⟨i, hi⟩
      change r ⟨i, hi⟩ = if h : i = i₀ then a else r ⟨i, h⟩
      split_ifs with h
      · exact absurd h hi
      · rfl
    · change a = if h : i₀ = i₀ then a else r ⟨i₀, h⟩
      split_ifs with h
      · rfl
      · exact absurd rfl h
  apply integral_congr_ae; filter_upwards with r
  apply integral_congr_ae; filter_upwards with a
  simp only [Function.comp_apply, he_symm]

private theorem integral_pi_fin_succ {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ)
    (f : (Fin (k + 1) → α) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : Fin (k + 1) => μ)) :
    (∫ u, f u ∂Measure.pi fun _ : Fin (k + 1) => μ) =
      ∫ r : Fin k → α, ∫ a : α, f (Fin.snoc r a) ∂μ
        ∂Measure.pi (fun _ : Fin k => μ) := by
  have hsp := integral_pi_split (fun _ : Fin (k + 1) => μ) (Fin.last k) f hf
  let emb : Fin k ≃ {i : Fin (k + 1) // i ≠ Fin.last k} :=
    { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun i => i.1.castPred i.2
      left_inv := fun i => Fin.castPred_castSucc
      right_inv := fun i => Subtype.ext (Fin.castSucc_castPred i.1 i.2) }
  let e : (Fin k → α) ≃ᵐ ({i : Fin (k + 1) // i ≠ Fin.last k} → α) :=
    MeasurableEquiv.piCongrLeft (fun _ => α) emb
  have mp : MeasurePreserving e (Measure.pi fun _ : Fin k => μ)
      (Measure.pi fun _ : {i : Fin (k + 1) // i ≠ Fin.last k} => μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) emb
  rw [hsp, ← mp.integral_comp']
  apply integral_congr_ae; filter_upwards with r
  apply integral_congr_ae; filter_upwards with a
  congr 1; funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j
    simp only [dif_neg hne, Fin.snoc_castSucc, e,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have : emb.symm ⟨j.castSucc, hne⟩ = j := Fin.castPred_castSucc
    simp [this]

private theorem integrable_gate_pi {ι : Type} [Fintype ι] {D : Type} [Fintype D] [DecidableEq D]
    {f : (ι → Gate D) → ℝ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : ι => haarGate D) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_gate_entry {D : Type} [Fintype D] [DecidableEq D] (i j : D) :
    Continuous (fun U : Gate D => U.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem gate_pi_left_invariant {ι : Type} [Fintype ι]
    {D : Type} [Fintype D] [DecidableEq D] (L : ι → Gate D) :
    MeasurePreserving (fun u : ι → Gate D => fun i => L i * u i)
      (Measure.pi fun _ : ι => haarGate D) (Measure.pi fun _ : ι => haarGate D) :=
  MeasureTheory.measurePreserving_pi (fun _ => haarGate D) (fun _ => haarGate D)
    (fun i => measurePreserving_mul_left (haarGate D) (L i))

/-! ### 3. Local gate actions with auxiliary register & Pauli form conjugation -/

def applyGate1Aux {V A : Type} [DecidableEq V] (v : V) (W : Gate Qubit)
    (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyGate1 v W (fun y => ψ y a) x

def applyGate2Aux {V A : Type} [DecidableEq V] (e : V × V) (U : Gate EdgeSpace)
    (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyGate2 e U (fun y => ψ y a) x

def applyGateListAux {V A : Type} [DecidableEq V]
    (l : List ((V × V) × Gate EdgeSpace)) (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyGateList l (fun y => ψ y a) x

def applyGate1ListAux {V A : Type} [DecidableEq V]
    (W : V → Gate Qubit) (l : List V) (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  fun x a => applyGate1List W l (fun y => ψ y a) x

/-- Pauli-Z string supported on `S`. -/
def zWord {V : Type} [DecidableEq V] (S : Finset V) : Word V :=
  fun x => if x ∈ S then 3 else 0

theorem wordSupport_zWord {V : Type} [DecidableEq V] [Fintype V] (S : Finset V) :
    wordSupport (zWord S) = S := by
  ext x; by_cases hx : x ∈ S <;> simp [wordSupport, zWord, hx]

theorem applyGate2Aux_norm_sq {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ : Config V → A → ℂ) :
    ∑ x, ∑ a, ‖applyGate2Aux e U ψ x a‖ ^ 2 = ∑ x, ∑ a, ‖ψ x a‖ ^ 2 := by
  rw [Finset.sum_comm]
  symm; rw [Finset.sum_comm]
  apply sum_congr rfl; intro a _
  exact (applyGate2_norm_sq e he U (fun y => ψ y a)).symm

theorem applyGateListAux_norm_sq {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (l : List ((V × V) × Gate EdgeSpace)) (hprop : ∀ p ∈ l, p.1.1 ≠ p.1.2)
    (ψ : Config V → A → ℂ) :
    ∑ x, ∑ a, ‖applyGateListAux l ψ x a‖ ^ 2 = ∑ x, ∑ a, ‖ψ x a‖ ^ 2 := by
  rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
  apply sum_congr rfl; intro a _
  exact (applyGateList_norm_sq l hprop (fun y => ψ y a)).symm

private def swapSiteEquiv {V : Type} [DecidableEq V] (v : V) :
    (Config V × Qubit) ≃ (Config V × Qubit) where
  toFun p := (setSite p.1 v p.2, p.1 v)
  invFun p := (setSite p.1 v p.2, p.1 v)
  left_inv p := by
    ext u
    · by_cases h : u = v <;> simp [setSite, h]
    · simp [setSite]
  right_inv p := by
    ext u
    · by_cases h : u = v <;> simp [setSite, h]
    · simp [setSite]

private def swapPairEquiv {V : Type} [DecidableEq V] (e : V × V) (he : e.1 ≠ e.2) :
    (Config V × EdgeSpace) ≃ (Config V × EdgeSpace) where
  toFun p := (setPair p.1 e p.2, (p.1 e.1, p.1 e.2))
  invFun p := (setPair p.1 e p.2, (p.1 e.1, p.1 e.2))
  left_inv p := by
    rcases p with ⟨x, ⟨a, b⟩⟩
    apply Prod.ext
    · funext u
      by_cases h1 : u = e.1
      · subst h1; simp [setPair]
      · by_cases h2 : u = e.2
        · subst h2; simp [setPair, h1]
        · simp [setPair, h1, h2]
    · simp [setPair, he.symm]
  right_inv p := by
    rcases p with ⟨x, ⟨a, b⟩⟩
    apply Prod.ext
    · funext u
      by_cases h1 : u = e.1
      · subst h1; simp [setPair]
      · by_cases h2 : u = e.2
        · subst h2; simp [setPair, h1]
        · simp [setPair, h1, h2]
    · simp [setPair, he.symm]

def restString1 {V : Type} [DecidableEq V] [Fintype V]
    (v : V) (p : Word V) (x y : Config V) : ℂ :=
  ∏ u ∈ univ.erase v, pauli (p u) (x u) (y u)

def restString2 {V : Type} [DecidableEq V] [Fintype V]
    (e : V × V) (p : Word V) (x y : Config V) : ℂ :=
  ∏ u ∈ (univ.erase e.1).erase e.2, pauli (p u) (x u) (y u)

theorem form_reduced_applyGate1 {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (v : V) (W : Gate Qubit) (ψ : Config V → A → ℂ) (z : A → ℝ) (p : Word V) :
    form (reduced (applyGate1Aux v W ψ) z) p =
      ∑ x, ∑ y, reduced ψ z x y * restString1 v p x y *
        conjugate W (pauli (p v)) (x v) (y v) := by
  have expand_lhs : form (reduced (applyGate1Aux v W ψ) z) p =
      ∑ xi : Config V × Qubit, ∑ yj : Config V × Qubit,
        reduced ψ z (setSite xi.1 v xi.2) (setSite yj.1 v yj.2) *
          restString1 v p xi.1 yj.1 *
          (star (W.val (xi.1 v) xi.2) * pauli (p v) (xi.1 v) (yj.1 v) * W.val (yj.1 v) yj.2) := by
    simp only [form, reduced, Matrix.of_apply, applyGate1Aux, applyGate1,
      Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    have hstr : stringEntry p x y = restString1 v p x y * pauli (p v) (x v) (y v) := by
      rw [stringEntry, restString1, mul_comm, ← Finset.mul_prod_erase _ _ (mem_univ v)]
    rw [hstr]
    simp only [star_sum, StarMul.star_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      rw [sum_congr rfl fun _ _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro a _
    ring
  rw [expand_lhs]
  rw [← (swapSiteEquiv v).sum_comp]
  have hs2 : ∀ xi : Config V × Qubit,
      (∑ yj : Config V × Qubit,
        reduced ψ z (setSite (swapSiteEquiv v xi).1 v (swapSiteEquiv v xi).2)
          (setSite yj.1 v yj.2) *
          restString1 v p (swapSiteEquiv v xi).1 yj.1 *
          (star (W.val ((swapSiteEquiv v xi).1 v) (swapSiteEquiv v xi).2) *
            pauli (p v) ((swapSiteEquiv v xi).1 v) (yj.1 v) * W.val (yj.1 v) yj.2)) =
      ∑ yj : Config V × Qubit,
        reduced ψ z (setSite (swapSiteEquiv v xi).1 v (swapSiteEquiv v xi).2)
          (setSite (swapSiteEquiv v yj).1 v (swapSiteEquiv v yj).2) *
          restString1 v p (swapSiteEquiv v xi).1 (swapSiteEquiv v yj).1 *
          (star (W.val ((swapSiteEquiv v xi).1 v) (swapSiteEquiv v xi).2) *
            pauli (p v) ((swapSiteEquiv v xi).1 v) ((swapSiteEquiv v yj).1 v) *
            W.val ((swapSiteEquiv v yj).1 v) (swapSiteEquiv v yj).2) :=
    fun _ => ((swapSiteEquiv v).sum_comp _).symm
  rw [sum_congr rfl (fun xi _ => hs2 xi)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  rw [sum_congr rfl (fun _ _ => Fintype.sum_prod_type _), Finset.sum_comm]
  apply sum_congr rfl; intro y _
  have hr : ∀ q₁ q₂, restString1 v p (setSite x v q₁) (setSite y v q₂) = restString1 v p x y := by
    intro q₁ q₂; apply prod_congr rfl; intro u hu
    simp [setSite, (mem_erase.mp hu).1]
  have hss : ∀ (w : Config V) (q : Qubit), setSite (setSite w v q) v (w v) = w := by
    intro w q; funext u; by_cases h : u = v <;> simp [setSite, h]
  have hc : conjugate W (pauli (p v)) (x v) (y v) =
      ∑ q₁ : Qubit, ∑ q₂ : Qubit,
        star (W.val q₁ (x v)) * pauli (p v) q₁ q₂ * W.val q₂ (y v) := by
    simp only [conjugate, Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hc, Finset.mul_sum]
  apply sum_congr rfl; intro q₁ _
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro q₂ _
  dsimp only [swapSiteEquiv, Equiv.coe_fn_mk]
  rw [hss x q₁, hss y q₂, hr q₁ q₂]
  simp only [setSite, Function.update_self]

theorem form_reduced_applyGate1_of_zero {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (v : V) (W : Gate Qubit) (ψ : Config V → A → ℂ) (z : A → ℝ) (p : Word V) (hp : p v = 0) :
    form (reduced (applyGate1Aux v W ψ) z) p = form (reduced ψ z) p := by
  rw [form_reduced_applyGate1, hp, pauli_zero]
  have h1 : conjugate W (1 : Mat Qubit) = 1 := by
    simp [conjugate, unitary.coe_star_mul_self]
  rw [h1]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [mul_assoc]
  congr 1
  rw [stringEntry, restString1, mul_comm, ← Finset.mul_prod_erase _ _ (mem_univ v), hp, pauli_zero]

theorem form_reduced_applyGate2 {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace)
    (ψ : Config V → A → ℂ) (z : A → ℝ) (p : Word V) :
    form (reduced (applyGate2Aux e U ψ) z) p =
      ∑ x, ∑ y, reduced ψ z x y * restString2 e p x y *
        conjugate U (pauli2 (readPair p e)) (x e.1, x e.2) (y e.1, y e.2) := by
  have expand_lhs : form (reduced (applyGate2Aux e U ψ) z) p =
      ∑ xi : Config V × EdgeSpace, ∑ yj : Config V × EdgeSpace,
        reduced ψ z (setPair xi.1 e xi.2) (setPair yj.1 e yj.2) *
          restString2 e p xi.1 yj.1 *
          (star (U.val (xi.1 e.1, xi.1 e.2) xi.2) *
            pauli2 (readPair p e) (xi.1 e.1, xi.1 e.2) (yj.1 e.1, yj.1 e.2) *
            U.val (yj.1 e.1, yj.1 e.2) yj.2) := by
    simp only [form, reduced, Matrix.of_apply, applyGate2Aux, applyGate2]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _
    conv_rhs =>
      rw [sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)]
      rw [Finset.sum_comm]
    apply sum_congr rfl; intro y _
    have hmem2 : e.2 ∈ (univ : Finset V).erase e.1 := mem_erase.mpr ⟨he.symm, mem_univ _⟩
    have hstr : stringEntry p x y =
        restString2 e p x y * pauli2 (readPair p e) (x e.1, x e.2) (y e.1, y e.2) := by
      rw [stringEntry, restString2, pauli2, readPair, Matrix.kronecker_apply]
      rw [← Finset.mul_prod_erase _ _ (mem_univ e.1), ← Finset.mul_prod_erase _ _ hmem2]
      ring
    rw [hstr]
    simp only [star_sum, StarMul.star_mul, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      rw [sum_congr rfl fun _ _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro a _
    ring
  rw [expand_lhs]
  rw [← (swapPairEquiv e he).sum_comp]
  have hs2 : ∀ xi : Config V × EdgeSpace,
      (∑ yj : Config V × EdgeSpace,
        reduced ψ z (setPair (swapPairEquiv e he xi).1 e (swapPairEquiv e he xi).2)
          (setPair yj.1 e yj.2) *
          restString2 e p (swapPairEquiv e he xi).1 yj.1 *
          (star (U.val ((swapPairEquiv e he xi).1 e.1, (swapPairEquiv e he xi).1 e.2)
              (swapPairEquiv e he xi).2) *
            pauli2 (readPair p e) ((swapPairEquiv e he xi).1 e.1, (swapPairEquiv e he xi).1 e.2)
              (yj.1 e.1, yj.1 e.2) *
            U.val (yj.1 e.1, yj.1 e.2) yj.2)) =
      ∑ yj : Config V × EdgeSpace,
        reduced ψ z (setPair (swapPairEquiv e he xi).1 e (swapPairEquiv e he xi).2)
          (setPair (swapPairEquiv e he yj).1 e (swapPairEquiv e he yj).2) *
          restString2 e p (swapPairEquiv e he xi).1 (swapPairEquiv e he yj).1 *
          (star (U.val ((swapPairEquiv e he xi).1 e.1, (swapPairEquiv e he xi).1 e.2)
              (swapPairEquiv e he xi).2) *
            pauli2 (readPair p e) ((swapPairEquiv e he xi).1 e.1, (swapPairEquiv e he xi).1 e.2)
              ((swapPairEquiv e he yj).1 e.1, (swapPairEquiv e he yj).1 e.2) *
            U.val ((swapPairEquiv e he yj).1 e.1, (swapPairEquiv e he yj).1 e.2)
              (swapPairEquiv e he yj).2) :=
    fun _ => ((swapPairEquiv e he).sum_comp _).symm
  rw [sum_congr rfl (fun xi _ => hs2 xi)]
  conv_lhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  conv_lhs =>
    rw [sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)]
    rw [Finset.sum_comm]
  apply sum_congr rfl; intro y _
  have hr : ∀ q₁ q₂, restString2 e p (setPair x e q₁) (setPair y e q₂) = restString2 e p x y := by
    intro q₁ q₂; apply prod_congr rfl; intro u hu
    have h2 : u ≠ e.2 := (mem_erase.mp hu).1
    have h1 : u ≠ e.1 := (mem_erase.mp (mem_erase.mp hu).2).1
    simp [setPair, h1, h2]
  have hsp : ∀ (w : Config V) (q : EdgeSpace), setPair (setPair w e q) e (w e.1, w e.2) = w := by
    intro w q; funext u
    by_cases h1 : u = e.1
    · subst h1; simp [setPair]
    · by_cases h2 : u = e.2
      · subst h2; simp [setPair, h1]
      · simp [setPair, h1, h2]
  have hspe : ∀ (w : Config V) (q : EdgeSpace),
      (setPair w e q e.1, setPair w e q e.2) = q := by
    intro w ⟨a, b⟩; simp [setPair, he.symm]
  have hc : conjugate U (pauli2 (readPair p e)) (x e.1, x e.2) (y e.1, y e.2) =
      ∑ q₁ : EdgeSpace, ∑ q₂ : EdgeSpace,
        star (U.val q₁ (x e.1, x e.2)) * pauli2 (readPair p e) q₁ q₂ *
          U.val q₂ (y e.1, y e.2) := by
    simp only [conjugate, Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hc, Finset.mul_sum]
  apply sum_congr rfl; intro q₁ _
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro q₂ _
  dsimp only [swapPairEquiv, Equiv.coe_fn_mk]
  rw [hsp x q₁, hsp y q₂, hr q₁ q₂, hspe x q₁, hspe y q₂]

/-! ### 4. Concrete matrix tests and single-qubit / two-qubit Haar twirls -/

def coeffTest {D : Type} [Fintype D] (C : (D × D) → (D × D) → ℂ) : MatrixTest D where
  toFun M := (∑ a, ∑ b, C a b * M a b).re
  map_zero' := by simp
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]

theorem continuous_coeffTest {D : Type} [Fintype D] (C : (D × D) → (D × D) → ℂ) :
    Continuous (coeffTest C) := by
  refine Complex.continuous_re.comp ?_
  refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
  exact continuous_const.mul ((continuous_apply b).comp (continuous_apply a))

private theorem sum_coeff_tensor {X D : Type} [Fintype X] [Fintype D] [DecidableEq D]
    (idx : X → D) (c : X → X → ℂ) (Q : Mat D) :
    (∑ a : D × D, ∑ b : D × D,
      (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
        if (idx x₁, idx x₂) = a ∧ (idx y₁, idx y₂) = b then c x₁ y₁ * c x₂ y₂ else 0) *
      (Q ⊗ₖ Q) a b) =
    (∑ x, ∑ y, c x y * Q (idx x) (idx y)) ^ 2 := by
  have hp : ∀ (f : X → X → X → X → ℂ),
      (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, f x₁ y₁ x₂ y₂) =
      ∑ q : (X × X) × (X × X), f q.1.1 q.1.2 q.2.1 q.2.2 := by
    intro f
    symm
    calc ∑ q : (X × X) × (X × X), f q.1.1 q.1.2 q.2.1 q.2.2
        = ∑ p₁ : X × X, ∑ p₂ : X × X, f p₁.1 p₁.2 p₂.1 p₂.2 := Fintype.sum_prod_type _
      _ = ∑ x₁ : X, ∑ y₁ : X, ∑ p₂ : X × X, f x₁ y₁ p₂.1 p₂.2 := Fintype.sum_prod_type _
      _ = ∑ x₁ : X, ∑ y₁ : X, ∑ x₂ : X, ∑ y₂ : X, f x₁ y₁ x₂ y₂ :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hL : (∑ a : D × D, ∑ b : D × D,
      (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
        if (idx x₁, idx x₂) = a ∧ (idx y₁, idx y₂) = b then c x₁ y₁ * c x₂ y₂ else 0) *
      (Q ⊗ₖ Q) a b) =
      ∑ ab : (D × D) × (D × D), ∑ q : (X × X) × (X × X),
        (if (idx q.1.1, idx q.2.1) = ab.1 ∧ (idx q.1.2, idx q.2.2) = ab.2
          then c q.1.1 q.1.2 * c q.2.1 q.2.2 else 0) * (Q ⊗ₖ Q) ab.1 ab.2 := by
    rw [Fintype.sum_prod_type (f := fun ab : (D × D) × (D × D) => _)]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hp, Finset.sum_mul]
  rw [hL, Finset.sum_comm]
  have hinner : ∀ q : (X × X) × (X × X),
      (∑ ab : (D × D) × (D × D),
        (if (idx q.1.1, idx q.2.1) = ab.1 ∧ (idx q.1.2, idx q.2.2) = ab.2
          then c q.1.1 q.1.2 * c q.2.1 q.2.2 else 0) * (Q ⊗ₖ Q) ab.1 ab.2) =
      (c q.1.1 q.1.2 * Q (idx q.1.1) (idx q.1.2)) * (c q.2.1 q.2.2 * Q (idx q.2.1) (idx q.2.2)) := by
    intro q
    rw [Finset.sum_eq_single ((idx q.1.1, idx q.2.1), (idx q.1.2, idx q.2.2))]
    · simp only [and_self, ↓reduceIte, Matrix.kronecker_apply]; ring
    · rintro ⟨a, b⟩ _ hne
      rw [if_neg (fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl (fun q _ => hinner q),
    ← hp (fun x₁ y₁ x₂ y₂ => (c x₁ y₁ * Q (idx x₁) (idx y₁)) * (c x₂ y₂ * Q (idx x₂) (idx y₂))),
    sq, Finset.sum_mul_sum]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_mul_sum]

theorem haar_one_site_pauli_sq {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (v : V) (ψ : Config V → A → ℂ) (z : A → ℝ) (p : Word V) (hp : p v ≠ 0) :
    (∫ W : Gate Qubit, (form (reduced (applyGate1Aux v W ψ) z) p).re ^ 2 ∂haarGate Qubit) =
      (1 / 3 : ℝ) * ∑ c ∈ univ.erase (0 : PLabel),
        (form (reduced ψ z) (Function.update p v c)).re ^ 2 := by
  let coeff : Config V → Config V → ℂ := fun x y => reduced ψ z x y * restString1 v p x y
  let C : (Qubit × Qubit) → (Qubit × Qubit) → ℂ := fun a b =>
    ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
      if (x₁ v, x₂ v) = a ∧ (y₁ v, y₂ v) = b then coeff x₁ y₁ * coeff x₂ y₂ else 0
  let F := coeffTest C
  have hF_tensor : ∀ Q : Mat Qubit,
      F (Q ⊗ₖ Q) = ((∑ x, ∑ y, coeff x y * Q (x v) (y v)) ^ 2).re :=
    fun Q => congrArg Complex.re (sum_coeff_tensor (fun x : Config V => x v) coeff Q)
  have hprobe : ∀ W : Gate Qubit,
      (form (reduced (applyGate1Aux v W ψ) z) p).re ^ 2 = probe F (pauli (p v)) W := by
    intro W
    rw [probe, copies_tensor, hF_tensor, ← form_reduced_applyGate1]
    have hre := form_real (applyGate1Aux v W ψ) z p
    conv_rhs => rw [hre]
    norm_cast
  have hupd : ∀ c : PLabel,
      F (pauli c ⊗ₖ pauli c) = (form (reduced ψ z) (Function.update p v c)).re ^ 2 := by
    intro c
    rw [hF_tensor]
    have hrest : ∀ x y, restString1 v (Function.update p v c) x y = restString1 v p x y := by
      intro x y; apply prod_congr rfl; intro u hu
      simp [(mem_erase.mp hu).1]
    have hfm : ∑ x, ∑ y, coeff x y * pauli c (x v) (y v) =
        form (reduced ψ z) (Function.update p v c) := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      simp only [coeff, mul_assoc]
      congr 1
      rw [stringEntry, ← Finset.mul_prod_erase _ _ (mem_univ v), Function.update_self,
        mul_comm (restString1 v p x y)]
      exact congrArg (pauli c (x v) (y v) * ·) (hrest x y).symm
    rw [hfm]
    have hre := form_real ψ z (Function.update p v c)
    conv_lhs => rw [hre]
    norm_cast
  simp_rw [hprobe]
  rw [haarGate_qubit (continuous_coeffTest C) hp]
  have hfr : 2 * F (copySwap Qubit) - F 1 =
      ∑ c ∈ univ.erase (0 : PLabel), F (pauli c ⊗ₖ pauli c) := by
    have h := congrArg F single_frame
    rw [map_nsmul, nsmul_eq_mul, map_sum,
      ← Finset.add_sum_erase _ _ (mem_univ (0 : PLabel)), pauli_zero, one_kronecker_one] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  rw [hfr, div_eq_inv_mul, one_div]
  simp_rw [hupd]

private theorem applyGate1_aux_comm_list {V A : Type} [DecidableEq V]
    (v : V) (W₁ : Gate Qubit) (W : V → Gate Qubit) (l : List V) (hv : v ∉ l)
    (ψ : Config V → A → ℂ) :
    applyGate1ListAux W l (applyGate1Aux v W₁ ψ) =
      applyGate1Aux v W₁ (applyGate1ListAux W l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    simp only [List.mem_cons, not_or] at hv
    funext x a
    simp only [applyGate1ListAux, applyGate1List, applyGate1Aux]
    change applyGate1 u (W u) (fun y => applyGate1ListAux W us (applyGate1Aux v W₁ ψ) y a) x = _
    rw [ih hv.2 ψ]
    exact congrFun (applyGate1_comm (Ne.symm hv.1) (W u) W₁ (fun y => applyGate1List W us (fun z => ψ z a) y)) x

private theorem applyGate1ListAux_congr {V A : Type} [DecidableEq V]
    {W₁ W₂ : V → Gate Qubit} (l : List V) (h : ∀ v ∈ l, W₁ v = W₂ v)
    (ψ : Config V → A → ℂ) :
    applyGate1ListAux W₁ l ψ = applyGate1ListAux W₂ l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    funext x a
    simp only [applyGate1ListAux, applyGate1List, h u List.mem_cons_self]
    congr 1; funext y
    exact congrFun (congrFun (ih (fun v hv => h v (List.mem_cons_of_mem u hv)) ψ) y) a

private theorem continuous_applyGate1ListAux {V A α : Type} [DecidableEq V]
    [TopologicalSpace α] (W : α → V → Gate Qubit) (hW : ∀ v, Continuous (fun a => W a v))
    (l : List V) {ψ : α → Config V → A → ℂ} (hψ : ∀ x b, Continuous (fun a => ψ a x b))
    (x : Config V) (b : A) :
    Continuous (fun a => applyGate1ListAux (W a) l (ψ a) x b) := by
  induction l generalizing x with
  | nil => exact hψ x b
  | cons u us ih =>
    simp only [applyGate1ListAux, applyGate1List, applyGate1]
    refine continuous_finset_sum _ fun q _ => ?_
    exact ((continuous_gate_entry (x u) q).comp (hW u)).mul (ih (setSite x u q))

private theorem continuous_form_sq {V A α : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [TopologicalSpace α] {ψ : α → Config V → A → ℂ}
    (hψ : ∀ x b, Continuous (fun a => ψ a x b)) (z : A → ℝ) (p : Word V) :
    Continuous (fun a => (form (reduced (ψ a) z) p).re ^ 2) := by
  refine (Complex.continuous_re.comp ?_).pow 2
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine continuous_finset_sum _ fun b _ => ?_
  exact ((Complex.continuous_conj.comp (hψ x b)).mul (hψ y b)).mul continuous_const

/-- Independent single-qubit Haar rotations twirl `Z_S` into a uniform average
over all `3^|S|` Pauli strings with support exactly `S`. -/
theorem haar_prod_zWord_sq {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (l : List V) (hnodup : l.Nodup) (ψ : Config V → A → ℂ) (z : A → ℝ) :
    (∫ W : V → Gate Qubit,
      (form (reduced (applyGate1ListAux W l ψ) z) (zWord l.toFinset)).re ^ 2
      ∂Measure.pi fun _ : V => haarGate Qubit) =
    (1 / 3 : ℝ) ^ l.length * ∑ p : Word V,
      if wordSupport p = l.toFinset then (form (reduced ψ z) p).re ^ 2 else 0 := by
  suffices hgen : ∀ (m : List V), m.Nodup → ∀ (p₀ : Word V),
      (∀ v ∈ m, p₀ v ≠ 0) →
      (∫ W : V → Gate Qubit,
        (form (reduced (applyGate1ListAux W m ψ) z) p₀).re ^ 2
        ∂Measure.pi fun _ : V => haarGate Qubit) =
      (1 / 3 : ℝ) ^ m.length * ∑ p : Word V,
        if (∀ v ∈ m, p v ≠ 0) ∧ (∀ v ∉ m, p v = p₀ v) then
          (form (reduced ψ z) p).re ^ 2 else 0 by
    rw [hgen l hnodup (zWord l.toFinset) (fun v hv => by simp [zWord, hv])]
    congr 1; apply sum_congr rfl; intro p _
    have hiff : ((∀ v ∈ l, p v ≠ 0) ∧ (∀ v ∉ l, p v = zWord l.toFinset v)) ↔
        wordSupport p = l.toFinset := by
      simp only [Finset.ext_iff, wordSupport, mem_filter, mem_univ, true_and, List.mem_toFinset,
        zWord]
      constructor
      · rintro ⟨h1, h2⟩ v
        by_cases hv : v ∈ l
        · exact iff_of_true (h1 v hv) hv
        · exact iff_of_false (by simp [h2 v hv, hv]) hv
      · intro h
        refine ⟨fun v hv => (h v).mpr hv, fun v hv => ?_⟩
        rw [if_neg hv]; exact not_not.mp (mt (h v).mp hv)
    simp [hiff]
  intro m; induction m with
  | nil =>
    intro _ p₀ _
    have hnil : ∀ W : V → Gate Qubit, applyGate1ListAux W [] ψ = ψ := fun _ => rfl
    simp_rw [hnil]
    rw [integral_const, measureReal_univ_eq_one, one_smul, List.length_nil, pow_zero, one_mul]
    symm; rw [Finset.sum_eq_single p₀]
    · simp
    · intro p _ hp; exact if_neg (fun h => hp (funext fun x => h.2 x (List.not_mem_nil)))
    · intro h; exact absurd (mem_univ _) h
  | cons u us ih =>
    intro hnd p₀ hp₀
    rw [List.nodup_cons] at hnd
    have hcont : Continuous (fun W : V → Gate Qubit =>
        (form (reduced (applyGate1ListAux W (u :: us) ψ) z) p₀).re ^ 2) :=
      continuous_form_sq (ψ := fun W : V → Gate Qubit => applyGate1ListAux W (u :: us) ψ)
        (fun x b => continuous_applyGate1ListAux (ψ := fun _ : V → Gate Qubit => ψ)
          (fun W => W) continuous_apply (u :: us) (fun _ _ => continuous_const) x b) z p₀
    rw [integral_pi_split (fun _ => haarGate Qubit) u _ (integrable_gate_pi hcont)]
    have hinner : ∀ r : {i : V // i ≠ u} → Gate Qubit,
        (∫ a : Gate Qubit,
          (form (reduced (applyGate1ListAux
            (fun i => if h : i = u then a else r ⟨i, h⟩) (u :: us) ψ) z)
            p₀).re ^ 2 ∂haarGate Qubit) =
        (1 / 3 : ℝ) * ∑ c ∈ univ.erase (0 : PLabel),
          (form (reduced (applyGate1ListAux
            (fun i => if h : i = u then 1 else r ⟨i, h⟩) us ψ) z) (Function.update p₀ u c)).re ^ 2 := by
      intro r
      let W' : V → Gate Qubit := fun i => if h : i = u then 1 else r ⟨i, h⟩
      have hrewrite : ∀ a : Gate Qubit,
          applyGate1ListAux
            (fun i => if h : i = u then a else r ⟨i, h⟩) (u :: us) ψ =
          applyGate1Aux u a (applyGate1ListAux W' us ψ) := by
        intro a; funext x b
        simp only [applyGate1ListAux, applyGate1List, applyGate1Aux, dif_pos rfl]
        congr 1; funext y
        have hc := applyGate1ListAux_congr us
          (W₁ := fun i => if h : i = u then a else r ⟨i, h⟩) (W₂ := W')
          (fun v hv => by
            have hne : v ≠ u := fun h => hnd.1 (h ▸ hv)
            simp [W', hne]) ψ
        exact congrFun (congrFun hc y) b
      simp_rw [hrewrite]
      exact haar_one_site_pauli_sq u (applyGate1ListAux W' us ψ) z p₀ (hp₀ u List.mem_cons_self)
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
    rw [integral_const_mul]
    have hint_c : ∀ c ∈ univ.erase (0 : PLabel),
        Integrable (fun r : {i : V // i ≠ u} → Gate Qubit =>
          (form (reduced (applyGate1ListAux
            (fun i => if h : i = u then 1 else r ⟨i, h⟩) us ψ) z) (Function.update p₀ u c)).re ^ 2)
          (Measure.pi fun _ => haarGate Qubit) := by
      intro c _
      refine integrable_gate_pi (continuous_form_sq
        (ψ := fun r : {i : V // i ≠ u} → Gate Qubit =>
          applyGate1ListAux (fun i => if h : i = u then 1 else r ⟨i, h⟩) us ψ)
        (fun x b => continuous_applyGate1ListAux (ψ := fun _ : {i : V // i ≠ u} → Gate Qubit => ψ)
          (fun r i => if h : i = u then 1 else r ⟨i, h⟩) (fun v => ?_) us
          (fun _ _ => continuous_const) x b) z (Function.update p₀ u c))
      by_cases hv : v = u
      · subst hv; simpa using continuous_const
      · simp only [dif_neg hv]; exact continuous_apply (⟨v, hv⟩ : {i : V // i ≠ u})
    rw [integral_finset_sum _ hint_c]
    have hback : ∀ c ∈ univ.erase (0 : PLabel),
        (∫ r : {i : V // i ≠ u} → Gate Qubit,
          (form (reduced (applyGate1ListAux
            (fun i => if h : i = u then 1 else r ⟨i, h⟩) us ψ) z) (Function.update p₀ u c)).re ^ 2
          ∂Measure.pi fun _ => haarGate Qubit) =
        ∫ W : V → Gate Qubit,
          (form (reduced (applyGate1ListAux W us ψ) z) (Function.update p₀ u c)).re ^ 2
          ∂Measure.pi fun _ => haarGate Qubit := by
      intro c _
      have hcont' : Continuous (fun W : V → Gate Qubit =>
          (form (reduced (applyGate1ListAux W us ψ) z) (Function.update p₀ u c)).re ^ 2) :=
        continuous_form_sq (ψ := fun W : V → Gate Qubit => applyGate1ListAux W us ψ)
          (fun x b => continuous_applyGate1ListAux (ψ := fun _ : V → Gate Qubit => ψ)
            (fun W => W) continuous_apply us (fun _ _ => continuous_const) x b) z
          (Function.update p₀ u c)
      symm
      rw [integral_pi_split (fun _ => haarGate Qubit) u _ (integrable_gate_pi hcont')]
      apply integral_congr_ae; filter_upwards with r
      have hc : ∀ a : Gate Qubit,
          applyGate1ListAux
            (fun i => if h : i = u then a else r ⟨i, h⟩) us ψ =
          applyGate1ListAux (fun i => if h : i = u then 1 else r ⟨i, h⟩) us ψ := by
        intro a; exact applyGate1ListAux_congr us (fun v hv => by
          have hne : v ≠ u := fun h => hnd.1 (h ▸ hv)
          simp [hne]) ψ
      simp only [hc, integral_const, measureReal_univ_eq_one, one_smul]
    rw [sum_congr rfl hback]
    have hih : ∀ c ∈ univ.erase (0 : PLabel),
        (∫ W : V → Gate Qubit,
          (form (reduced (applyGate1ListAux W us ψ) z) (Function.update p₀ u c)).re ^ 2
          ∂Measure.pi fun _ => haarGate Qubit) =
        (1 / 3 : ℝ) ^ us.length * ∑ p : Word V,
          if (∀ v ∈ us, p v ≠ 0) ∧ (∀ v ∉ us, p v = Function.update p₀ u c v) then
            (form (reduced ψ z) p).re ^ 2 else 0 := by
      intro c _
      exact ih hnd.2 (Function.update p₀ u c) (fun v hv => by
        rw [Function.update_of_ne (show v ≠ u from fun h => hnd.1 (h ▸ hv))]
        exact hp₀ v (List.mem_cons_of_mem u hv))
    rw [sum_congr rfl hih, ← Finset.mul_sum, List.length_cons, pow_succ', ← mul_assoc]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro p _
    by_cases hpu : p u = 0
    · rw [if_neg (fun h => h.1 u List.mem_cons_self hpu)]
      apply Finset.sum_eq_zero; intro c hc
      rw [if_neg]; rintro ⟨_, h2⟩
      have := h2 u hnd.1
      rw [Function.update_self] at this
      exact (mem_erase.mp hc).1 (this.symm.trans hpu)
    · rw [Finset.sum_eq_single (p u)]
      · have hiff : ((∀ v ∈ us, p v ≠ 0) ∧ (∀ v ∉ us, p v = Function.update p₀ u (p u) v)) ↔
            ((∀ v ∈ u :: us, p v ≠ 0) ∧ (∀ v ∉ u :: us, p v = p₀ v)) := by
          simp only [List.mem_cons, not_or, forall_eq_or_imp, hpu, not_false_eq_true, true_and]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨⟨hpu, h1⟩, fun v ⟨hvu, hvus⟩ => ?_⟩
            simpa [Function.update_of_ne hvu] using h2 v hvus
          · rintro ⟨⟨_, h1⟩, h2⟩; refine ⟨h1, fun v hvus => ?_⟩
            by_cases hvu : v = u
            · subst hvu; simp
            · rw [Function.update_of_ne hvu]; exact h2 v ⟨hvu, hvus⟩
        simp [hiff]
      · intro c _ hne; rw [if_neg]; rintro ⟨_, h2⟩
        have := h2 u hnd.1; rw [Function.update_self] at this
        exact hne this.symm
      · intro h; exact absurd (mem_erase.mpr ⟨hpu, mem_univ _⟩) h

private theorem applyGate1_mul {V : Type} [DecidableEq V] (v : V) (W₁ W₂ : Gate Qubit)
    (ψ : Config V → ℂ) :
    applyGate1 v (W₁ * W₂) ψ = applyGate1 v W₁ (applyGate1 v W₂ ψ) := by
  funext x
  simp only [applyGate1]
  change ∑ q : Qubit, (W₁.val * W₂.val) (x v) q * ψ (setSite x v q) = _
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  simp [setSite, mul_assoc]

private theorem applyGate1_comm_list_aux {V : Type} [DecidableEq V]
    (v : V) (W₁ : Gate Qubit) (W : V → Gate Qubit) (l : List V) (hv : v ∉ l)
    (ψ : Config V → ℂ) :
    applyGate1List W l (applyGate1 v W₁ ψ) = applyGate1 v W₁ (applyGate1List W l ψ) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [List.mem_cons, not_or] at hv
    simp only [applyGate1List, ih hv.2]
    exact applyGate1_comm (Ne.symm hv.1) (W u) W₁ _

private theorem applyGate1List_filter_drop {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (W : V → Gate Qubit) (z : A → ℝ) (S : Finset V) (m : List V) (hm : m.Nodup)
    (ψ : Config V → A → ℂ) :
    form (reduced (applyGate1ListAux W m ψ) z) (zWord S) =
      form (reduced (applyGate1ListAux W (m.filter fun v => decide (v ∈ S)) ψ) z) (zWord S) := by
  induction m generalizing ψ with
  | nil => rfl
  | cons u us ih =>
    rw [List.nodup_cons] at hm
    by_cases hu : u ∈ S
    · simp only [List.filter_cons, decide_eq_true_eq, hu, ↓reduceIte]
      have h1 : applyGate1ListAux W (u :: us) ψ =
          applyGate1ListAux W us (applyGate1Aux u (W u) ψ) := by
        funext x a; exact congrFun (applyGate1_comm_list_aux u (W u) W us hm.1 _).symm x
      have huf : u ∉ us.filter (fun v => decide (v ∈ S)) := fun h => hm.1 (List.mem_filter.mp h).1
      have h2 : applyGate1ListAux W (u :: us.filter (fun v => decide (v ∈ S))) ψ =
          applyGate1ListAux W (us.filter fun v => decide (v ∈ S)) (applyGate1Aux u (W u) ψ) := by
        funext x a; exact congrFun (applyGate1_comm_list_aux u (W u) W _ huf _).symm x
      rw [h1, h2]
      exact ih hm.2 (applyGate1Aux u (W u) ψ)
    · simp only [List.filter_cons, decide_eq_true_eq, hu, ↓reduceIte]
      change form (reduced (applyGate1Aux u (W u) (applyGate1ListAux W us ψ)) z) (zWord S) = _
      rw [form_reduced_applyGate1_of_zero u (W u) _ z (zWord S) (by simp [zWord, hu])]
      exact ih hm.2 ψ

theorem haar_prod_zWord_sq_subset {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (l : List V) (hnodup : l.Nodup) (S : Finset V) (hS : S ⊆ l.toFinset)
    (ψ : Config V → A → ℂ) (z : A → ℝ) :
    (∫ W : V → Gate Qubit,
      (form (reduced (applyGate1ListAux W l ψ) z) (zWord S)).re ^ 2
      ∂Measure.pi fun _ : V => haarGate Qubit) =
    (1 / 3 : ℝ) ^ S.card * ∑ p : Word V,
      if wordSupport p = S then (form (reduced ψ z) p).re ^ 2 else 0 := by
  let lS := l.filter (fun v => decide (v ∈ S))
  have hlS_nd : lS.Nodup := hnodup.filter _
  have hlS_fin : lS.toFinset = S := by
    ext v; simp only [lS, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hv; exact List.mem_toFinset.mp (hS hv)
  have hlS_len : lS.length = S.card := by
    rw [← hlS_fin, List.toFinset_card_of_nodup hlS_nd]
  simp_rw [fun W => applyGate1List_filter_drop W z S l hnodup ψ]
  rw [← hlS_len]
  have hrw := haar_prod_zWord_sq lS hlS_nd ψ z
  rwa [hlS_fin] at hrw

/-! ### 5. Last-gate absorption for an arbitrary proper gate list -/

/-- Any product of single-qubit unitaries on sites touched by a proper gate list `l`
can be absorbed into left-multiplication on the gates of `l`. -/
theorem applyGateList_absorb_last {V : Type} [DecidableEq V]
    (l : List (V × V)) (hprop : ∀ e ∈ l, e.1 ≠ e.2)
    (lU : List V) (hlU : ∀ v ∈ lU, ∃ e ∈ l, v = e.1 ∨ v = e.2)
    (W : V → Gate Qubit) :
    ∃ Lrot : Fin l.length → Gate EdgeSpace, ∀ (u : Fin l.length → Gate EdgeSpace)
      (ψ : Config V → ℂ),
      applyGate1List W lU (applyGateList (List.ofFn fun i : Fin l.length => (l[i.1], u i)) ψ) =
      applyGateList (List.ofFn fun i : Fin l.length => (l[i.1], Lrot i * u i)) ψ := by
  induction l using List.reverseRecOn generalizing lU with
  | nil =>
    have hempty : lU = [] := by
      cases lU with
      | nil => rfl
      | cons v _ => obtain ⟨e, he, _⟩ := hlU v List.mem_cons_self; simp at he
    subst hempty
    exact ⟨Fin.elim0, fun _ _ => rfl⟩
  | append_singleton prev e ih =>
    have he : e.1 ≠ e.2 := hprop e (by simp)
    have hprop' : ∀ p ∈ prev, p.1 ≠ p.2 := fun p hp => hprop p (List.mem_append_left _ hp)
    let rest := lU.filter fun v => decide (v ≠ e.1 ∧ v ≠ e.2)
    let hit1 := lU.filter fun v => decide (v = e.1)
    let hit2 := lU.filter fun v => decide (v = e.2)
    let W1 : Gate Qubit := (hit1.map W).prod
    let W2 : Gate Qubit := (hit2.map W).prod
    have hrest_touch : ∀ v ∈ rest, ∃ p ∈ prev, v = p.1 ∨ v = p.2 := by
      intro v hv
      simp only [rest, List.mem_filter, decide_eq_true_eq] at hv
      obtain ⟨p, hp, hvp⟩ := hlU v hv.1
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ⟨p, hp, hvp⟩
      · rcases hvp with rfl | rfl
        · exact absurd rfl hv.2.1
        · exact absurd rfl hv.2.2
    obtain ⟨Lprev, hLprev⟩ := ih hprop' rest hrest_touch
    have hsplit : ∀ φ : Config V → ℂ,
        applyGate1List W lU φ =
        applyGate1 e.1 W1 (applyGate1 e.2 W2 (applyGate1List W rest φ)) := by
      intro φ
      suffices h : ∀ m : List V, ∀ φ' : Config V → ℂ,
          applyGate1List W m φ' =
          applyGate1 e.1 ((m.filter fun v => decide (v = e.1)).map W).prod
            (applyGate1 e.2 ((m.filter fun v => decide (v = e.2)).map W).prod
              (applyGate1List W (m.filter fun v => decide (v ≠ e.1 ∧ v ≠ e.2)) φ')) from h lU φ
      intro m; induction m with
      | nil => intro φ'; simp [applyGate1List, applyGate1_one]
      | cons v vs ihv =>
        intro φ'
        rw [applyGate1List, ihv φ']
        by_cases h1 : v = e.1
        · subst h1
          simp only [List.filter_cons, decide_eq_true_eq, ↓reduceIte, ne_eq, not_true_eq_false,
            false_and, he, List.map_cons, List.prod_cons]
          exact (applyGate1_mul _ _ _ _).symm
        · by_cases h2 : v = e.2
          · subst h2
            simp only [List.filter_cons, decide_eq_true_eq, h1, ↓reduceIte, ne_eq,
              not_true_eq_false, and_false, List.map_cons, List.prod_cons]
            rw [applyGate1_comm he.symm (W e.2), ← applyGate1_mul]
          · simp only [List.filter_cons, decide_eq_true_eq, h1, h2, not_false_eq_true, and_self,
              ↓reduceIte, applyGate1List]
            rw [if_pos ⟨h1, h2⟩, applyGate1List,
              applyGate1_comm h1 (W v), applyGate1_comm h2 (W v)]
    have hcomm_e : ∀ (U : Gate EdgeSpace) (φ : Config V → ℂ),
        applyGate1List W rest (applyGate2 e U φ) = applyGate2 e U (applyGate1List W rest φ) := by
      intro U φ
      suffices h : ∀ m : List V, (∀ v ∈ m, v ≠ e.1 ∧ v ≠ e.2) →
          applyGate1List W m (applyGate2 e U φ) = applyGate2 e U (applyGate1List W m φ) from
        h rest (fun v hv => (by simpa [rest] using hv : v ∈ lU ∧ v ≠ e.1 ∧ v ≠ e.2).2)
      intro m hm; induction m with
      | nil => rfl
      | cons v vs ihm =>
        have hv := hm v List.mem_cons_self
        simp only [applyGate1List, ihm (fun w hw => hm w (List.mem_cons_of_mem v hw))]
        exact applyGate1_comm_gate2 hv.1 hv.2 (W v) U _
    have hlen : (prev ++ [e]).length = prev.length + 1 := by simp
    let Lrot : Fin (prev ++ [e]).length → Gate EdgeSpace := fun i =>
      if h : i.1 < prev.length then Lprev ⟨i.1, h⟩ else tensorGate W1 W2
    refine ⟨Lrot, fun u ψ => ?_⟩
    have hofFn : ∀ (g : Fin (prev ++ [e]).length → Gate EdgeSpace),
        List.ofFn (fun i : Fin (prev ++ [e]).length => ((prev ++ [e])[i.1], g i)) =
        List.ofFn (fun i : Fin prev.length => (prev[i.1], g ⟨i.1, by omega⟩)) ++
          [(e, g ⟨prev.length, by omega⟩)] := by
      intro g
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        rw [List.getElem_ofFn]
        by_cases hk : k < prev.length
        · have hk' : k < (List.ofFn fun i : Fin prev.length => (prev[i.1], g ⟨i.1, by omega⟩)).length := by
            simpa using hk
          rw [List.getElem_append_left hk', List.getElem_ofFn, List.getElem_append_left hk]
        · have hke : k = prev.length := by simp at hk1; omega
          subst hke
          rw [List.getElem_append_right (by simp : (List.ofFn fun i : Fin prev.length =>
              (prev[i.1], g ⟨i.1, hlen ▸ Nat.lt_succ_of_lt i.2⟩)).length ≤ prev.length)]
          simp
    rw [hofFn u, hofFn (fun i => Lrot i * u i), applyGateList_append, applyGateList_append]
    simp only [applyGateList]
    rw [hsplit, hcomm_e, hLprev (fun i => u ⟨i.1, by omega⟩) ψ]
    have h1 : ∀ i : Fin prev.length, Lrot ⟨i.1, by omega⟩ = Lprev i := fun i => dif_pos i.2
    have h2 : Lrot ⟨prev.length, by omega⟩ = tensorGate W1 W2 := dif_neg (Nat.lt_irrefl _)
    simp_rw [h1, h2]
    exact applyGate1_absorb_gate2 he W1 W2 _ _

/-! ### 6. Serialized circuit state & concrete `HaarPass` -/

def stateUpTo {V A : Type} [DecidableEq V]
    (l : List (V × V)) (k : ℕ) (hk : k ≤ l.length)
    (u : Fin k → Gate EdgeSpace) (ψ : Config V → A → ℂ) : Config V → A → ℂ :=
  applyGateListAux (List.ofFn fun i : Fin k => (l[i.1], u i)) ψ

theorem stateUpTo_zero {V A : Type} [DecidableEq V]
    (l : List (V × V)) (u : Fin 0 → Gate EdgeSpace) (ψ : Config V → A → ℂ) :
    stateUpTo l 0 (Nat.zero_le _) u ψ = ψ := rfl

theorem stateUpTo_succ {V A : Type} [DecidableEq V]
    (l : List (V × V)) (k : ℕ) (hk : k + 1 ≤ l.length)
    (r : Fin k → Gate EdgeSpace) (U : Gate EdgeSpace) (ψ : Config V → A → ℂ) :
    stateUpTo l (k + 1) hk (Fin.snoc r U) ψ =
      applyGate2Aux l[k] U (stateUpTo l k (Nat.le_of_succ_le hk) r ψ) := by
  funext x a
  simp only [stateUpTo, applyGateListAux, applyGate2Aux]
  rw [List.ofFn_succ', List.concat_eq_append, applyGateList_append]
  simp [applyGateList]

theorem measurable_stateUpTo {V A Ξ : Type} [DecidableEq V] [MeasurableSpace Ξ]
    (l : List (V × V)) (k : ℕ) (hk : k ≤ l.length)
    (ψ : Ξ → Config V → A → ℂ) (hψ : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (x : Config V) (a : A) :
    Measurable (fun q : Ξ × (Fin k → Gate EdgeSpace) => stateUpTo l k hk q.2 (ψ q.1) x a) := by
  induction k generalizing x with
  | zero => exact (hψ x a).comp measurable_fst
  | succ k ih =>
    have hsplit : ∀ q : Ξ × (Fin (k + 1) → Gate EdgeSpace),
        stateUpTo l (k + 1) hk q.2 (ψ q.1) x a =
        applyGate2 l[k] (q.2 (Fin.last k))
          (fun y => stateUpTo l k (Nat.le_of_succ_le hk) (q.2 ∘ Fin.castSucc) (ψ q.1) y a) x := by
      intro q
      have hsn : q.2 = Fin.snoc (q.2 ∘ Fin.castSucc) (q.2 (Fin.last k)) :=
        (Fin.snoc_init_self q.2).symm
      conv_lhs => rw [hsn]
      exact congrFun (congrFun (stateUpTo_succ l k hk (q.2 ∘ Fin.castSucc) (q.2 (Fin.last k)) (ψ q.1)) x) a
    simp_rw [hsplit, applyGate2]
    refine Finset.measurable_sum _ fun ab _ => Measurable.mul ?_ ?_
    · exact ((continuous_gate_entry _ ab).measurable.comp
        ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
    · let g : Ξ × (Fin (k + 1) → Gate EdgeSpace) → Ξ × (Fin k → Gate EdgeSpace) :=
        fun q => (q.1, q.2 ∘ Fin.castSucc)
      have hg : Measurable g :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply i.castSucc).comp measurable_snd)
      exact (ih (Nat.le_of_succ_le hk) (setPair x l[k] ab)).comp hg

private theorem pauli_entry_norm_le (c : PLabel) (i j : Qubit) : ‖pauli c i j‖ ≤ 1 := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem form_reduced_norm_le {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (ψ : Config V → A → ℂ) (hn : ∑ x, ∑ a, ‖ψ x a‖ ^ 2 = 1)
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1) (p : Word V) :
    ‖form (reduced ψ z) p‖ ≤ ((Fintype.card (Config V) : ℝ) ^ 2) := by
  have hm : ∀ x, marginalNorm ψ x ≤ 1 := by
    intro x
    apply Real.sqrt_le_one.mpr
    rw [← hn]
    exact single_le_sum (f := fun y : Config V => ∑ a : A, ‖ψ y a‖ ^ 2)
      (fun y _ => sum_nonneg fun a _ => sq_nonneg ‖ψ y a‖) (mem_univ x)
  have h1 : ∀ x y, ‖reduced ψ z x y * stringEntry p x y‖ ≤ 1 := by
    intro x y
    rw [norm_mul]
    have hr : ‖reduced ψ z x y‖ ≤ 1 := (reduced_bound ψ z hz x y).trans
      (mul_le_one₀ (hm x) (Real.sqrt_nonneg _) (hm y))
    have hs : ‖stringEntry p x y‖ ≤ 1 := by
      rw [stringEntry, norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun u _ => pauli_entry_norm_le _ _ _)
    exact mul_le_one₀ hr (norm_nonneg _) hs
  calc ‖form (reduced ψ z) p‖
      ≤ ∑ x, ∑ y, ‖reduced ψ z x y * stringEntry p x y‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _x : Config V, ∑ _y : Config V, (1 : ℝ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => h1 _ _
    _ = (Fintype.card (Config V) : ℝ) ^ 2 := by simp [sq]

/-- Average squared Pauli expectation after applying the first `k` Haar gates of `l`. -/
def avgPauliSq {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    (ψ : Ξ → Config V → A → ℂ) (z : A → ℝ)
    (l : List (V × V)) (k : ℕ) (p : Word V) : ℝ :=
  if hk : k ≤ l.length then
    ∫ ξ, ∫ u : Fin k → Gate EdgeSpace,
      (form (reduced (stateUpTo l k hk u (ψ ξ)) z) p).re ^ 2
      ∂(Measure.pi fun _ : Fin k => haarGate EdgeSpace) ∂μ₀
  else 0

theorem avgPauliSq_zero {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    (ψ : Ξ → Config V → A → ℂ) (z : A → ℝ)
    (l : List (V × V)) (p : Word V) :
    avgPauliSq μ₀ ψ z l 0 p = ∫ ξ, measuredSquare ψ z p ξ ∂μ₀ := by
  simp [avgPauliSq, stateUpTo_zero, measuredSquare]

/-- Peeling off the outermost Haar gate `l[k]` yields a concrete `HaarPass {l[k]}`. -/
theorem avgPauliSq_haarPass {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1)
    (hψ : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (l : List (V × V)) (hprop : ∀ e ∈ l, e.1 ≠ e.2)
    (k : ℕ) (hk : k + 1 ≤ l.length) :
    HaarPass {l[k]} (avgPauliSq μ₀ ψ z l (k + 1)) (avgPauliSq μ₀ ψ z l k) := by
  have hk0 : k ≤ l.length := Nat.le_of_succ_le hk
  have he : l[k].1 ≠ l[k].2 := hprop l[k] (List.getElem_mem _)
  let νk : Measure (Fin k → Gate EdgeSpace) := Measure.pi fun _ => haarGate EdgeSpace
  let νk1 : Measure (Fin (k + 1) → Gate EdgeSpace) := Measure.pi fun _ => haarGate EdgeSpace
  let e := l[k]
  let idx : Config V → EdgeSpace := fun x => (x e.1, x e.2)
  let B : ℝ := (Fintype.card (Config V) : ℝ) ^ 2
  have hnorm_k : ∀ (q : Ξ × (Fin k → Gate EdgeSpace)),
      ∑ x, ∑ a, ‖stateUpTo l k hk0 q.2 (ψ q.1) x a‖ ^ 2 = 1 := by
    intro q
    rw [stateUpTo, applyGateListAux_norm_sq, hn q.1]
    intro p hp; simp only [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp; exact hprop _ (List.getElem_mem _)
  let coeff (p : Word V) (q : Ξ × (Fin k → Gate EdgeSpace)) (x y : Config V) : ℂ :=
    reduced (stateUpTo l k hk0 q.2 (ψ q.1)) z x y * restString2 e p x y
  let C (p : Word V) (a b : EdgeSpace × EdgeSpace) (q : Ξ × (Fin k → Gate EdgeSpace)) : ℂ :=
    ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
      if (idx x₁, idx x₂) = a ∧ (idx y₁, idx y₂) = b then coeff p q x₁ y₁ * coeff p q x₂ y₂ else 0
  have hC_meas : ∀ p a b, Measurable (C p a b) := by
    intro p a b
    refine Finset.measurable_sum _ fun x₁ _ => Finset.measurable_sum _ fun y₁ _ =>
      Finset.measurable_sum _ fun x₂ _ => Finset.measurable_sum _ fun y₂ _ => ?_
    by_cases h : (idx x₁, idx x₂) = a ∧ (idx y₁, idx y₂) = b
    · simp only [if_pos h]
      refine Measurable.mul ?_ ?_
      · refine (Finset.measurable_sum _ fun c _ => ?_).mul measurable_const
        exact ((Complex.continuous_conj.measurable.comp (measurable_stateUpTo l k hk0 ψ hψ x₁ c)).mul
          (measurable_stateUpTo l k hk0 ψ hψ y₁ c)).mul measurable_const
      · refine (Finset.measurable_sum _ fun c _ => ?_).mul measurable_const
        exact ((Complex.continuous_conj.measurable.comp (measurable_stateUpTo l k hk0 ψ hψ x₂ c)).mul
          (measurable_stateUpTo l k hk0 ψ hψ y₂ c)).mul measurable_const
    · simp only [if_neg h]; exact measurable_const
  have hcoeff_bd : ∀ p q x y, ‖coeff p q x y‖ ≤ 1 := by
    intro p q x y
    rw [norm_mul]
    have hm : ∀ w, marginalNorm (stateUpTo l k hk0 q.2 (ψ q.1)) w ≤ 1 := by
      intro w; apply Real.sqrt_le_one.mpr; rw [← hnorm_k q]
      exact single_le_sum (f := fun y : Config V => ∑ a : A, ‖stateUpTo l k hk0 q.2 (ψ q.1) y a‖ ^ 2)
        (fun y _ => sum_nonneg fun a _ => sq_nonneg ‖stateUpTo l k hk0 q.2 (ψ q.1) y a‖) (mem_univ w)
    have hr : ‖reduced (stateUpTo l k hk0 q.2 (ψ q.1)) z x y‖ ≤ 1 :=
      (reduced_bound _ z hz x y).trans (mul_le_one₀ (hm x) (Real.sqrt_nonneg _) (hm y))
    have hs : ‖restString2 e p x y‖ ≤ 1 := by
      rw [restString2, norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => pauli_entry_norm_le _ _ _)
    exact mul_le_one₀ hr (norm_nonneg _) hs
  have hC_int : ∀ p a b, Integrable (C p a b) (μ₀.prod νk) := by
    intro p a b
    refine int_of_bound (hC_meas p a b).aestronglyMeasurable (B ^ 2) (fun q => ?_)
    have hle : ∀ x₁ y₁ x₂ y₂,
        ‖if (idx x₁, idx x₂) = a ∧ (idx y₁, idx y₂) = b
          then coeff p q x₁ y₁ * coeff p q x₂ y₂ else 0‖ ≤ 1 := by
      intro x₁ y₁ x₂ y₂; split_ifs
      · rw [norm_mul]; exact mul_le_one₀ (hcoeff_bd _ _ _ _) (norm_nonneg _) (hcoeff_bd _ _ _ _)
      · simp
    calc ‖C p a b q‖
        ≤ ∑ _x₁ : Config V, ∑ _y₁ : Config V, ∑ _x₂ : Config V, ∑ _y₂ : Config V, (1 : ℝ) :=
          (norm_sum_le _ _).trans <| sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans <| sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans <| sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans <| sum_le_sum fun _ _ => hle _ _ _ _
      _ = B ^ 2 := by simp [B]; ring
  let F : Word V → MatrixTest EdgeSpace := fun p =>
    coeffTest fun a b => ∫ q, C p a b q ∂(μ₀.prod νk)
  have hF_pt : ∀ (p : Word V) (q : Ξ × (Fin k → Gate EdgeSpace)) (Q : Mat EdgeSpace),
      coeffTest (fun a b => C p a b q) (Q ⊗ₖ Q) =
      ((∑ x, ∑ y, coeff p q x y * Q (idx x) (idx y)) ^ 2).re :=
    fun p q Q => congrArg Complex.re (sum_coeff_tensor idx (coeff p q) Q)
  have hF_avg : ∀ (p : Word V) (M : Mat (EdgeSpace × EdgeSpace)),
      F p M = ∫ q, coeffTest (fun a b => C p a b q) M ∂(μ₀.prod νk) := by
    intro p M
    simp only [F, coeffTest, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hint_ab : ∀ a b, Integrable (fun q => (C p a b q * M a b).re) (μ₀.prod νk) :=
      fun a b => ((hC_int p a b).mul_const (M a b)).re
    simp_rw [Complex.re_sum]
    rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ fun b _ => hint_ab a b)]
    apply sum_congr rfl; intro a _
    rw [integral_finset_sum _ (fun b _ => hint_ab a b)]
    apply sum_congr rfl; intro b _
    rw [← integral_mul_const]
    exact (Complex.reCLM.integral_comp_comm ((hC_int p a b).mul_const _)).symm
  refine HaarPass.gate (haarGate EdgeSpace) e he rfl F
    (fun p a => continuous_probe_integrable (continuous_coeffTest _) (pauli2 a)) ?_ ?_
  · intro p
    simp only [avgPauliSq, dif_pos hk, probe]
    simp_rw [hF_avg p]
    have hjoint_meas : Measurable (fun w : (Ξ × (Fin (k + 1) → Gate EdgeSpace)) =>
        (form (reduced (stateUpTo l (k + 1) hk w.2 (ψ w.1)) z) p).re ^ 2) := by
      refine (Complex.continuous_re.measurable.comp ?_).pow_const 2
      refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
      refine (Finset.measurable_sum _ fun c _ => ?_).mul measurable_const
      exact ((Complex.continuous_conj.measurable.comp
        (measurable_stateUpTo l (k + 1) hk ψ hψ x c)).mul
        (measurable_stateUpTo l (k + 1) hk ψ hψ y c)).mul measurable_const
    have hnorm_k1 : ∀ ξ (u : Fin (k + 1) → Gate EdgeSpace),
        ∑ x, ∑ a, ‖stateUpTo l (k + 1) hk u (ψ ξ) x a‖ ^ 2 = 1 := by
      intro ξ u; rw [stateUpTo, applyGateListAux_norm_sq, hn ξ]
      intro pr hpr; simp only [List.mem_ofFn] at hpr
      obtain ⟨i, rfl⟩ := hpr; exact hprop _ (List.getElem_mem _)
    have hinner_int : ∀ ξ, Integrable (fun u : Fin (k + 1) → Gate EdgeSpace =>
        (form (reduced (stateUpTo l (k + 1) hk u (ψ ξ)) z) p).re ^ 2) νk1 := by
      intro ξ
      refine int_of_bound (hjoint_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (B ^ 2) (fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (form_reduced_norm_le _ (hnorm_k1 ξ u) z hz p)) 2
    have hstep1 : ∀ ξ, (∫ u, (form (reduced (stateUpTo l (k + 1) hk u (ψ ξ)) z) p).re ^ 2 ∂νk1) =
        ∫ r : Fin k → Gate EdgeSpace, ∫ U : Gate EdgeSpace,
          (form (reduced (stateUpTo l (k + 1) hk (Fin.snoc r U) (ψ ξ)) z) p).re ^ 2
          ∂haarGate EdgeSpace ∂νk := fun ξ => integral_pi_fin_succ _ k _ (hinner_int ξ)
    rw [integral_congr_ae (Filter.Eventually.of_forall hstep1)]
    have hid : ∀ ξ r (U : Gate EdgeSpace),
        (form (reduced (stateUpTo l (k + 1) hk (Fin.snoc r U) (ψ ξ)) z) p).re ^ 2 =
        coeffTest (fun a b => C p a b (ξ, r))
          (rotateCopies U (pauli2 (readPair p e) ⊗ₖ pauli2 (readPair p e))) := by
      intro ξ r U
      rw [copies_tensor, hF_pt, stateUpTo_succ, ← form_reduced_applyGate2 e he]
      have hre := form_real (applyGate2Aux e U (stateUpTo l k hk0 r (ψ ξ))) z p
      conv_rhs => rw [hre]
      norm_cast
    simp_rw [hid]
    let g : (Ξ × (Fin k → Gate EdgeSpace)) × Gate EdgeSpace → ℝ :=
      fun w => coeffTest (fun a b => C p a b w.1)
        (rotateCopies w.2 (pauli2 (readPair p e) ⊗ₖ pauli2 (readPair p e)))
    have hg_int : Integrable g ((μ₀.prod νk).prod (haarGate EdgeSpace)) := by
      let em : (Ξ × (Fin k → Gate EdgeSpace)) × Gate EdgeSpace →
          Ξ × (Fin (k + 1) → Gate EdgeSpace) := fun w => (w.1.1, Fin.snoc w.1.2 w.2)
      have hem : Measurable em := by
        refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_lambda _ fun i => ?_)
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using measurable_snd
        · simpa using (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
      have hgm : Measurable g := by
        have hcomp := hjoint_meas.comp hem
        convert hcomp using 1
        funext ⟨⟨ξ, r⟩, U⟩
        exact (hid ξ r U).symm
      refine int_of_bound hgm.aestronglyMeasurable (B ^ 2) (fun ⟨⟨ξ, r⟩, U⟩ => ?_)
      rw [show g ((ξ, r), U) = _ from (hid ξ r U).symm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (form_reduced_norm_le _ (hnorm_k1 ξ (Fin.snoc r U)) z hz p)) 2
    rw [← integral_prod (fun q => ∫ U, g (q, U) ∂haarGate EdgeSpace) hg_int.integral_prod_left]
    rw [integral_integral_swap hg_int]
  · intro p a
    simp only [avgPauliSq, dif_pos hk0, hF_avg p]
    have hpt : ∀ q : Ξ × (Fin k → Gate EdgeSpace),
        coeffTest (fun c d => C p c d q) (pauli2 a ⊗ₖ pauli2 a) =
        (form (reduced (stateUpTo l k hk0 q.2 (ψ q.1)) z) (writePair p e a)).re ^ 2 := by
      intro q
      rw [hF_pt]
      have hrest : ∀ x y, restString2 e (writePair p e a) x y = restString2 e p x y := by
        intro x y; apply prod_congr rfl; intro u hu
        have h2 : u ≠ e.2 := (mem_erase.mp hu).1
        have h1 : u ≠ e.1 := (mem_erase.mp (mem_erase.mp hu).2).1
        simp [writePair, h1, h2]
      have hmem2 : e.2 ∈ (univ : Finset V).erase e.1 := mem_erase.mpr ⟨he.symm, mem_univ _⟩
      have hfm : ∑ x, ∑ y, coeff p q x y * pauli2 a (idx x) (idx y) =
          form (reduced (stateUpTo l k hk0 q.2 (ψ q.1)) z) (writePair p e a) := by
        apply sum_congr rfl; intro x _
        apply sum_congr rfl; intro y _
        simp only [coeff, mul_assoc]
        congr 1
        rw [stringEntry, ← Finset.mul_prod_erase _ _ (mem_univ e.1),
          ← Finset.mul_prod_erase _ _ hmem2]
        have hrw := read_write p e he a
        have hw1 : writePair p e a e.1 = a.1 := congrArg Prod.fst hrw
        have hw2 : writePair p e a e.2 = a.2 := congrArg Prod.snd hrw
        have hr := hrest x y
        rw [hw1, hw2, ← restString2, hr, pauli2, Matrix.kronecker_apply]; ring
      rw [hfm]
      have hre := form_real (stateUpTo l k hk0 q.2 (ψ q.1)) z (writePair p e a)
      conv_lhs => rw [hre]
      norm_cast
    simp_rw [hpt]
    have hint_k : Integrable (fun q : Ξ × (Fin k → Gate EdgeSpace) =>
        (form (reduced (stateUpTo l k hk0 q.2 (ψ q.1)) z) (writePair p e a)).re ^ 2) (μ₀.prod νk) := by
      have hm : Measurable (fun q : Ξ × (Fin k → Gate EdgeSpace) =>
          (form (reduced (stateUpTo l k hk0 q.2 (ψ q.1)) z) (writePair p e a)).re ^ 2) := by
        refine (Complex.continuous_re.measurable.comp ?_).pow_const 2
        refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
        refine (Finset.measurable_sum _ fun c _ => ?_).mul measurable_const
        exact ((Complex.continuous_conj.measurable.comp
          (measurable_stateUpTo l k hk0 ψ hψ x c)).mul
          (measurable_stateUpTo l k hk0 ψ hψ y c)).mul measurable_const
      refine int_of_bound hm.aestronglyMeasurable (B ^ 2) (fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (form_reduced_norm_le _ (hnorm_k q) z hz (writePair p e a))) 2
    exact integral_prod _ hint_k

/-- Absorbing single-qubit output rotations into `l` transforms `avgPauliSq` of `Z_S`
into the `relaxed U`-weighted sum over all Pauli strings supported on `S`. -/
theorem avgPauliSq_relax_zWord {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1)
    (hψ : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (l : List (V × V)) (hprop : ∀ e ∈ l, e.1 ≠ e.2)
    (U : Finset V) (hU : ∀ v ∈ U, ∃ e ∈ l, v = e.1 ∨ v = e.2)
    (S : Finset V) (hS : S ⊆ U) :
    avgPauliSq μ₀ ψ z l l.length (zWord S) =
      ∑ p : Word V, if wordSupport p = S then
        relaxed U p * avgPauliSq μ₀ ψ z l l.length p else 0 := by
  let νl : Measure (Fin l.length → Gate EdgeSpace) := Measure.pi fun _ => haarGate EdgeSpace
  let νW : Measure (V → Gate Qubit) := Measure.pi fun _ => haarGate Qubit
  have hrel : ∀ p : Word V, wordSupport p = S → relaxed U p = (1 / 3 : ℝ) ^ S.card := by
    intro p hp
    unfold relaxed
    have he : ∀ v : V, relaxedSite (color U v) (p v) = if v ∈ S then (1 / 3 : ℝ) else 1 := by
      intro v
      have hv : p v ≠ 0 ↔ v ∈ S := by
        rw [← hp, wordSupport, mem_filter]; simp
      by_cases hvs : v ∈ S
      · have h1 : p v ≠ 0 := hv.mpr hvs
        rw [if_pos hvs, relaxedSite, if_neg h1, color, decide_eq_true (hS hvs), if_pos rfl]
      · have hpv : p v = 0 := not_not.mp (mt hv.mp hvs)
        rw [if_neg hvs, relaxedSite, if_pos hpv]
    simp_rw [he]
    rw [Finset.prod_ite, filter_mem_eq_inter, univ_inter, prod_const, prod_const_one, mul_one]
  have hpt : ∀ φ : Config V → A → ℂ,
      (∫ u, (form (reduced (stateUpTo l l.length le_rfl u φ) z) (zWord S)).re ^ 2 ∂νl) =
      (1 / 3 : ℝ) ^ S.card * ∑ p : Word V, if wordSupport p = S then
        (∫ u, (form (reduced (stateUpTo l l.length le_rfl u φ) z) p).re ^ 2 ∂νl) else 0 := by
    intro φ
    have hrot : ∀ W : V → Gate Qubit,
        (∫ u, (form (reduced (stateUpTo l l.length le_rfl u φ) z) (zWord S)).re ^ 2 ∂νl) =
        ∫ u, (form (reduced (applyGate1ListAux W U.toList
          (stateUpTo l l.length le_rfl u φ)) z) (zWord S)).re ^ 2 ∂νl := by
      intro W
      obtain ⟨Lrot, hLrot⟩ := applyGateList_absorb_last l hprop U.toList
        (fun v hv => hU v (Finset.mem_toList.mp hv)) W
      symm
      have heqW : (fun u : Fin l.length → Gate EdgeSpace =>
          (form (reduced (applyGate1ListAux W U.toList
            (stateUpTo l l.length le_rfl u φ)) z) (zWord S)).re ^ 2) =
          (fun u : Fin l.length → Gate EdgeSpace =>
          (form (reduced (stateUpTo l l.length le_rfl (fun i => Lrot i * u i) φ) z) (zWord S)).re ^ 2) := by
        funext u
        rw [show applyGate1ListAux W U.toList (stateUpTo l l.length le_rfl u φ) =
            stateUpTo l l.length le_rfl (fun i => Lrot i * u i) φ from
          funext fun x => funext fun a => congrFun (hLrot u (fun y => φ y a)) x]
      rw [heqW]
      let g : (Fin l.length → Gate EdgeSpace) → ℝ := fun u =>
        (form (reduced (stateUpTo l l.length le_rfl u φ) z) (zWord S)).re ^ 2
      exact (gate_pi_left_invariant Lrot).integral_comp
        (MeasurableEquiv.piCongrRight (fun i => MeasurableEquiv.mulLeft (Lrot i))).measurableEmbedding g
    have havg : (∫ u, (form (reduced (stateUpTo l l.length le_rfl u φ) z) (zWord S)).re ^ 2 ∂νl) =
        ∫ W, ∫ u, (form (reduced (applyGate1ListAux W U.toList
          (stateUpTo l l.length le_rfl u φ)) z) (zWord S)).re ^ 2 ∂νl ∂νW := by
      simp_rw [← hrot]
      simp [νW]
    rw [havg]
    have hcont_u : ∀ x a, Continuous (fun u : Fin l.length → Gate EdgeSpace =>
        stateUpTo l l.length le_rfl u φ x a) := by
      intro x a
      have hc := applyGateList_continuous (ψ := fun _ y => φ y a)
        (List.ofFn fun i : Fin l.length => (l[i.1], fun u : Fin l.length → Gate EdgeSpace => u i))
        (fun pr hpr => by simp only [List.mem_ofFn] at hpr; obtain ⟨i, rfl⟩ := hpr; exact continuous_apply i)
        (fun _ => continuous_const) x
      simpa [stateUpTo, applyGateListAux, List.map_ofFn, Function.comp_def] using hc
    have hcont_Wu : Continuous (fun q : (V → Gate Qubit) × (Fin l.length → Gate EdgeSpace) =>
        (form (reduced (applyGate1ListAux q.1 U.toList
          (stateUpTo l l.length le_rfl q.2 φ)) z) (zWord S)).re ^ 2) :=
      continuous_form_sq (continuous_applyGate1ListAux Prod.fst
        (fun v => (continuous_apply v).comp continuous_fst) U.toList
        (fun x a => (hcont_u x a).comp continuous_snd)) z _
    have hint_Wu : Integrable (fun q : (V → Gate Qubit) × (Fin l.length → Gate EdgeSpace) =>
        (form (reduced (applyGate1ListAux q.1 U.toList
          (stateUpTo l l.length le_rfl q.2 φ)) z) (zWord S)).re ^ 2) (νW.prod νl) :=
      hcont_Wu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_integral_swap hint_Wu]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun u =>
      haar_prod_zWord_sq_subset U.toList (Finset.nodup_toList U) S
        (by simpa using hS) (stateUpTo l l.length le_rfl u φ) z)]
    rw [integral_const_mul, integral_finset_sum]
    · congr 1; apply sum_congr rfl; intro p _
      split_ifs <;> simp
    · intro p _
      split_ifs
      · exact integrable_gate_pi (continuous_form_sq hcont_u z p)
      · exact integrable_const 0
  have hint_p : ∀ p : Word V, Integrable (fun ξ => ∫ u,
      (form (reduced (stateUpTo l l.length le_rfl u (ψ ξ)) z) p).re ^ 2 ∂νl) μ₀ := by
    intro p
    let B : ℝ := (Fintype.card (Config V) : ℝ) ^ 2
    have hjm : Measurable (fun q : Ξ × (Fin l.length → Gate EdgeSpace) =>
        (form (reduced (stateUpTo l l.length le_rfl q.2 (ψ q.1)) z) p).re ^ 2) := by
      refine (Complex.continuous_re.measurable.comp ?_).pow_const 2
      refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
      refine (Finset.measurable_sum _ fun c _ => ?_).mul measurable_const
      exact ((Complex.continuous_conj.measurable.comp
        (measurable_stateUpTo l l.length le_rfl ψ hψ x c)).mul
        (measurable_stateUpTo l l.length le_rfl ψ hψ y c)).mul measurable_const
    have hji : Integrable (fun q : Ξ × (Fin l.length → Gate EdgeSpace) =>
        (form (reduced (stateUpTo l l.length le_rfl q.2 (ψ q.1)) z) p).re ^ 2) (μ₀.prod νl) := by
      refine int_of_bound hjm.aestronglyMeasurable (B ^ 2) (fun q => ?_)
      have hnq : ∑ x, ∑ a, ‖stateUpTo l l.length le_rfl q.2 (ψ q.1) x a‖ ^ 2 = 1 := by
        rw [stateUpTo, applyGateListAux_norm_sq, hn q.1]
        intro pr hpr; simp only [List.mem_ofFn] at hpr
        obtain ⟨i, rfl⟩ := hpr; exact hprop _ (List.getElem_mem _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (form_reduced_norm_le _ hnq z hz p)) 2
    exact hji.integral_prod_left
  simp only [avgPauliSq, dif_pos le_rfl]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => hpt (ψ ξ))]
  rw [integral_const_mul, integral_finset_sum]
  · rw [Finset.mul_sum]
    apply sum_congr rfl; intro p _
    by_cases hp : wordSupport p = S
    · simp only [if_pos hp, hrel p hp]; rfl
    · simp [hp]
  · intro p _
    by_cases hp : wordSupport p = S
    · simpa [hp] using hint_p p
    · simp [hp]

theorem avgPauliSq_relax_family {V A Ξ : Type} [DecidableEq V] [Fintype V] [Fintype A]
    [MeasurableSpace Ξ] {r : ℕ} (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config V → A → ℂ) (hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1)
    (hψ : ∀ x a, Measurable (fun ξ => ψ ξ x a))
    (z : A → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (l : List (V × V)) (hprop : ∀ e ∈ l, e.1 ≠ e.2)
    (U : Finset V) (hU : ∀ v ∈ U, ∃ e ∈ l, v = e.1 ∨ v = e.2)
    (marks : Fin r → Set (Set V)) (family : Finset (Finset V))
    (hfam_sub : ∀ S ∈ family, S ⊆ U) (hfam_hit : ∀ S ∈ family, hitsAll marks S) :
    (∑ S ∈ family, avgPauliSq μ₀ ψ z l l.length (zWord S)) =
      ∑ p : Word V, selected U marks family p * avgPauliSq μ₀ ψ z l l.length p := by
  have hterm : ∀ S ∈ family, avgPauliSq μ₀ ψ z l l.length (zWord S) =
      ∑ p : Word V, if wordSupport p = S then
        relaxed U p * avgPauliSq μ₀ ψ z l l.length p else 0 :=
    fun S hS => avgPauliSq_relax_zWord μ₀ ψ hn hψ z hz l hprop U hU S (hfam_sub S hS)
  rw [sum_congr rfl hterm, sum_comm]
  apply sum_congr rfl; intro p _
  rw [Finset.sum_ite_eq, selected]
  by_cases hp : wordSupport p ∈ family
  · simp [hp, hfam_hit _ hp]
  · simp [hp]

end
end FinalLayer.Repaired
