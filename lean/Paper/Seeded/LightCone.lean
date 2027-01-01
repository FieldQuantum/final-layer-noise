import Paper.Seeded.Circuit
import FinalLayer.JointPair

/-!
# Concrete Backward Light Cones and Exact Light-Cone Factorization

This module proves the causal light-cone factorization property directly on the
concrete depth-`d` four-matching 2D quantum circuit (`Paper.Seeded.Circuit`):

1. **Product-state preservation:** `|0^n⟩` is a unit product state across any
   bipartition `(C, Cᶜ)`, preserved by gates wholly inside `C` or wholly outside `C`.
2. **Causal gate cancellation (`innerState_backwardCone_eq`):** for any observable
   `O` supported on `S`, deleting all gates outside the backward light cone
   `backwardCone S layers` leaves `⟨ψ | O | ψ⟩` identically unchanged.
3. **Exact light-cone factorization (`circuit_light_cone_factorization`):**
   whenever `gridDist a b > 2 * d` for all `a ∈ A, b ∈ B`,
   `walsh (circuitBorn L d U) (A ∪ B) = walsh (circuitBorn L d U) A * walsh (circuitBorn L d U) B`.
4. **Concrete instantiation of `FinalLayer.LocalMoments` (`circuit_localMoments`).**
-/

set_option autoImplicit false
namespace Paper.Seeded.LightCone
open Finset Matrix FinalLayer Paper.Seeded.Circuit
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ## 1. Product States Across a Bipartition `(C, Cᶜ)` -/

/-- A normalized product state across the bipartition `(C, Cᶜ)`. -/
def IsUnitProduct (C : Finset V) (ψ : State V) : Prop :=
  ∃ (ψ₁ : ({v : V // v ∈ C} → Qubit) → ℂ) (ψ₂ : ({v : V // v ∉ C} → Qubit) → ℂ),
    (∑ a, ‖ψ₁ a‖ ^ 2 = 1) ∧
    (∑ b, ‖ψ₂ b‖ ^ 2 = 1) ∧
    ∀ x : Config V, ψ x = ψ₁ (fun v => x v.1) * ψ₂ (fun v => x v.1)

/-- The canonical bipartition equivalence `Config V ≃ (C → Qubit) × (Cᶜ → Qubit)`. -/
def splitConfig (C : Finset V) :
    Config V ≃ (({v : V // v ∈ C} → Qubit) × ({v : V // v ∉ C} → Qubit)) where
  toFun x := (fun v => x v.1, fun v => x v.1)
  invFun p v := if h : v ∈ C then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
  left_inv x := by funext v; by_cases h : v ∈ C <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext v; simp [v.2]
    · funext v; simp [v.2]

/-- `|0^n⟩` is a unit product state across every bipartition `C`. -/
theorem ketZero_isUnitProduct (C : Finset V) : IsUnitProduct C (ketZero V) := by
  let ψ₁ : ({v : V // v ∈ C} → Qubit) → ℂ := fun a => if a = (fun _ => 0) then 1 else 0
  let ψ₂ : ({v : V // v ∉ C} → Qubit) → ℂ := fun b => if b = (fun _ => 0) then 1 else 0
  refine ⟨ψ₁, ψ₂, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single (fun _ => (0 : Qubit))]
    · simp [ψ₁]
    · intro a _ ha; simp [ψ₁, ha]
    · intro h; exact absurd (mem_univ _) h
  · rw [Finset.sum_eq_single (fun _ => (0 : Qubit))]
    · simp [ψ₂]
    · intro b _ hb; simp [ψ₂, hb]
    · intro h; exact absurd (mem_univ _) h
  · intro x
    unfold ketZero
    simp only [ψ₁, ψ₂]
    by_cases hx : x = (fun _ => 0)
    · subst hx; simp
    · have hnot : ¬ ((fun v : {v // v ∈ C} => x v.1) = (fun _ => 0) ∧
          (fun v : {v // v ∉ C} => x v.1) = (fun _ => 0)) := by
        rintro ⟨h1, h2⟩
        apply hx
        funext v
        by_cases hv : v ∈ C
        · exact congrFun h1 ⟨v, hv⟩
        · exact congrFun h2 ⟨v, hv⟩
      rw [if_neg hx]
      by_cases h1 : (fun v : {v // v ∈ C} => x v.1) = (fun _ => 0)
      · have h2 : (fun v : {v // v ∉ C} => x v.1) ≠ (fun _ => 0) := fun h => hnot ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]

/-- A 2-qubit gate with both endpoints inside `C` preserves `IsUnitProduct C`. -/
theorem applyGate_preserves_product_in {C : Finset V} {e : V × V}
    (he : e.1 ≠ e.2) (h1 : e.1 ∈ C) (h2 : e.2 ∈ C)
    (U : Gate EdgeSpace) {ψ : State V} (hψ : IsUnitProduct C ψ) :
    IsUnitProduct C (applyGate e U ψ) := by
  rcases hψ with ⟨ψ₁, ψ₂, hn1, hn2, hfac⟩
  let e' : {v : V // v ∈ C} × {v : V // v ∈ C} := (⟨e.1, h1⟩, ⟨e.2, h2⟩)
  have he' : e'.1 ≠ e'.2 := fun h => he (congrArg Subtype.val h)
  let ψ₁' : State {v : V // v ∈ C} := applyGate e' U ψ₁
  refine ⟨ψ₁', ψ₂, ?_, hn2, ?_⟩
  · change normSqState (applyGate e' U ψ₁) = 1
    rw [applyGate_normSq he' U ψ₁]
    exact hn1
  · intro x
    unfold applyGate
    simp only [ψ₁', applyGate, e']
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [hfac, mul_assoc]
    congr 1
    congr 1
    · congr 1
      funext v
      by_cases hv1 : v = ⟨e.1, h1⟩
      · subst hv1; simp
      · have hv1' : v.1 ≠ e.1 := fun h => hv1 (Subtype.ext h)
        by_cases hv2 : v = ⟨e.2, h2⟩
        · subst hv2; simp [hv1, hv1']
        · have hv2' : v.1 ≠ e.2 := fun h => hv2 (Subtype.ext h)
          simp [hv1, hv1', hv2, hv2']
    · congr 1
      funext v
      have hv1 : v.1 ≠ e.1 := fun h => v.2 (h ▸ h1)
      have hv2 : v.1 ≠ e.2 := fun h => v.2 (h ▸ h2)
      simp [hv1, hv2]

/-- A 2-qubit gate with both endpoints outside `C` preserves `IsUnitProduct C`. -/
theorem applyGate_preserves_product_out {C : Finset V} {e : V × V}
    (he : e.1 ≠ e.2) (h1 : e.1 ∉ C) (h2 : e.2 ∉ C)
    (U : Gate EdgeSpace) {ψ : State V} (hψ : IsUnitProduct C ψ) :
    IsUnitProduct C (applyGate e U ψ) := by
  rcases hψ with ⟨ψ₁, ψ₂, hn1, hn2, hfac⟩
  let e' : {v : V // v ∉ C} × {v : V // v ∉ C} := (⟨e.1, h1⟩, ⟨e.2, h2⟩)
  have he' : e'.1 ≠ e'.2 := fun h => he (congrArg Subtype.val h)
  let ψ₂' : State {v : V // v ∉ C} := applyGate e' U ψ₂
  refine ⟨ψ₁, ψ₂', hn1, ?_, ?_⟩
  · change normSqState (applyGate e' U ψ₂) = 1
    rw [applyGate_normSq he' U ψ₂]
    exact hn2
  · intro x
    unfold applyGate
    simp only [ψ₂', applyGate, e']
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [hfac]
    have hL : (fun v : {v // v ∈ C} =>
        Function.update (Function.update x e.2 a.2) e.1 a.1 v.1) = (fun v => x v.1) := by
      funext v
      have hv1 : v.1 ≠ e.1 := fun h => h1 (h ▸ v.2)
      have hv2 : v.1 ≠ e.2 := fun h => h2 (h ▸ v.2)
      simp [hv1, hv2]
    have hR : (fun v : {v // v ∉ C} =>
        Function.update (Function.update x e.2 a.2) e.1 a.1 v.1) =
        Function.update (Function.update (fun v => x v.1) ⟨e.2, h2⟩ a.2) ⟨e.1, h1⟩ a.1 := by
      funext v
      by_cases hv1 : v = ⟨e.1, h1⟩
      · subst hv1; simp
      · have hv1' : v.1 ≠ e.1 := fun h => hv1 (Subtype.ext h)
        by_cases hv2 : v = ⟨e.2, h2⟩
        · subst hv2; simp [hv1, hv1']
        · have hv2' : v.1 ≠ e.2 := fun h => hv2 (Subtype.ext h)
          simp [hv1, hv1', hv2, hv2']
    rw [hL, hR]
    ring

/-- Any gate list with no gates crossing the cut `(C, Cᶜ)` preserves `IsUnitProduct C`. -/
theorem applyGateList_preserves_product {C : Finset V}
    (gates : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gates, g.1 ≠ g.2.1)
    (hno_cross : ∀ g ∈ gates, (g.1 ∈ C ∧ g.2.1 ∈ C) ∨ (g.1 ∉ C ∧ g.2.1 ∉ C))
    {ψ : State V} (hψ : IsUnitProduct C ψ) :
    IsUnitProduct C (applyGateList gates ψ) := by
  induction gates generalizing ψ with
  | nil => exact hψ
  | cons g gs ih =>
    change IsUnitProduct C (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ))
    apply ih (fun g' hg' => hprop g' (List.mem_cons_of_mem g hg'))
             (fun g' hg' => hno_cross g' (List.mem_cons_of_mem g hg'))
    rcases hno_cross g List.mem_cons_self with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact applyGate_preserves_product_in (hprop g List.mem_cons_self) h1 h2 g.2.2 hψ
    · exact applyGate_preserves_product_out (hprop g List.mem_cons_self) h1 h2 g.2.2 hψ

/-- On a unit product state across `(C, Cᶜ)`, the Pauli-`Z` expectation value of `A ∪ B`
(with `A ⊆ C`, `B ∩ C = ∅`) factors into the product of the individual expectations. -/
theorem product_expectZ_factor {C A B : Finset V} {ψ : State V}
    (hψ : IsUnitProduct C ψ) (hA : A ⊆ C) (hB : Disjoint B C) :
    walsh (bornProb ψ) (A ∪ B) = walsh (bornProb ψ) A * walsh (bornProb ψ) B := by
  rcases hψ with ⟨ψ₁, ψ₂, hn1, hn2, hfac⟩
  have hdisj : Disjoint A B := Disjoint.mono_left hA hB.symm
  have hwalsh : ∀ S : Finset V,
      walsh (bornProb ψ) S =
      ∑ x : Config V, (∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1) * ‖ψ x‖ ^ 2 := by
    intro S
    rw [walsh_bornProb_eq_expectZ]
    unfold innerState applyZ
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro x _
    have hr : star (ψ x) * (((∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) * ψ x) =
        (((∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) * (ψ x * star (ψ x))) := by ring
    rw [hr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hwalsh (A ∪ B), hwalsh A, hwalsh B]
  let sA : ({v : V // v ∈ C} → Qubit) → ℝ :=
    fun a => ∏ v ∈ A.attach, if a ⟨v.1, hA v.2⟩ = 1 then (-1 : ℝ) else 1
  let sB : ({v : V // v ∉ C} → Qubit) → ℝ :=
    fun b => ∏ v ∈ B.attach, if b ⟨v.1, Finset.disjoint_left.mp hB v.2⟩ = 1 then (-1 : ℝ) else 1
  have hprodA : ∀ x : Config V,
      (∏ v ∈ A, if x v = 1 then (-1 : ℝ) else 1) = sA (fun v => x v.1) := by
    intro x
    unfold sA
    rw [← Finset.prod_attach A (fun v => if x v = 1 then (-1 : ℝ) else 1)]
  have hprodB : ∀ x : Config V,
      (∏ v ∈ B, if x v = 1 then (-1 : ℝ) else 1) = sB (fun v => x v.1) := by
    intro x
    unfold sB
    rw [← Finset.prod_attach B (fun v => if x v = 1 then (-1 : ℝ) else 1)]
  have hnorm : ∀ x : Config V,
      ‖ψ x‖ ^ 2 = ‖ψ₁ (fun v => x v.1)‖ ^ 2 * ‖ψ₂ (fun v => x v.1)‖ ^ 2 := by
    intro x
    rw [hfac x, norm_mul, mul_pow]
  have hsplit : ∀ (f₁ : ({v : V // v ∈ C} → Qubit) → ℝ)
      (f₂ : ({v : V // v ∉ C} → Qubit) → ℝ),
      (∑ x : Config V, f₁ (fun v => x v.1) * f₂ (fun v => x v.1)) =
      (∑ a, f₁ a) * (∑ b, f₂ b) := by
    intro f₁ f₂
    rw [← Equiv.sum_comp (splitConfig C).symm, Fintype.sum_prod_type, Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    have h1 : (fun v : {v // v ∈ C} => (splitConfig C).symm (a, b) v.1) = a := by
      funext v; simp [splitConfig, v.2]
    have h2 : (fun v : {v // v ∉ C} => (splitConfig C).symm (a, b) v.1) = b := by
      funext v; simp [splitConfig, v.2]
    rw [h1, h2]
  have hAB : (∑ x : Config V, (∏ v ∈ A ∪ B, if x v = 1 then (-1 : ℝ) else 1) * ‖ψ x‖ ^ 2) =
      (∑ a, sA a * ‖ψ₁ a‖ ^ 2) * (∑ b, sB b * ‖ψ₂ b‖ ^ 2) := by
    rw [← hsplit]
    apply sum_congr rfl
    intro x _
    rw [Finset.prod_union hdisj, hprodA x, hprodB x, hnorm x]
    ring
  have hA' : (∑ x : Config V, (∏ v ∈ A, if x v = 1 then (-1 : ℝ) else 1) * ‖ψ x‖ ^ 2) =
      (∑ a, sA a * ‖ψ₁ a‖ ^ 2) * 1 := by
    conv_rhs => rw [← hn2]
    rw [← hsplit]
    apply sum_congr rfl
    intro x _
    rw [hprodA x, hnorm x]
    ring
  have hB' : (∑ x : Config V, (∏ v ∈ B, if x v = 1 then (-1 : ℝ) else 1) * ‖ψ x‖ ^ 2) =
      1 * (∑ b, sB b * ‖ψ₂ b‖ ^ 2) := by
    conv_rhs => rw [← hn1]
    rw [← hsplit]
    apply sum_congr rfl
    intro x _
    rw [hprodB x, hnorm x]
    ring
  rw [hAB, hA', hB', mul_one, one_mul]

/-! ## 2. Adjoint / Inverse of Gate Lists and Operator Support -/

/-- Inverse (adjoint) of a gate list: reverse order and star each unitary. -/
def applyGateListInv (gates : List (V × V × Gate EdgeSpace)) (ψ : State V) : State V :=
  applyGateList (gates.reverse.map fun g => (g.1, g.2.1, star g.2.2)) ψ

omit [Fintype V] in
theorem applyGate_star_mul {e : V × V} (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ : State V) :
    applyGate e (star U) (applyGate e U ψ) = ψ := by
  have h1 : star U * U = 1 := Subtype.ext (unitary.coe_star_mul_self U)
  rw [← applyGate_mul he, h1, applyGate_one]

omit [Fintype V] in
theorem applyGate_mul_star {e : V × V} (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ : State V) :
    applyGate e U (applyGate e (star U) ψ) = ψ := by
  have h1 : U * star U = 1 := Subtype.ext (unitary.coe_mul_star_self U)
  rw [← applyGate_mul he, h1, applyGate_one]

theorem applyGate_adjoint {e : V × V} (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ φ : State V) :
    innerState (applyGate e U ψ) φ = innerState ψ (applyGate e (star U) φ) := by
  have h := applyGate_inner he U ψ (applyGate e (star U) φ)
  rw [applyGate_mul_star he] at h
  exact h

theorem applyGateList_inner (gates : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gates, g.1 ≠ g.2.1) (ψ φ : State V) :
    innerState (applyGateList gates ψ) (applyGateList gates φ) = innerState ψ φ := by
  induction gates generalizing ψ φ with
  | nil => rfl
  | cons g gs ih =>
    change innerState (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ))
                      (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 φ)) = innerState ψ φ
    rw [ih (fun g' hg' => hprop g' (List.mem_cons_of_mem g hg'))]
    exact applyGate_inner (hprop g List.mem_cons_self) g.2.2 ψ φ

theorem applyGateList_adjoint (gates : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gates, g.1 ≠ g.2.1) (ψ φ : State V) :
    innerState (applyGateList gates ψ) φ = innerState ψ (applyGateListInv gates φ) := by
  induction gates generalizing ψ φ with
  | nil => rfl
  | cons g gs ih =>
    change innerState (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ)) φ = _
    rw [ih (fun g' hg' => hprop g' (List.mem_cons_of_mem g hg'))]
    rw [applyGate_adjoint (hprop g List.mem_cons_self)]
    unfold applyGateListInv applyGateList
    simp [List.reverse_cons, List.map_append, List.foldl_append]

/-- An operator `O : State V → State V` is supported on `S` if it commutes with every
2-qubit gate whose endpoints lie outside `S`. -/
def SupportedOn (S : Finset V) (O : State V → State V) : Prop :=
  ∀ (e : V × V) (U : Gate EdgeSpace) (ψ : State V),
    e.1 ∉ S → e.2 ∉ S → O (applyGate e U ψ) = applyGate e U (O ψ)

omit [Fintype V] in
theorem applyZ_supportedOn {A S : Finset V} (hAS : A ⊆ S) :
    SupportedOn S (applyZ A) := by
  intro e U ψ h1 h2
  funext x
  unfold applyZ applyGate
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  have hprod : (∏ v ∈ A, if Function.update (Function.update x e.2 a.2) e.1 a.1 v = 1
      then (-1 : ℝ) else 1) = (∏ v ∈ A, if x v = 1 then (-1 : ℝ) else 1) := by
    apply prod_congr rfl
    intro v hv
    have hv1 : v ≠ e.1 := fun h => h1 (h ▸ hAS hv)
    have hv2 : v ≠ e.2 := fun h => h2 (h ▸ hAS hv)
    simp [hv1, hv2]
  simp only [hprod]
  ring

omit [Fintype V] in
theorem applyGateList_comm_gate (gates : List (V × V × Gate EdgeSpace))
    {e : V × V} (hdisj : ∀ g ∈ gates, e.1 ≠ g.1 ∧ e.1 ≠ g.2.1 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2.1)
    (U : Gate EdgeSpace) (ψ : State V) :
    applyGateList gates (applyGate e U ψ) = applyGate e U (applyGateList gates ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applyGateList gs (applyGate (g.1, g.2.1) g.2.2 (applyGate e U ψ)) =
      applyGate e U (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ))
    have hg := hdisj g List.mem_cons_self
    rw [applyGate_comm hg.1.symm hg.2.2.1.symm hg.2.1.symm hg.2.2.2.symm,
        ih (fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg'))]

omit [Fintype V] in
/-- Heisenberg conjugation by a gate list supported inside `S'` sends any `SupportedOn S`
operator (with `S ⊆ S'`) to a `SupportedOn S'` operator! -/
theorem conjugate_supportedOn {S S' : Finset V} (hsub : S ⊆ S')
    {O : State V → State V} (hO : SupportedOn S O)
    (gates : List (V × V × Gate EdgeSpace))
    (hin : ∀ g ∈ gates, g.1 ∈ S' ∧ g.2.1 ∈ S') :
    SupportedOn S' (fun φ => applyGateListInv gates (O (applyGateList gates φ))) := by
  intro e U ψ he1 he2
  dsimp only
  have hdisj : ∀ g ∈ gates, e.1 ≠ g.1 ∧ e.1 ≠ g.2.1 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2.1 := by
    intro g hg
    have hgin := hin g hg
    exact ⟨fun h => he1 (h ▸ hgin.1), fun h => he1 (h ▸ hgin.2),
           fun h => he2 (h ▸ hgin.1), fun h => he2 (h ▸ hgin.2)⟩
  have hdisj_inv : ∀ g ∈ (gates.reverse.map fun g => (g.1, g.2.1, star g.2.2)),
      e.1 ≠ g.1 ∧ e.1 ≠ g.2.1 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2.1 := by
    intro g hg
    simp only [List.mem_map, List.mem_reverse] at hg
    rcases hg with ⟨g', hg', rfl⟩
    exact hdisj g' hg'
  rw [applyGateList_comm_gate gates hdisj U ψ,
      hO e U _ (fun h => he1 (hsub h)) (fun h => he2 (hsub h)),
      applyGateListInv, applyGateList_comm_gate _ hdisj_inv U _]
  rfl

/-- A gate list disjoint from `S` cancels out of `⟨ψ | O | ψ⟩` for any `SupportedOn S O`. -/
theorem innerState_cancel_outside {S : Finset V} {O : State V → State V} (hO : SupportedOn S O)
    (gates : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gates, g.1 ≠ g.2.1)
    (hdisj : ∀ g ∈ gates, g.1 ∉ S ∧ g.2.1 ∉ S) (ψ : State V) :
    innerState (applyGateList gates ψ) (O (applyGateList gates ψ)) =
    innerState ψ (O ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change innerState (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ))
                      (O (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ))) = _
    rw [ih (fun g' hg' => hprop g' (List.mem_cons_of_mem g hg'))
          (fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg'))]
    have hg := hdisj g List.mem_cons_self
    rw [hO (g.1, g.2.1) g.2.2 ψ hg.1 hg.2,
        applyGate_inner (hprop g List.mem_cons_self)]

omit [Fintype V] in
/-- Partition a list of pairwise vertex-disjoint gates into `p`-gates followed by `!p`-gates. -/
theorem layer_split_comm (gates : List (V × V × Gate EdgeSpace))
    (p : V × V × Gate EdgeSpace → Bool)
    (hdisj : ∀ g₁ ∈ gates, ∀ g₂ ∈ gates, p g₁ = true → p g₂ = false →
      g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2.1 ∧ g₁.2.1 ≠ g₂.1 ∧ g₁.2.1 ≠ g₂.2.1) (ψ : State V) :
    applyGateList gates ψ =
      applyGateList (gates.filter fun g => !p g)
        (applyGateList (gates.filter p) ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hdisj_gs : ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, p g₁ = true → p g₂ = false →
        g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2.1 ∧ g₁.2.1 ≠ g₂.1 ∧ g₁.2.1 ≠ g₂.2.1 :=
      fun g₁ h1 g₂ h2 => hdisj g₁ (List.mem_cons_of_mem g h1) g₂ (List.mem_cons_of_mem g h2)
    change applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ) = _
    rw [ih hdisj_gs]
    cases hp : p g
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      change applyGateList (gs.filter fun g => !p g)
          (applyGateList (gs.filter p) (applyGate (g.1, g.2.1) g.2.2 ψ)) =
        applyGateList (gs.filter fun g => !p g)
          (applyGate (g.1, g.2.1) g.2.2 (applyGateList (gs.filter p) ψ))
      apply congrArg (applyGateList (gs.filter fun g => !p g))
      exact applyGateList_comm_gate (e := (g.1, g.2.1)) (gs.filter p) (fun h hh => by
        obtain ⟨hmem, hpt⟩ := List.mem_filter.mp hh
        have hd := hdisj h (List.mem_cons_of_mem g hmem) g List.mem_cons_self hpt hp
        exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩) g.2.2 ψ
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      rfl

/-! ## 3. Layered Backward Light Cones on the `L × L` Grid -/

/-- The `r`-ball around a subset `A ⊆ Site L` in the Manhattan graph metric `gridDist`. -/
def ball {L : ℕ} (A : Finset (Site L)) (r : ℕ) : Finset (Site L) :=
  univ.filter fun x => ∃ a ∈ A, gridDist x a ≤ r

theorem subset_ball {L : ℕ} (A : Finset (Site L)) (r : ℕ) : A ⊆ ball A r := by
  intro a ha
  exact mem_filter.mpr ⟨mem_univ a, a, ha, by simp [gridDist_self]⟩

theorem ball_mono {L : ℕ} {A : Finset (Site L)} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ball A r₁ ⊆ ball A r₂ := by
  intro x hx
  obtain ⟨_, a, ha, hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ x, a, ha, hd.trans h⟩

theorem ball_ball_subset {L : ℕ} (A : Finset (Site L)) (r₁ r₂ : ℕ) :
    ball (ball A r₁) r₂ ⊆ ball A (r₁ + r₂) := by
  intro x hx
  obtain ⟨_, y, hy, hxy⟩ := mem_filter.mp hx
  obtain ⟨_, a, ha, hya⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_univ x, a, ha, (gridDist_triangle x y a).trans (by omega)⟩

theorem ball_union {L : ℕ} (A B : Finset (Site L)) (r : ℕ) :
    ball (A ∪ B) r = ball A r ∪ ball B r := by
  ext x
  simp only [ball, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨a, ha | hb, hd⟩
    · exact Or.inl ⟨a, ha, hd⟩
    · exact Or.inr ⟨a, hb, hd⟩
  · rintro (⟨a, ha, hd⟩ | ⟨b, hb, hd⟩)
    · exact ⟨a, Or.inl ha, hd⟩
    · exact ⟨b, Or.inr hb, hd⟩

/-- If `gridDist a b > 2 * d` for all `a ∈ A, b ∈ B`, their `d`-balls are disjoint. -/
theorem disjoint_ball_of_sep {L d : ℕ} {A B : Finset (Site L)}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2 * d < gridDist a b) :
    Disjoint (ball A d) (ball B d) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨_, a, ha, hda⟩ := mem_filter.mp hxA
  obtain ⟨_, b, hb, hdb⟩ := mem_filter.mp hxB
  have htri : gridDist a b ≤ gridDist a x + gridDist x b := gridDist_triangle a x b
  rw [gridDist_symm a x] at htri
  have hlt := hsep a ha b hb
  omega

/-- If an edge `e` of length 1 meets `A`, both of its endpoints lie in `ball A 1`. -/
theorem edge_in_ball_one {L : ℕ} {A : Finset (Site L)} {e : Site L × Site L}
    (hlen : gridDist e.1 e.2 = 1) (hmeet : e.1 ∈ A ∨ e.2 ∈ A) :
    e.1 ∈ ball A 1 ∧ e.2 ∈ ball A 1 := by
  rcases hmeet with h1 | h2
  · refine ⟨subset_ball A 1 h1, mem_filter.mpr ⟨mem_univ _, e.1, h1, ?_⟩⟩
    rw [gridDist_symm, hlen]
  · refine ⟨mem_filter.mpr ⟨mem_univ _, e.2, h2, by omega⟩, subset_ball A 1 h2⟩

/-- A valid matching layer: proper nearest-neighbor gates that are pairwise vertex-disjoint. -/
def ValidLayer {L : ℕ} (layer : List (Site L × Site L × Gate EdgeSpace)) : Prop :=
  (∀ g ∈ layer, g.1 ≠ g.2.1 ∧ gridDist g.1 g.2.1 = 1) ∧
  (∀ g₁ ∈ layer, ∀ g₂ ∈ layer, (g₁.1, g₁.2.1) ≠ (g₂.1, g₂.2.1) →
    g₁.1 ≠ g₂.1 ∧ g₁.1 ≠ g₂.2.1 ∧ g₁.2.1 ≠ g₂.1 ∧ g₁.2.1 ≠ g₂.2.1)

/-- Apply a list of matching layers sequentially. -/
def applyLayers {L : ℕ} (layers : List (List (Site L × Site L × Gate EdgeSpace)))
    (ψ : State (Site L)) : State (Site L) :=
  layers.foldl (fun φ l => applyGateList l φ) ψ

/-- Exact step-by-step backward light-cone filter: starting from `S` at the output,
each backward layer keeps gates touching the current cone `C` and expands `C ↦ ball C 1`. -/
def backwardConeAux {L : ℕ} :
    Finset (Site L) → List (List (Site L × Site L × Gate EdgeSpace)) →
    List (List (Site L × Site L × Gate EdgeSpace))
  | _, [] => []
  | C, l :: rest =>
    (l.filter fun g => decide (g.1 ∈ C ∨ g.2.1 ∈ C)) :: backwardConeAux (ball C 1) rest

def backwardCone {L : ℕ} (S : Finset (Site L))
    (layers : List (List (Site L × Site L × Gate EdgeSpace))) :
    List (List (Site L × Site L × Gate EdgeSpace)) :=
  (backwardConeAux S layers.reverse).reverse

theorem backwardCone_nil {L : ℕ} (S : Finset (Site L)) :
    backwardCone S [] = [] := rfl

theorem backwardCone_append_singleton {L : ℕ} (S : Finset (Site L))
    (prev : List (List (Site L × Site L × Gate EdgeSpace)))
    (l : List (Site L × Site L × Gate EdgeSpace)) :
    backwardCone S (prev ++ [l]) =
      backwardCone (ball S 1) prev ++
      [l.filter fun g => decide (g.1 ∈ S ∨ g.2.1 ∈ S)] := by
  simp [backwardCone, backwardConeAux]

/-- Main causal cancellation theorem: for ANY observable `O` supported on `S`,
deleting all gates outside `backwardCone S layers` preserves `⟨ψ | O | ψ⟩`. -/
theorem innerState_backwardCone_eq {L : ℕ}
    (layers : List (List (Site L × Site L × Gate EdgeSpace)))
    (hval : ∀ l ∈ layers, ValidLayer l) :
    ∀ (S : Finset (Site L)) (O : State (Site L) → State (Site L)),
      SupportedOn S O →
      ∀ (ψ : State (Site L)),
        innerState (applyLayers layers ψ) (O (applyLayers layers ψ)) =
        innerState (applyLayers (backwardCone S layers) ψ)
                   (O (applyLayers (backwardCone S layers) ψ)) := by
  induction layers using List.reverseRecOn with
  | nil =>
    intro S O _ ψ
    rfl
  | append_singleton prev l ih =>
    intro S O hO ψ
    have hl : ValidLayer l := hval l (by simp)
    have hprev : ∀ l' ∈ prev, ValidLayer l' := fun l' hl' => hval l' (by simp [hl'])
    let p : Site L × Site L × Gate EdgeSpace → Bool := fun g => decide (g.1 ∈ S ∨ g.2.1 ∈ S)
    let l_kept := l.filter p
    let l_out := l.filter fun g => !p g
    have hsplit_l : ∀ φ, applyGateList l φ = applyGateList l_out (applyGateList l_kept φ) := by
      intro φ
      apply layer_split_comm l p
      intro g₁ h1 g₂ h2 hp1 hp2
      have hne : (g₁.1, g₁.2.1) ≠ (g₂.1, g₂.2.1) := by
        intro heq
        have h1' : g₁.1 ∈ S ∨ g₁.2.1 ∈ S := of_decide_eq_true hp1
        have h2' : ¬(g₂.1 ∈ S ∨ g₂.2.1 ∈ S) := by simpa [p] using hp2
        have hx : g₁.1 = g₂.1 := (Prod.mk.inj heq).1
        have hy : g₁.2.1 = g₂.2.1 := (Prod.mk.inj heq).2
        exact h2' (by rwa [← hx, ← hy])
      exact hl.2 g₁ h1 g₂ h2 hne
    have hprop_out : ∀ g ∈ l_out, g.1 ≠ g.2.1 := fun g hg => (hl.1 g (List.mem_filter.mp hg).1).1
    have hdisj_out : ∀ g ∈ l_out, g.1 ∉ S ∧ g.2.1 ∉ S := by
      intro g hg
      have hfp := (List.mem_filter.mp hg).2
      have hn : ¬ (g.1 ∈ S ∨ g.2.1 ∈ S) := by simpa [p] using hfp
      tauto
    have hprop_kept : ∀ g ∈ l_kept, g.1 ≠ g.2.1 := fun g hg => (hl.1 g (List.mem_filter.mp hg).1).1
    have hin_kept : ∀ g ∈ l_kept, g.1 ∈ ball S 1 ∧ g.2.1 ∈ ball S 1 := by
      intro g hg
      obtain ⟨hgl, hpg⟩ := List.mem_filter.mp hg
      exact edge_in_ball_one (e := (g.1, g.2.1)) (hl.1 g hgl).2 (of_decide_eq_true hpg)
    -- Step 1: cancel `l_out` on LHS
    have hlhs : applyLayers (prev ++ [l]) ψ = applyGateList l_out (applyGateList l_kept (applyLayers prev ψ)) := by
      simp only [applyLayers, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hsplit_l _
    rw [hlhs, innerState_cancel_outside hO l_out hprop_out hdisj_out]
    -- Step 2: fold `l_kept` into `O'` supported on `ball S 1`
    let O' : State (Site L) → State (Site L) :=
      fun φ => applyGateListInv l_kept (O (applyGateList l_kept φ))
    have hO' : SupportedOn (ball S 1) O' :=
      conjugate_supportedOn (subset_ball S 1) hO l_kept hin_kept
    rw [applyGateList_adjoint l_kept hprop_kept]
    change innerState (applyLayers prev ψ) (O' (applyLayers prev ψ)) = _
    -- Step 3: apply IH to `prev` with `ball S 1` and `O'`
    rw [ih hprev (ball S 1) O' hO' ψ]
    -- Step 4: unwrap `O'` on RHS
    rw [backwardCone_append_singleton]
    simp only [applyLayers, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [applyGateList_adjoint l_kept hprop_kept]

/-- Every gate in `backwardCone (A ∪ B) layers` stays entirely inside `ball A layers.length`
or entirely inside `ball B layers.length`. -/
theorem backwardCone_union_no_cross {L : ℕ}
    (layers : List (List (Site L × Site L × Gate EdgeSpace)))
    (hval : ∀ l ∈ layers, ValidLayer l) :
    ∀ (A B : Finset (Site L)) (l' : List (Site L × Site L × Gate EdgeSpace)),
      l' ∈ backwardCone (A ∪ B) layers →
      ∀ g ∈ l',
        (g.1 ∈ ball A layers.length ∧ g.2.1 ∈ ball A layers.length) ∨
        (g.1 ∈ ball B layers.length ∧ g.2.1 ∈ ball B layers.length) := by
  induction layers using List.reverseRecOn with
  | nil =>
    intro _ _ _ hl'
    simp [backwardCone_nil] at hl'
  | append_singleton prev l ih =>
    intro A B l' hl' g hg
    have hl : ValidLayer l := hval l (by simp)
    have hprev : ∀ l₀ ∈ prev, ValidLayer l₀ := fun l₀ hl₀ => hval l₀ (by simp [hl₀])
    rw [backwardCone_append_singleton, List.mem_append, List.mem_singleton] at hl'
    have hlen : (prev ++ [l]).length = prev.length + 1 := by simp
    rw [hlen]
    rcases hl' with hprev_mem | rfl
    · rw [ball_union] at hprev_mem
      rcases ih hprev (ball A 1) (ball B 1) l' hprev_mem g hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have hsub : ball (ball A 1) prev.length ⊆ ball A (prev.length + 1) := by
          simpa [Nat.add_comm] using ball_ball_subset A 1 prev.length
        exact ⟨hsub h1, hsub h2⟩
      · right
        have hsub : ball (ball B 1) prev.length ⊆ ball B (prev.length + 1) := by
          simpa [Nat.add_comm] using ball_ball_subset B 1 prev.length
        exact ⟨hsub h1, hsub h2⟩
    · obtain ⟨hgl, hdec⟩ := List.mem_filter.mp hg
      have hmeet : g.1 ∈ A ∪ B ∨ g.2.1 ∈ A ∪ B := of_decide_eq_true hdec
      have hstep : (g.1 ∈ A ∨ g.2.1 ∈ A) ∨ (g.1 ∈ B ∨ g.2.1 ∈ B) := by
        simp only [mem_union] at hmeet; tauto
      rcases hstep with hA | hB
      · left
        have hb := edge_in_ball_one (e := (g.1, g.2.1)) (hl.1 g hgl).2 hA
        exact ⟨ball_mono (by omega) hb.1, ball_mono (by omega) hb.2⟩
      · right
        have hb := edge_in_ball_one (e := (g.1, g.2.1)) (hl.1 g hgl).2 hB
        exact ⟨ball_mono (by omega) hb.1, ball_mono (by omega) hb.2⟩

/-- Exact light-cone factorization on ANY depth-`d` layered matching circuit starting in `|0^n⟩`. -/
theorem layered_light_cone_factorization {L : ℕ}
    (layers : List (List (Site L × Site L × Gate EdgeSpace)))
    (hval : ∀ l ∈ layers, ValidLayer l)
    {A B : Finset (Site L)}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2 * layers.length < gridDist a b) :
    walsh (bornProb (applyLayers layers (ketZero (Site L)))) (A ∪ B) =
      walsh (bornProb (applyLayers layers (ketZero (Site L)))) A *
      walsh (bornProb (applyLayers layers (ketZero (Site L)))) B := by
  let ψ := applyLayers layers (ketZero (Site L))
  let cone := backwardCone (A ∪ B) layers
  let ψc := applyLayers cone (ketZero (Site L))
  -- Step 1: reduce all three Walsh expectations to `ψc` via causal cancellation
  have heq_sub : ∀ S : Finset (Site L), S ⊆ A ∪ B →
      walsh (bornProb ψ) S = walsh (bornProb ψc) S := by
    intro S hS
    rw [walsh_bornProb_eq_expectZ, walsh_bornProb_eq_expectZ]
    exact congrArg Complex.re
      (innerState_backwardCone_eq layers hval (A ∪ B) (applyZ S) (applyZ_supportedOn hS) _)
  rw [heq_sub (A ∪ B) Subset.rfl, heq_sub A subset_union_left, heq_sub B subset_union_right]
  -- Step 2: `ψc` is a unit product state across `(ball A layers.length, (ball A layers.length)ᶜ)`
  let CA := ball A layers.length
  let CB := ball B layers.length
  have hdisj_balls : Disjoint CA CB := disjoint_ball_of_sep hsep
  have hprod : IsUnitProduct CA ψc := by
    have hstep : ∀ (ls : List (List (Site L × Site L × Gate EdgeSpace))) (φ : State (Site L)),
        (∀ l ∈ ls, ∀ g ∈ l, g.1 ≠ g.2.1 ∧ ((g.1 ∈ CA ∧ g.2.1 ∈ CA) ∨ (g.1 ∉ CA ∧ g.2.1 ∉ CA))) →
        IsUnitProduct CA φ → IsUnitProduct CA (applyLayers ls φ) := by
      intro ls
      induction ls with
      | nil => intro _ _ hφ; exact hφ
      | cons l ls' ih =>
        intro φ hl hφ
        change IsUnitProduct CA (applyLayers ls' (applyGateList l φ))
        apply ih _ (fun l' hl' => hl l' (List.mem_cons_of_mem l hl'))
        exact applyGateList_preserves_product l
          (fun g hg => (hl l List.mem_cons_self g hg).1)
          (fun g hg => (hl l List.mem_cons_self g hg).2) hφ
    apply hstep cone (ketZero (Site L)) _ (ketZero_isUnitProduct CA)
    intro l' hl' g hg
    have hnc := backwardCone_union_no_cross layers hval A B l' hl' g hg
    -- Also need `g.1 ≠ g.2.1`: follows because `g` came from some valid layer in `layers`
    have hprop_cone : ∀ (C : Finset (Site L))
        (ls : List (List (Site L × Site L × Gate EdgeSpace))),
        (∀ l ∈ ls, ValidLayer l) →
        ∀ l₀ ∈ backwardCone C ls, ∀ g₀ ∈ l₀, g₀.1 ≠ g₀.2.1 := by
      intro C ls
      induction ls using List.reverseRecOn generalizing C with
      | nil => intro _ _ h; simp [backwardCone_nil] at h
      | append_singleton p l ihp =>
        intro hp l₀ hl₀ g₀ hg₀
        rw [backwardCone_append_singleton, List.mem_append, List.mem_singleton] at hl₀
        rcases hl₀ with h1 | rfl
        · exact ihp (ball C 1) (fun x hx => hp x (by simp [hx])) l₀ h1 g₀ hg₀
        · exact ((hp l (by simp)).1 g₀ (List.mem_filter.mp hg₀).1).1
    refine ⟨hprop_cone (A ∪ B) layers hval l' hl' g hg, ?_⟩
    rcases hnc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨Finset.disjoint_right.mp hdisj_balls h1,
                    Finset.disjoint_right.mp hdisj_balls h2⟩
  -- Step 3: apply `product_expectZ_factor`
  exact product_expectZ_factor hprod (subset_ball A layers.length)
    (Disjoint.mono_left (subset_ball B layers.length) hdisj_balls.symm)

/-! ## 4. Connecting `circuitState L d U` to `applyLayers` and Instantiating `LocalMoments` -/

/-- Partition `zipGates (ls.flatMap f) U` into layers matching `ls`. -/
private def splitByLayers {α β : Type} (U : ℕ → β) :
    List (List α) → ℕ → List (List (α × β))
  | [], _ => []
  | l :: ls, off =>
    ((List.finRange l.length).map fun j => (l.get j, U (off + j.1))) ::
      splitByLayers U ls (off + l.length)

private lemma splitByLayers_length {α β : Type} (U : ℕ → β) (ls : List (List α)) (off : ℕ) :
    (splitByLayers U ls off).length = ls.length := by
  induction ls generalizing off with
  | nil => rfl
  | cons l ls ih => simp [splitByLayers, ih]

private lemma splitByLayers_flatten {α β : Type} (U : ℕ → β) (ls : List (List α)) (off : ℕ) :
    (splitByLayers U ls off).flatten =
    (List.finRange ls.flatten.length).map fun k => (ls.flatten.get k, U (off + k.1)) := by
  induction ls generalizing off with
  | nil => rfl
  | cons l ls ih =>
    simp only [splitByLayers, List.flatten_cons, ih]
    -- Show LHS = RHS by `List.ext_getElem`
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_append, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange] at hi1 ⊢
      split_ifs with hlt
      · congr 1
        simp [List.getElem_append_left hlt]
      · have hge : l.length ≤ i := Nat.le_of_not_lt hlt
        congr 1
        · simp [List.getElem_append_right hge]
        · congr 1; simp only [Fin.coe_cast]; omega

/-- Layer-by-layer representation of the concrete depth-`d` four-matching circuit. -/
def circuitLayers (L d : ℕ) (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    List (List (Site L × Site L × Gate EdgeSpace)) :=
  let raw := (List.range d).map fun t => matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩
  let Uext : ℕ → Gate EdgeSpace := fun i =>
    if h : i < (circuitEdges L d).length then U ⟨i, h⟩ else 1
  (splitByLayers Uext raw 0).map fun layer => layer.map fun p => (p.1.1, p.1.2, p.2)

theorem circuitLayers_length (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    (circuitLayers L d U).length = d := by
  unfold circuitLayers
  rw [List.length_map, splitByLayers_length, List.length_map, List.length_range]

theorem circuitLayers_valid (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    ∀ l ∈ circuitLayers L d U, ValidLayer l := by
  intro l hl
  unfold circuitLayers at hl
  simp only [List.mem_map] at hl
  rcases hl with ⟨layer, hlayer, rfl⟩
  -- Every `layer` in `splitByLayers` has its first projections in some `matchingEdges L r`.
  have hmem_src : ∀ {α β : Type} (f : ℕ → β) (ls : List (List α)) (off : ℕ)
      (lay : List (α × β)), lay ∈ splitByLayers f ls off →
      ∃ src ∈ ls, ∀ x ∈ lay, x.1 ∈ src := by
    intro α β f ls
    induction ls with
    | nil => intro _ _ h; simp [splitByLayers] at h
    | cons s ss ih =>
      intro off lay hlay
      simp only [splitByLayers, List.mem_cons] at hlay
      rcases hlay with rfl | hrest
      · refine ⟨s, List.mem_cons_self, ?_⟩
        intro x hx
        simp only [List.mem_map, List.mem_finRange, true_and] at hx
        rcases hx with ⟨j, rfl⟩
        exact List.get_mem s j
      · obtain ⟨src, hsrc, hsub⟩ := ih (off + s.length) lay hrest
        exact ⟨src, List.mem_cons_of_mem s hsrc, hsub⟩
  obtain ⟨src, hsrc, hsub⟩ := hmem_src _ _ 0 layer hlayer
  simp only [List.mem_map, List.mem_range] at hsrc
  rcases hsrc with ⟨t, _, rfl⟩
  constructor
  · intro g hg
    simp only [List.mem_map] at hg
    rcases hg with ⟨p, hp, rfl⟩
    exact matchingEdges_proper (hsub p hp)
  · intro g₁ h1 g₂ h2 hne
    simp only [List.mem_map] at h1 h2
    rcases h1 with ⟨p₁, hp₁, rfl⟩
    rcases h2 with ⟨p₂, hp₂, rfl⟩
    exact matchingEdges_disjoint (hsub p₁ hp₁) (hsub p₂ hp₂) hne

/-- Erasing the layer separators preserves the serial gate order, including multiplicities. -/
theorem circuitLayers_flatten (L d : ℕ) (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    (circuitLayers L d U).flatten = zipGates (circuitEdges L d) U := by
  unfold circuitLayers
  rw [← List.map_flatten, splitByLayers_flatten]
  have hflat : ((List.range d).map fun t =>
      matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).flatten = circuitEdges L d := by
    simp [circuitEdges, List.flatMap_def]
  apply List.ext_getElem
  · simp [zipGates, hflat]
  · intro i hi1 hi2
    have hi : i < (circuitEdges L d).length := by simpa [zipGates] using hi2
    simp only [List.getElem_map, List.getElem_finRange, Nat.zero_add, zipGates,
      List.get_eq_getElem, Fin.coe_cast, dif_pos hi]
    have hget : (((List.range d).map fun t =>
        matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).flatten)[i]'(by simpa [hflat] using hi) =
        (circuitEdges L d)[i]'hi := by
      congr 1
    rw [hget]
    rfl

/-- The layer boundaries only record which gates can run in parallel. -/
theorem applyLayers_flatten {L : ℕ} (ls : List (List (Site L × Site L × Gate EdgeSpace)))
    (ψ : State (Site L)) : applyLayers ls ψ = applyGateList ls.flatten ψ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    change applyLayers ls (applyGateList l ψ) = applyGateList (l ++ ls.flatten) ψ
    rw [ih]
    simp [applyGateList, List.foldl_append]

theorem applyLayers_circuitLayers (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (ψ : State (Site L)) :
    applyLayers (circuitLayers L d U) ψ =
    applyGateList (zipGates (circuitEdges L d) U) ψ := by
  rw [applyLayers_flatten, circuitLayers_flatten]

/-- The wiring of a layer is independent of the gate entries. In particular two
circuits with the same encoded gates agree after encoding the layered lists. -/
theorem circuitLayers_map_congr {L d : ℕ} {B : Type} (f : Gate EdgeSpace → B)
    {U V : Fin (circuitEdges L d).length → Gate EdgeSpace} (h : ∀ k, f (U k) = f (V k)) :
    (circuitLayers L d U).map (List.map fun g => (g.1, g.2.1, f g.2.2)) =
    (circuitLayers L d V).map (List.map fun g => (g.1, g.2.1, f g.2.2)) := by
  let extend (W : Fin (circuitEdges L d).length → Gate EdgeSpace) (k : ℕ) :=
    if hk : k < (circuitEdges L d).length then W ⟨k, hk⟩ else 1
  have he (k : ℕ) : f (extend U k) = f (extend V k) := by
    unfold extend
    split <;> [exact h _; rfl]
  let pack (p : (Site L × Site L) × Gate EdgeSpace) := (p.1.1, p.1.2, f p.2)
  have hs (ls : List (List (Site L × Site L))) (off : ℕ) :
      (splitByLayers (extend U) ls off).map (List.map pack) =
      (splitByLayers (extend V) ls off).map (List.map pack) := by
    induction ls generalizing off with
    | nil => rfl
    | cons l ls ih =>
      simp only [splitByLayers, List.map_cons, ih, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, pack, he]
  unfold circuitLayers
  simp only [List.map_map, Function.comp_def]
  exact hs _ _

/-- **Concrete Light-Cone Factorization Theorem** for the depth-`d` four-matching
2D quantum circuit (`Paper.Seeded.Circuit.circuitBorn`):
if `gridDist a b > 2 * d` for all `a ∈ A, b ∈ B`, then
`walsh (circuitBorn L d U) (A ∪ B) = walsh (circuitBorn L d U) A * walsh (circuitBorn L d U) B`. -/
theorem circuit_light_cone_factorization (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    {A B : Finset (Site L)}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2 * d < gridDist a b) :
    walsh (circuitBorn L d U) (A ∪ B) =
      walsh (circuitBorn L d U) A * walsh (circuitBorn L d U) B := by
  have hstate : circuitState L d U = applyLayers (circuitLayers L d U) (ketZero (Site L)) :=
    (applyLayers_circuitLayers L d U (ketZero (Site L))).symm
  unfold circuitBorn
  rw [hstate]
  exact layered_light_cone_factorization (circuitLayers L d U) (circuitLayers_valid L d U)
    (by rw [circuitLayers_length]; exact hsep)

/-- **Concrete Instantiation of `FinalLayer.LocalMoments`** on the depth-`d` four-matching
2D circuit for any block partition whose non-touching blocks are separated by `> 2 * d`. -/
theorem circuit_localMoments (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (block : Site L → Point)
    (hsep : ∀ x y : Site L, ¬ touch (block x) (block y) → 2 * d < gridDist x y) :
    LocalMoments block (walsh (circuitBorn L d U)) := by
  intro S T hST
  exact circuit_light_cone_factorization L d U fun a ha b hb => hsep a b (hST a ha b hb)

end
end Paper.Seeded.LightCone
