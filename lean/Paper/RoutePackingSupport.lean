import Paper.CircuitDisintegration

/-!
# Disjoint Heisenberg operators and the product input in S8

We keep track of commutation with exterior gates and exterior basis
projectors. In particular this tests the complement even if it consists of
just one qubit. Inserting the projector onto the all-zero configuration then
factors the expectation of two disjoint operators.
-/

set_option autoImplicit false

namespace Paper.RoutePacking
open Finset FinalLayer Paper.Circuit Paper.LightCone
open Paper.CircuitDisintegration (projectState applyGateList_projectState_comm applyGateList_smul)
noncomputable section

variable {V : Type} [DecidableEq V] {S T : Finset V} {O P : State V → State V}

abbrev GateList (V : Type) := List (V × V × Gate EdgeSpace)

/-- Operator support recorded by commutation with exterior operations.
The scalar law is needed for the product-state expectation. -/
structure ActsOn (S : Finset V) (O : State V → State V) : Prop where
  gates : SupportedOn S O
  single : ∀ i ∉ S, ∀ U ψ, O (applySingle i U ψ) = applySingle i U (O ψ)
  project : ∀ E, Disjoint S E → ∀ z ψ, O (projectState E z ψ) = projectState E z (O ψ)
  scale : ∀ (c : ℂ) ψ, O (fun x => c * ψ x) = fun x => c * O ψ x

theorem ActsOn.comp (h : ActsOn S O) (k : ActsOn T P) :
    ActsOn (S ∪ T) (O ∘ P) where
  gates e U ψ ha hb := by
    simp only [mem_union,not_or] at ha hb
    simp only [Function.comp_apply,k.gates e U ψ ha.2 hb.2,h.gates e U _ ha.1 hb.1]
  single i hi U ψ := by
    simp only [mem_union,not_or] at hi
    simp only [Function.comp_apply,k.single i hi.2,h.single i hi.1]
  project E he z ψ := by
    obtain ⟨hs,ht⟩ := disjoint_union_left.mp he
    simp only [Function.comp_apply,k.project E ht,h.project E hs]
  scale c ψ := by simp only [Function.comp_apply,k.scale,h.scale]

/-- Heisenberg conjugation by the physical ordered list of gates. -/
def pull (gs : GateList V) (O : State V → State V) (ψ : State V) : State V :=
  applyGateListInv gs (O (applyGateList gs ψ))

theorem pull_cons (gs : GateList V) (O : State V → State V)
    (e : V × V) (U : Gate EdgeSpace) (ψ : State V) :
    pull ((e.1,e.2,U)::gs) O ψ = applyGate e (star U) (pull gs O (applyGate e U ψ)) := by
  simp [pull,applyGateListInv,applyGateList,List.foldl_append]

theorem pull_comp (gs : GateList V) (hp : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (O P : State V → State V) :
    pull gs (O ∘ P) = pull gs O ∘ pull gs P := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : (g.1,g.2.1).1 ≠ (g.1,g.2.1).2 := hp g List.mem_cons_self
    have ht := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    funext ψ
    rw [pull_cons gs _ (g.1,g.2.1),ht,Function.comp_apply,Function.comp_apply,
      pull_cons gs _ (g.1,g.2.1),pull_cons gs _ (g.1,g.2.1),applyGate_mul_star hg]

theorem pull_id (gs : GateList V) (hp : ∀ g ∈ gs, g.1 ≠ g.2.1) :
    pull gs id = id := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    funext ψ
    rw [pull_cons gs _ (g.1,g.2.1),ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))]
    exact applyGate_star_mul (hp g List.mem_cons_self) g.2.2 ψ

theorem ActsOn.pull_inside (h : ActsOn S O) (hs : S ⊆ T)
    (gs : GateList V) (hg : ∀ g ∈ gs, g.1 ∈ T ∧ g.2.1 ∈ T) :
    ActsOn T (pull gs O) := by
  let rev := gs.reverse.map fun g => (g.1,g.2.1,star g.2.2)
  have hr : ∀ g ∈ rev, g.1 ∈ T ∧ g.2.1 ∈ T := by
    intro g hmem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
    exact hg a (List.mem_reverse.mp ha)
  refine ⟨conjugate_supportedOn hs h.gates gs hg,?_,?_,?_⟩
  · intro i hi U ψ
    have free {ls : GateList V} (hl : ∀ g ∈ ls, g.1 ∈ T ∧ g.2.1 ∈ T) :
        ∀ g ∈ ls, i ≠ g.1 ∧ i ≠ g.2.1 :=
      fun g hm => ⟨fun e => hi (e ▸ (hl g hm).1),fun e => hi (e ▸ (hl g hm).2)⟩
    unfold pull applyGateListInv
    rw [← applySingle_applyGateList_comm gs (free hg),h.single i (fun a => hi (hs a)),
      applySingle_applyGateList_comm rev (free hr)]
  · intro E he z ψ
    have free {ls : GateList V} (hl : ∀ g ∈ ls, g.1 ∈ T ∧ g.2.1 ∈ T) :
        ∀ g ∈ ls, g.1 ∉ E ∧ g.2.1 ∉ E :=
      fun g hm => ⟨disjoint_left.mp he (hl g hm).1,disjoint_left.mp he (hl g hm).2⟩
    unfold pull applyGateListInv
    rw [applyGateList_projectState_comm gs (free hg),h.project E (he.mono_left hs),
      applyGateList_projectState_comm rev (free hr)]
  · intro c ψ
    unfold pull applyGateListInv
    rw [applyGateList_smul,h.scale,applyGateList_smul]

/-- A disjoint gate commutes with an entire conjugated observable. -/
theorem pull_comm {e : V × V} (h : SupportedOn S O) (he : e.1 ∉ S ∧ e.2 ∉ S)
    (gs : GateList V) (hg : ∀ g ∈ gs, e.1 ≠ g.1 ∧ e.1 ≠ g.2.1 ∧ e.2 ≠ g.1 ∧ e.2 ≠ g.2.1)
    (U : Gate EdgeSpace) (ψ : State V) :
    pull gs O (applyGate e U ψ) = applyGate e U (pull gs O ψ) := by
  unfold pull applyGateListInv
  rw [applyGateList_comm_gate gs hg,h e U _ he.1 he.2]
  apply applyGateList_comm_gate
  intro g hmem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
  exact hg a (List.mem_reverse.mp ha)

/-- Product of real diagonal one-site operators with the identity elsewhere. -/
def test (A : Finset V) (f : V → Bool → ℝ) (ψ : State V) (x : Config V) : ℂ :=
  (↑(∏ i ∈ A, f i (qubitToBool (x i))) : ℂ) * ψ x

omit [DecidableEq V] in
theorem test_empty (f : V → Bool → ℝ) : test ∅ f = id := by
  funext ψ x
  simp [test]

theorem test_insert {i : V} (hi : i ∉ S) (f : V → Bool → ℝ) :
    test (insert i S) f = test {i} f ∘ test S f := by
  funext ψ x
  simp [test,prod_insert hi,mul_assoc]

theorem test_single (i : V) (f : V → Bool → ℝ) : ActsOn {i} (test {i} f) := by
  constructor
  · intro e U ψ ha hb
    have h₁ : i ≠ e.1 := Ne.symm (by simpa using ha)
    have h₂ : i ≠ e.2 := Ne.symm (by simpa using hb)
    funext x
    simp only [test,prod_singleton,applyGate,Finset.mul_sum,Function.update_of_ne h₁,
      Function.update_of_ne h₂]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro v hv U ψ
    have h₁ : i ≠ v := Ne.symm (by simpa using hv)
    funext x
    simp only [test,prod_singleton,applySingle,Finset.mul_sum,Function.update_of_ne h₁]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro E _ z ψ
    funext x
    unfold test projectState
    split <;> simp
  · intro c ψ
    funext x
    exact mul_left_comm _ _ _

variable [Fintype V]

/-- Use complementary all-zero projectors to isolate the single matrix
entry that contributes in the product input. -/
theorem zero_expectation_mul (h : ActsOn S O) (k : ActsOn T P) (hd : Disjoint S T) :
    innerState (ketZero V) ((O ∘ P) (ketZero V)) =
      innerState (ketZero V) (O (ketZero V)) * innerState (ketZero V) (P (ketZero V)) := by
  let x₀ : Config V := fun _ => 0
  let z : State V := ketZero V
  have inner (ψ : State V) : innerState (ketZero V) ψ = ψ x₀ := by
    simp [innerState,ketZero,x₀]
  let proj := fun (A : Finset V) => projectState A (fun _ => false)
  have preserved (A : Finset V) : proj A z = z := by
    funext x
    by_cases hx : x = x₀
    · subst x
      simp [proj,projectState,x₀,boolToQubit]
    · simp [proj,projectState,z,ketZero,show x ≠ (fun _ => 0) from hx]
  have pair (ψ : State V) : proj T (proj Tᶜ ψ) = fun x => ψ x₀ * z x := by
    funext x
    by_cases hx : x = x₀
    · subst x
      simp [proj,projectState,z,ketZero,x₀,boolToQubit]
    · have he : ¬ ((∀ i : ↥T, x i = 0) ∧ (∀ i : ↥(Tᶜ), x i = 0)) := by
        rintro ⟨ha,hb⟩
        apply hx
        funext i
        exact if hi : i ∈ T then ha ⟨i,hi⟩ else hb ⟨i,mem_compl.mpr hi⟩
      simp only [proj,projectState,boolToQubit,Bool.false_eq_true,↓reduceIte,z,ketZero,
        if_neg (show x ≠ (fun _ => 0) from hx),mul_zero]
      split_ifs <;> tauto
  have hp : proj Tᶜ (P z) = P z := by
    rw [show proj Tᶜ (P z) = P (proj Tᶜ z) from
      (k.project Tᶜ disjoint_compl_right _ _).symm,preserved]
  have ht : proj T (P z) = fun x => P z x₀ * z x :=
    (congrArg (proj T) hp).symm.trans (pair _)
  have hzero (ψ : State V) : proj T ψ x₀ = ψ x₀ := by
    simp [proj,projectState,boolToQubit,x₀]
  rw [inner,inner,inner,Function.comp_apply]
  change O (P z) x₀ = O z x₀ * P z x₀
  rw [← hzero (O (P z)),show proj T (O (P z)) = O (proj T (P z)) from
    (h.project T hd _ _).symm,ht,h.scale,mul_comm]

end
end Paper.RoutePacking
