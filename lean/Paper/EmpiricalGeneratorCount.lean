import Paper.EmpiricalGeneratorNormal

/-!
# The 720 unsigned Clifford actions on two qubits

At each stage, factor a stabilizer into a choice of the next image and
the subgroup fixing one more axis. Reversing the four normalization words
gives circuit representatives of all 15 × 8 × 3 × 2 actions. The argument
does not rely on a particular enumeration or on a simulation.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator

open FinalLayer Finset
noncomputable section

abbrev Fixing (S : Finset PairLabel) := {f : Action // ∀ a ∈ S, f.1 a = a}

structure Stage (S : Finset PairLabel) (a : PairLabel) (P : PairLabel → Prop) where
  normalize : PairLabel → List Op
  admissible : ∀ f : Fixing S, P (f.1.1 a)
  previous : ∀ b, P b → ∀ i ∈ S, run (normalize b) i = i
  next : ∀ b, P b → run (normalize b) b = a

namespace Stage
variable {S : Finset PairLabel} {a : PairLabel} {P : PairLabel → Prop}
variable (step : Stage S a P)

def split (f : Fixing S) : {b // P b} × Fixing (insert a S) :=
  (⟨_,step.admissible f⟩,⟨post (step.normalize (f.1.1 a)) f.1, by
    intro i hi
    change run _ (f.1.1 i) = i
    rcases mem_insert.mp hi with rfl | hi
    · exact step.next _ (step.admissible f)
    rw [f.2 i hi]
    exact step.previous _ (step.admissible f) i hi⟩)

def join (x : {b // P b} × Fixing (insert a S)) : Fixing S :=
  ⟨post (step.normalize x.1.1).reverse x.2.1,by
    intro i hi
    change run _ (x.2.1.1 i) = i
    rw [x.2.2 i (mem_insert_of_mem hi)]
    simpa only [step.previous x.1.1 x.1.2 i hi] using run_reverse (step.normalize x.1.1) i⟩

theorem join_at (x : {b // P b} × Fixing (insert a S)) :
    (step.join x).1.1 a = x.1.1 := by
  change run _ (x.2.1.1 a) = _
  rw [x.2.2 a (mem_insert_self _ _)]
  simpa only [step.next _ x.1.2] using run_reverse (step.normalize x.1.1) x.1.1

def equiv : Fixing S ≃ {b // P b} × Fixing (insert a S) where
  toFun := step.split
  invFun := step.join
  left_inv f := Subtype.ext (post_inv (step.normalize (f.1.1 a)) f.1)
  right_inv x := by
    apply Prod.ext (Subtype.ext (step.join_at x))
    apply Subtype.ext
    change post (step.normalize ((step.join x).1.1 a)) (step.join x).1 = _
    rw [step.join_at]
    exact inv_post _ _

include step

theorem card : Nat.card (Fixing S) = Nat.card {b // P b} * Nat.card (Fixing (insert a S)) := by
  rw [Nat.card_congr step.equiv,Nat.card_prod]

theorem generate (h : ∀ g : Fixing (insert a S), ∃ gs, run gs = g.1.1)
    (f : Fixing S) : ∃ gs, run gs = f.1.1 := by
  obtain ⟨gs,hg⟩ := h (step.split f).2
  refine ⟨gs ++ (step.normalize (f.1.1 a)).reverse, ?_⟩
  funext i
  rw [run_append,hg]
  exact run_reverse _ _

end Stage

def stageX₀ : Stage ∅ X₀ (fun b => b ≠ (0,0)) :=
  ⟨normX₀, fun f => first_X f.1, by simp, normX₀_spec⟩

def stageZ₀ : Stage {X₀} Z₀ (fun b => b.1 = 2 ∨ b.1 = 3) :=
  ⟨normZ₀, fun f => first_Z f.1 (f.2 _ (by simp)),
    fun b hb i hi => by rw [mem_singleton.mp hi]; exact (normZ₀_spec b hb).1,
    fun b hb => (normZ₀_spec b hb).2⟩

def stageX₁ : Stage {Z₀,X₀} X₁ (fun b => b.1 = 0 ∧ b.2 ≠ 0) :=
  ⟨normX₁, fun f => last_X f.1 (f.2 _ (by simp)) (f.2 _ (by simp)), by
    intro b hb i hi
    have e := normX₁_spec b hb
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact e.2.1
    · exact e.1,
    fun b hb => (normX₁_spec b hb).2.2⟩

def stageZ₁ : Stage {X₁,Z₀,X₀} Z₁ (fun b => b.1 = 0 ∧ (b.2 = 2 ∨ b.2 = 3)) :=
  ⟨normZ₁, fun f => last_Z f.1 (f.2 _ (by simp)) (f.2 _ (by simp)) (f.2 _ (by simp)), by
    intro b hb i hi
    have e := normZ₁_spec b hb
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact e.2.2.1
    · exact e.2.1
    · exact e.1,
    fun b hb => (normZ₁_spec b hb).2.2.2⟩

def start : Action ≃ Fixing ∅ where
  toFun f := ⟨f,by simp⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem terminal (f : Fixing {Z₁,X₁,Z₀,X₀}) : f.1 = ident :=
  axes_ident _ (f.2 _ (by simp)) (f.2 _ (by simp)) (f.2 _ (by simp)) (f.2 _ (by simp))

def finish : Fixing {Z₁,X₁,Z₀,X₀} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨ident,fun _ _ => rfl⟩
  left_inv f := Subtype.ext (terminal f).symm
  right_inv _ := rfl

theorem action_count : Nat.card Action = 720 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := choices_card
  rw [Nat.card_congr start,stageX₀.card,insert_empty_eq,stageZ₀.card,stageX₁.card,stageZ₁.card,
    Nat.card_congr finish]
  change Nat.card ChoiceX₀ * (Nat.card ChoiceZ₀ * (Nat.card ChoiceX₁ *
    (Nat.card ChoiceZ₁ * Nat.card Unit))) = _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h₁,h₂,h₃,h₄]
  rfl

theorem generated (f : Action) : ∃ gs, run gs = f.1 := by
  apply stageX₀.generate _ (start f)
  apply stageZ₀.generate
  apply stageX₁.generate
  apply stageZ₁.generate
  intro g
  rw [terminal]
  exact ⟨[],rfl⟩

theorem all_cliffords {U : Gate EdgeSpace} (hu : CliffordGate U) :
    ∃ gs, forward (build gs) = forward U := by
  obtain ⟨gs,h⟩ := generated (physical hu)
  rw [run_physical] at h
  exact ⟨gs,h⟩

theorem physical_count :
    Nat.card {f : PairLabel → PairLabel // ∃ U, CliffordGate U ∧ forward U = f} = 720 := by
  have he : (fun f : PairLabel → PairLabel => ∃ U, CliffordGate U ∧ forward U = f) =
      (fun f => ∀ a b, pairPhase (f a) (f b) = pairPhase a b) := by
    funext f
    apply propext
    constructor
    · rintro ⟨U,hU,rfl⟩
      exact (physical hU).2
    intro h
    obtain ⟨gs,hg⟩ := generated ⟨f,h⟩
    exact ⟨build gs,clifford_build gs,(run_physical gs).symm.trans hg⟩
  rw [he]
  exact action_count

end
end Paper.Empirical.Binary.Generator
