import Paper.EmpiricalGeneratorCount
import Mathlib.Data.Nat.Bitwise

/-!
# Binary matrix keys for two-qubit Clifford gates

The four row masks used by the replay are updated by swaps and XOR.
The base-16 key distinguishes exactly the unsigned actions. Reaching
closure from the identity under the five generators therefore produces
720 distinct keys, independent of traversal order.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator

open FinalLayer
noncomputable section

abbrev Four (α : Type) := α × α × α × α

def transpose (q : Four Quad) : Four Quad :=
  let (a,b,c,d) := q
  ((a.1,b.1,c.1,d.1),
   (a.2.1,b.2.1,c.2.1,d.2.1),
   (a.2.2.1,b.2.2.1,c.2.2.1,d.2.2.1),
   (a.2.2.2,b.2.2.2,c.2.2.2,d.2.2.2))

theorem transpose_inv (q : Four Quad) : transpose (transpose q) = q := rfl

def matrix (f : Action) : Four Quad :=
  transpose (quad (f.1 X₀),quad (f.1 X₁),quad (f.1 Z₀),quad (f.1 Z₁))

private theorem quad_inj : ∀ a b : PairLabel, quad a = quad b → a = b := by
  decide +kernel

private theorem same_axes (f g : Action) (h₀ : f.1 X₀ = g.1 X₀) (h₁ : f.1 X₁ = g.1 X₁)
    (h₂ : f.1 Z₀ = g.1 Z₀) (h₃ : f.1 Z₁ = g.1 Z₁) : f = g := by
  obtain ⟨gs,hgs⟩ := generated g
  have h (a : PairLabel) (ha : f.1 a = g.1 a) : (post gs.reverse f).1 a = a := by
    change run gs.reverse (f.1 a) = a
    rw [ha,← hgs,run_reverse]
  have he := axes_ident (post gs.reverse f) (h _ h₀) (h _ h₂) (h _ h₁) (h _ h₃)
  rw [← inv_post gs f,he]
  exact Subtype.ext hgs

theorem matrix_injective : Function.Injective matrix := by
  intro f g h
  have e := congrArg transpose h
  simp only [matrix,transpose_inv,Prod.mk.injEq] at e
  obtain ⟨h₀,h₁,h₂,h₃⟩ := e
  exact same_axes f g (quad_inj _ _ h₀) (quad_inj _ _ h₁) (quad_inj _ _ h₂) (quad_inj _ _ h₃)

def updateWith {α : Type} (plus : α → α → α) : Op → Four α → Four α
  | .h0, (u,v,r,s) => (r,v,u,s)
  | .h1, (u,v,r,s) => (u,s,r,v)
  | .s0, (u,v,r,s) => (u,v,plus r u,s)
  | .s1, (u,v,r,s) => (u,v,r,plus s v)
  | .cx, (u,v,r,s) => (u,plus v u,plus r s,s)

theorem matrix_step (f : Action) (g : Op) :
    matrix (post [g] f) = updateWith (· + ·) g (matrix f) := by
  have h (a : PairLabel) : quad ((post [g] f).1 a) = update g (quad (f.1 a)) :=
    quad_act g (f.1 a)
  simp only [matrix,h]
  cases g <;> rfl

private def oneBit (a : F) : Bool := decide (a = 1)

def nibble (a : Quad) : ℕ :=
  Nat.bit (oneBit a.1) (Nat.bit (oneBit a.2.1)
    (Nat.bit (oneBit a.2.2.1) (Nat.bit (oneBit a.2.2.2) 0)))

private theorem oneBit_add : ∀ a b : F, oneBit (a+b) = bne (oneBit a) (oneBit b) := by
  decide +kernel

theorem nibble_add (a b : Quad) : nibble (a+b) = nibble a ^^^ nibble b := by
  simp only [nibble,Prod.fst_add,Prod.snd_add,oneBit_add,Nat.xor_bit,Nat.xor_self]

theorem nibble_lt : ∀ a : Quad, nibble a < 16 := by decide +kernel

private theorem nibble_inj : ∀ a b : Quad, nibble a = nibble b → a = b := by
  decide +kernel

def rowWords (f : Action) : Four ℕ :=
  let q := matrix f
  (nibble q.1,nibble q.2.1,nibble q.2.2.1,nibble q.2.2.2)

theorem first_words : rowWords ident = (1,2,4,8) := by decide +kernel

theorem rowWords_step (f : Action) (g : Op) :
    rowWords (post [g] f) = updateWith (· ^^^ ·) g (rowWords f) := by
  simp only [rowWords,matrix_step]
  cases g <;> simp only [updateWith,nibble_add]

def pack (m : Four ℕ) : ℕ := m.1 + 16*m.2.1 + 256*m.2.2.1 + 4096*m.2.2.2

def key (f : Action) : ℕ := pack (rowWords f)

theorem key_lt (f : Action) : key f < 65536 := by
  have h₀ := nibble_lt (matrix f).1
  have h₁ := nibble_lt (matrix f).2.1
  have h₂ := nibble_lt (matrix f).2.2.1
  have h₃ := nibble_lt (matrix f).2.2.2
  simp only [key,pack,rowWords]
  omega

private theorem pack_inj (u v : Four ℕ)
    (h₀ : u.1 < 16) (h₁ : u.2.1 < 16) (h₂ : u.2.2.1 < 16)
    (h₃ : v.1 < 16) (h₄ : v.2.1 < 16) (h₅ : v.2.2.1 < 16)
    (h : pack u = pack v) : u = v := by
  unfold pack at h
  have e₀ : u.1 = v.1 := by omega
  have e₁ : u.2.1 = v.2.1 := by omega
  have e₂ : u.2.2.1 = v.2.2.1 := by omega
  exact Prod.ext e₀ (Prod.ext e₁ (Prod.ext e₂ (by omega)))

theorem key_injective : Function.Injective key := by
  intro f g h
  have e := pack_inj (rowWords f) (rowWords g) (nibble_lt _) (nibble_lt _) (nibble_lt _)
    (nibble_lt _) (nibble_lt _) (nibble_lt _) h
  apply matrix_injective
  simp only [rowWords,Prod.mk.injEq] at e
  exact Prod.ext (nibble_inj _ _ e.1) (Prod.ext (nibble_inj _ _ e.2.1)
    (Prod.ext (nibble_inj _ _ e.2.2.1) (nibble_inj _ _ e.2.2.2)))

/-- Compute the four row masks directly with the unsigned XOR operations. -/
def rowsFor (gs : List Op) : Four ℕ :=
  gs.foldl (fun m g => updateWith (· ^^^ ·) g m) (1,2,4,8)

def code (gs : List Op) : ℕ := pack (rowsFor gs)

theorem rowsFor_eq (gs : List Op) : rowsFor gs = rowWords (post gs ident) := by
  induction gs using List.reverseRecOn with
  | nil => exact first_words.symm
  | append_singleton gs g ih =>
    have e : post (gs ++ [g]) ident = post [g] (post gs ident) :=
      Subtype.ext (funext fun _ => run_append _ _ _)
    rw [e, rowWords_step, ← ih]
    simp only [rowsFor,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem code_eq (gs : List Op) : code gs = key (post gs ident) := by
  rw [code, rowsFor_eq]
  rfl

theorem code_lt (gs : List Op) : code gs < 65536 := by
  rw [code_eq]
  exact key_lt _

theorem code_iff (gs hs : List Op) :
    code gs = code hs ↔ forward (build gs) = forward (build hs) := by
  rw [code_eq, code_eq, key_injective.eq_iff, ← run_physical, ← run_physical]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem code_count : Nat.card (Set.range code) = 720 := by
  have e : Set.range code = Set.range key := by
    ext n
    constructor
    · rintro ⟨gs,rfl⟩
      exact ⟨_,(code_eq gs).symm⟩
    rintro ⟨f,rfl⟩
    obtain ⟨gs,hg⟩ := generated f
    exact ⟨gs,(code_eq gs).trans (congrArg key (Subtype.ext hg))⟩
  rw [e,Nat.card_range_of_injective key_injective,action_count]

theorem code_append {gs hs : List Op} (e : code gs = code hs) (u : List Op) :
    code (gs ++ u) = code (hs ++ u) := by
  rw [code_iff,← run_physical,← run_physical] at e ⊢
  funext a
  rw [run_append,run_append,e]

/-- A table closed under the five generator steps up to key equality
covers every physical Clifford action. -/
theorem closed_table (T : Finset (List Op)) (h0 : [] ∈ T)
    (hstep : ∀ gs ∈ T, ∀ g, ∃ hs ∈ T, code hs = code (gs ++ [g])) :
    ∀ w : List Op, ∃ gs ∈ T, code gs = code w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],h0,rfl⟩
  | append_singleton w g ih =>
    obtain ⟨gs,hg,he⟩ := ih
    obtain ⟨hs,hh,he'⟩ := hstep gs hg g
    exact ⟨hs,hh,he'.trans (code_append he _)⟩

theorem table_size (T : Finset (List Op)) (h0 : [] ∈ T)
    (hstep : ∀ gs ∈ T, ∀ g, ∃ hs ∈ T, code hs = code (gs ++ [g]))
    (hseen : Set.InjOn code T) : T.card = 720 := by
  have e : Set.range code = ↑(T.image code) := by
    ext n
    constructor
    · rintro ⟨w,rfl⟩
      exact Finset.mem_image.mpr (closed_table T h0 hstep w)
    intro h
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp h
    exact ⟨w,he⟩
  have hc := code_count
  rw [e,Nat.card_eq_fintype_card] at hc
  change Fintype.card ↥(T.image code) = 720 at hc
  rwa [Fintype.card_coe,Finset.card_image_of_injOn hseen] at hc

end
end Paper.Empirical.Binary.Generator
