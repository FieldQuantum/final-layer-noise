import Paper.ReleaseScale

/-!
# Exact small-system reference sweep

A zero matrix entry contributes zero without evaluating the preceding
amplitude. Materialize each output bit once in row order. These two
identities matter for running the reference on deep permutation circuits.
The reference still enumerates all bit strings, so its size dependence
cannot be used for the polynomial-time statement.
-/
set_option autoImplicit false
namespace Paper.ReleaseSparse
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.IntegerQuery
open Paper.ReadoutSeeds (Seed Table mask context queries)
open Paper.OracleInput (Record lookup write lookup_write)
variable {L b : ℕ}

def step (ψ : IntegerQuery.Vector L) (g : WordGate L) : IntegerQuery.Vector L := fun x =>
  ∑ a : EdgeSpace,
    let c := g.2.2 (x g.1, x g.2.1) a
    if c = (0,0) then (0,0)
    else mul c (ψ (Function.update (Function.update x g.2.1 a.2) g.1 a.1))

theorem step_eq : @step L = @advance L := by
  funext ψ g x
  refine Finset.sum_congr rfl ?_
  intro a _
  dsimp only
  split
  · next h => simp [h, mul]
  · rfl

def weight (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ :=
  let v := gs.foldl step (fun y => if y = (fun _ => 0) then (1,0) else (0,0))
  ∑ y ∈ univ.filter (fun y : Site L → Bool => (∀ j ∈ A, y j = x j) ∧ y i = s),
    square (v (fun j => if y j then 1 else 0))

theorem weight_eq : @weight L = @numerator L := by
  funext gs A i x s
  simp only [weight,step_eq,numerator,IntegerQuery.run]

def choose (factor : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (b : ℕ) (s : Fin (2 ^ b)) : Bool :=
  let gs := ReleaseScale.reduce factor gs
  decide (tickets b (weight gs A i x false) (weight gs A i x true) ≤ s.val)

theorem choose_eq (factor : ℕ) : @choose L factor = @draw L := by
  funext gs A i x b s
  rw [← ReleaseScale.draw_eq factor gs]
  simp only [choose,weight_eq,draw]

def prefixBits (factor : ℕ) (T : Finset (Site L)) (B : Site L → Finset (Site L))
    (E : Site L → List (WordGate L)) (s : ↥T → Fin (2^b)) : ℕ → Record L
  | 0 => _root_.Vector.ofFn (fun _ => false)
  | k+1 =>
    let v := prefixBits factor T B E s k
    if h : k < L*L then
      let i := rowMajor L ⟨k,h⟩
      let z := if hi : i ∈ T then choose factor (E i) (B i) i (lookup v) b (s ⟨i,hi⟩) else false
      write v k z
    else v

theorem prefix_eq (factor : ℕ) (T : Finset (Site L)) (B : Site L → Finset (Site L))
    (E : Site L → List (WordGate L)) (s : ↥T → Fin (2^b)) {k : ℕ} (hk : k ≤ L*L) :
    lookup (prefixBits factor T B E s k) = sweep T B E s k := by
  induction k with
  | zero =>
      funext i
      simp [prefixBits,lookup,sweep]
  | succ k ih =>
      have hl : k < L*L := hk
      funext i
      rw [prefixBits,dif_pos hl,lookup_write,sweep]
      by_cases e : rank i = k
      · have he : rowMajor L ⟨k,hl⟩ = i :=
          ((Equiv.symm_apply_eq (rowMajor L)).mp
            (show (rowMajor L).symm i = ⟨k,hl⟩ from Fin.ext e)).symm
        simp only [e,if_true,he,choose_eq,ih hl.le]
      · simp only [e,if_false,ih hl.le]

def simulate (factor : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) : Site L → Bool :=
  let S := mask g s.1
  let T := univ \ S
  let B := context T w
  let v := prefixBits factor T B (fun i => queries ls (B i) i) (fun j => s.2 j.val) (L*L)
  fun i => if i ∈ S then decide (u ≤ (s.2 i).val) else lookup v i

theorem simulate_eq (factor : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) :
    simulate factor ls w g u s = ReadoutSeeds.simulate ls w g u s := by
  simp only [simulate,prefix_eq _ _ _ _ _ le_rfl,ReadoutSeeds.simulate,
    ReadoutSeeds.execute,ReadoutSeeds.complete]

end Paper.ReleaseSparse
