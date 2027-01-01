import Paper.LabelWordsOracle
import Paper.OracleInputMachine
import Paper.TensorCostBit

/-!
# Charged five-label sampler

The first word at a site selects one of five labels by integer comparison.
The second supplies the retained simulation. Each label is written to an
array once. The resulting array controls both the retained set and the
last overwrite pass, with no further random input.
-/

set_option autoImplicit false

namespace Paper.LabelWords

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.TensorCost
open Paper.ReadoutSeeds (Table Seed Words)
open Paper.FinitePrecision Paper.GatePrecision

variable {L d b r : ℕ}

/-- An extra digit accommodates a cumulative count equal to the word-space size.
The fixed final allowance includes input copies, branches and output bits. -/
def chooseBits (c : Label → ℕ) (u : Fin (2^b)) : Label × ℕ :=
  let t₁ := Bit.add (b+1) (c none) (c (some (true,false)))
  let t₂ := Bit.add (b+1) t₁.1 (c (some (true,true)))
  let t₃ := Bit.add (b+1) t₂.1 (c (some (false,false)))
  let h₀ := Bit.lt (b+1) u.val (c none)
  let h₁ := Bit.lt (b+1) u.val t₁.1
  let h₂ := Bit.lt (b+1) u.val t₂.1
  let h₃ := Bit.lt (b+1) u.val t₃.1
  let l := if h₀.1 then none else
    if h₁.1 then some (true,false) else
    if h₂.1 then some (true,true) else
    if h₃.1 then some (false,false) else some (false,true)
  (l, t₁.2+t₂.2+t₃.2+h₀.2+h₁.2+h₂.2+h₃.2+128*(b+2))

theorem chooseBits_spec (c : Label → ℕ) (htot : ∑ t, c t = 2^b) (u : Fin (2^b)) :
    (chooseBits c u).1 = choose c u.val ∧ (chooseBits c u).2 ≤ 512*(b+2) := by
  simp only [Label, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at htot
  have hp : 2^b < (2:ℕ)^(b+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hu := u.isLt.trans hp
  have h₀ : c none < 2^(b+1) := by omega
  have h₁ : c none + c (some (true,false)) < 2^(b+1) := by omega
  have h₂ : c none + c (some (true,false)) + c (some (true,true)) < 2^(b+1) := by omega
  have h₃ : c none + c (some (true,false)) + c (some (true,true)) +
      c (some (false,false)) < 2^(b+1) := by omega
  obtain ⟨e₁,k₁⟩ := Bit.add_spec h₀ (y:=c (some (true,false))) (by omega)
  obtain ⟨e₂,k₂⟩ := Bit.add_spec h₁ (y:=c (some (true,true))) (by omega)
  obtain ⟨e₃,k₃⟩ := Bit.add_spec h₂ (y:=c (some (false,false))) (by omega)
  obtain ⟨f₀,c₀⟩ := Bit.lt_spec hu h₀
  obtain ⟨f₁,c₁⟩ := Bit.lt_spec hu h₁
  obtain ⟨f₂,c₂⟩ := Bit.lt_spec hu h₂
  obtain ⟨f₃,c₃⟩ := Bit.lt_spec hu h₃
  simp only [chooseBits,e₁,e₂,e₃,f₀,f₁,f₂,f₃,decide_eq_true_eq]
  exact ⟨rfl,by omega⟩

abbrev Labels (L : ℕ) := _root_.Vector (Label × ℕ) (L*L)

def stored (counts : Site L → Label → ℕ) (s : Words L b) : Labels L :=
  _root_.Vector.ofFn fun j =>
    let i := rowMajor L j
    chooseBits (counts i) (s i)

def labelsAt (v : Labels L) (i : Site L) : Label :=
  v[((rowMajor L).symm i).val].1

def charge (v : Labels L) : ℕ :=
  ∑ j : Fin (L*L), v[j.val].2

theorem stored_eq (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (s : Words L b) :
    labelsAt (stored counts s) = decode counts s := by
  funext i
  simp [stored, labelsAt, decode, (chooseBits_spec _ (htot i) (s i)).1]

theorem stored_cost (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (s : Words L b) :
    charge (stored counts s) ≤ L*L*(512*(b+2)) := by
  unfold charge
  refine (sum_le_sum (g:=fun _ => 512*(b+2)) ?_).trans (by simp)
  intro j _
  simpa [stored] using (chooseBits_spec _ (htot (rowMajor L j)) (s (rowMajor L j))).2

def marked (labels : Site L → Label) (T : Finset (Site L)) (z : ↥T → Bool) :
    OracleInput.Record L :=
  _root_.Vector.ofFn fun j => overwrite labels (pad T z) (rowMajor L j)

theorem marked_eq (labels : Site L → Label) (T : Finset (Site L)) (z : ↥T → Bool) :
    OracleInput.lookup (marked labels T z) = overwrite labels (pad T z) := by
  funext i
  simp [OracleInput.lookup, marked]

/-- One fixed-width charge per comparison-free mask or retained word operation.
Label thresholds are charged separately at the bit level. -/
def machine (d r : ℕ) (ls : Table L) (w : ℕ) (counts : Site L → Label → ℕ)
    (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let v := stored counts seed.1
  let labels := labelsAt v
  let T := univ \ commonSet labels
  let z := OracleInput.retain ls T w b (fun i => seed.2 i.val)
  let f := opCost (width L d r b)
  (OracleInput.lookup (marked labels T z.1), z.2*f + (OracleInput.maskCost L*f + charge v))

variable {ls : Table L} {U : Gates L d}

theorem machine_eq (h : OracleInput.Accurate U r ls) (w : ℕ) (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (machine d r ls w counts seed).1 = simulate ls w counts seed := by
  simp only [machine, marked_eq, OracleInput.retain_eq h]
  rw [stored_eq counts htot]
  rfl

theorem machine_law (h : OracleInput.Accurate U r ls) (w : ℕ)
    (counts : Site L → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) :
    empirical (fun seed : Seed L b => (machine d r ls w counts seed).1) =
      law counts (runTable ls w b) := by
  simp only [machine_eq h w counts htot]
  rfl

def overhead (L d r b : ℕ) :=
  OracleInput.maskCost L * opCost (width L d r b) + L*L*(512*(b+2))

def budget (D L d r b : ℕ) := sampleBudget D L d r b + overhead L d r b

theorem machine_cost (h : OracleInput.Accurate U r ls) (w : ℕ) (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (seed : Seed L b) :
    (machine d r ls w counts seed).2 ≤ budget (stripDim L d w) L d r b := by
  exact Nat.add_le_add ((Nat.mul_le_mul_right _ (OracleInput.retain_cost h _ _ _ _)).trans
    (sampleBudget_bound L d w r b)) (Nat.add_le_add_left (stored_cost counts htot seed.1) _)

end Paper.LabelWords
