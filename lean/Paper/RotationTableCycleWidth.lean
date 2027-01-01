import Paper.RotationTableCycle
import Paper.EffectTableWidth
import Paper.CycleColumnsBinary

/-!
# Address ranges and word bounds of cyclic preprocessing

In the memory layout the matrix records follow the actual length of the
cyclic edge list. All site data and the temporary arithmetic widths are
independent of the order of the matchings.
-/

set_option autoImplicit false
namespace Paper.CycleEffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.TensorCost
open Paper.EffectPrecision (Code)
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.EffectTable (access access_le cache upper lower rotation cache_spec)

variable {σ : ℕ → Fin 4} {L d b r : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}
  {U : Gates σ L d} {z : Input σ L d}

/-- The site range covers raw effect words, spectra, rotation and
five-label counts. The matrix range covers both input and output records. -/
def slots (σ : ℕ → Fin 4) (L d : ℕ) : ℕ :=
  64*(L*L+1) + 160*(edges σ L d).length + 16*(d+1) + 256

theorem slots_le (σ : ℕ → Fin 4) (L d D : ℕ) : slots σ L d ≤ cells D L d := by
  have h := CyclePrecision.gate_count σ L d
  unfold slots cells
  refine le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 160 h) _) _) _) ?_
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Arbitrary subarrays of the allocated range have valid addresses.
The bound permits fresh temporary addresses at every indexed step. -/
theorem slots_fit (σ : ℕ → Fin 4) (L d r b : ℕ) :
    slots σ L d + 64*(OracleInput.stageBudget L d + access d (L*L)) < 2^digitsIn L d r b := by
  apply lt_of_le_of_lt _ (cells_bits L d 0 r b)
  exact Nat.add_le_add (slots_le σ _ _ _) (Nat.mul_le_mul_left _ (access_le _ _ _))

theorem slot_address {base i j stride n : ℕ} (hi : i < n) (hj : j < stride)
    (hs : base + n*stride ≤ slots σ L d) (r b : ℕ) :
    base + i*stride + j < 2^digitsIn L d r b := by
  have ha := (address_bound hi hj hs).2
  have hw := slots_fit σ L d r b
  omega

/-- Sizes of the stored quantities, before and after assembly.
The precision parameters in these bounds are the ones supplied to
the charged digit algorithms. -/
structure Fits (b r : ℕ) (H : Site L → Code) (z : Input σ L d) : Prop where
  words : ∀ i, (H i).a.natAbs < 2^(b+2) ∧ (H i).b.natAbs < 2^(b+2) ∧
    (H i).x.natAbs < 2^(b+2) ∧ (H i).y.natAbs < 2^(b+2)
  radicand : ∀ i, (EffectMachine.radBits b (H i)).1 < 2^(2*(b+3)+2)
  spectra : LabelCounts.Ready b (upper (cache b r H)) (lower (cache b r H))
  rotations : ∀ i a c,
    let t := rotation (cache b r H) i a c
    max t.1.natAbs t.2.natAbs ≤ 2^(r+10+2)
  input : ∀ k a c, max (z k a c).1.natAbs (z k a c).2.natAbs ≤ 2^(r+10+2)
  counts : ∀ i t, (machine b r H z).1.2 i t ≤ 2^b
  output : TableBounds (machine b r H z).1.1 d r

theorem machine_fits (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hH : ∀ i, (H i).Valid (M i) b) (hz : Answers U (r+10) z) : Fits b r H z := by
  obtain ⟨hu,hl,hr,_⟩ := cache_spec r hH
  obtain ⟨hg,hc⟩ := machine_accurate hσ hL hd hH hz
  refine ⟨fun i => (hH i).width, ?_,?_,?_,fun k => (hz k).size,?_,CycleColumns.table_bounds hg⟩
  · intro i
    obtain ⟨ha,hb,hx,hy⟩ := (hH i).width
    obtain ⟨he,hs,_⟩ := EffectMachine.radBits_spec ha hb hx hy
    exact he.trans_lt hs
  · rw [hu,hl]
    exact LabelCounts.ready_of_spectrum M (fun i => (H i).low_le_high)
      (fun i => (hH i).spectrum.1) (fun i => (hH i).spectrum.2)
  · rw [hr]
    exact fun i => ((H i).rotation_close (r+10)).size
  · intro i t
    exact (single_le_sum (f := (machine b r H z).1.2 i) (fun _ _ => Nat.zero_le _)
      (mem_univ t)).trans_eq (hc i)

end Paper.CycleEffectTable
