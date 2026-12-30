import Paper.SquareFarExpansion

/-!
# S5 and S6. Cancellation after mixing masks

Take two uniform ideal bits and independent mask rate one half. A retained
first bit is forced to agree with the loss flag of the second bit. Fair
replacement hides the discrepancy exactly. Deterministic zero replacement
does not, and neither does conditioning on the empty mask.
-/

set_option autoImplicit false
namespace Paper.SquareFar.Mixing
open Finset FinalLayer Paper.Sampler Paper.ChannelsConcrete
noncomputable section

abbrev Law := ∀ S : Finset Bool, (↥(univ \ S) → Bool) → ℝ

def Valid (P : Law) : Prop :=
  ∀ S, (∀ z, 0 ≤ P S z) ∧ ∑ z, P S z = 1

def source : Law := fun S => uniform ↥(univ \ S)

def localBit (S : Finset Bool) (i x : Bool) : ℝ :=
  if i then 1/2 else if x = decide (true ∈ S) then 1 else 0

def altered : Law := fun S z => ∏ i : ↥(univ \ S), localBit S i.val (z i)

def mix (q : ℝ) (P : Law) : (Bool → Bool) → ℝ :=
  push (maskWeight (1/2)) (fun S => push (P S) (fillKernel q S))

theorem source_marginal (S : Finset Bool) :
    source S = marginalDist (uniform Bool) (univ \ S) :=
  (marginal_uniform _).symm

theorem valid_source : Valid source := by
  intro S
  exact ⟨fun _ => pow_nonneg (by norm_num) _,uniform_sum _⟩

theorem valid_altered : Valid altered := by
  intro S
  have hb (i : Bool) : ∑ x, localBit S i x = 1 := by
    cases i <;> by_cases h : true ∈ S <;> norm_num [Fintype.sum_bool,localBit,h]
  constructor
  · intro z
    exact prod_nonneg fun i _ => by unfold localBit; split_ifs <;> norm_num
  · unfold altered
    rw [← Fintype.prod_sum (fun i : ↥(univ \ S) => localBit S i.val)]
    simp only [hb,prod_const_one]

theorem masks :
    (univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false,true}} := by decide

theorem bits : (univ : Finset Bool) = {false,true} := by decide

theorem altered_restricted (S : Finset Bool) (x : Bool → Bool) :
    altered S (Paper.Sampler.restrict (univ \ S) x) =
      ∏ i ∈ univ \ S, localBit S i (x i) :=
  prod_coe_sort _ (fun i => localBit S i (x i))

theorem source_restricted (S : Finset Bool) (x : Bool → Bool) :
    source S (Paper.Sampler.restrict (univ \ S) x) = (1/2:ℝ)^(univ \ S).card := by
  simp only [source, uniform, Fintype.card_coe]

theorem sum_masks (f : Finset Bool → ℝ) :
    ∑ S, f S = f ∅ + (f {false} + (f {true} + f {false,true})) := by
  rw [masks, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]

theorem fair_agree : mix (1/2) source = mix (1/2) altered := by
  funext x
  rw [mix, push, mix, push]
  simp only [sum_masks]
  simp only [push_fill_explicit, source_restricted, altered_restricted, maskWeight, bits]
  cases h : x false <;>
    norm_num [localBit, bit, h, show ({false,true} : Finset Bool) \ {false} = {true} by decide,
      show ({false,true} : Finset Bool) \ {true} = {false} by decide]

theorem zero_disagree : mix 1 source (fun _ => false) ≠ mix 1 altered (fun _ => false) := by
  rw [mix, push, mix, push]
  simp only [sum_masks]
  simp only [push_fill_explicit, source_restricted, altered_restricted, maskWeight, bits]
  norm_num [localBit, bit, show ({false,true} : Finset Bool) \ {false} = {true} by decide,
    show ({false,true} : Finset Bool) \ {true} = {false} by decide]

theorem empty_disagree : source ∅ (fun _ => false) ≠ altered ∅ (fun _ => false) := by
  change source ∅ (Paper.Sampler.restrict _ (fun _ => false)) ≠
    altered ∅ (Paper.Sampler.restrict _ (fun _ => false))
  rw [source_restricted, altered_restricted, bits]
  norm_num [localBit]

private theorem tv_pos_at {X : Type} [Fintype X] {p q : X → ℝ} {x : X}
    (h : p x ≠ q x) : 0 < tv p q := by
  apply div_pos _ (by norm_num)
  exact (abs_pos.mpr (sub_ne_zero.mpr h)).trans_le
    (single_le_sum (f := fun y => |p y - q y|) (fun _ _ => abs_nonneg _) (mem_univ x))

theorem cancellation :
    Valid source ∧ Valid altered ∧
    tv (mix (1/2) source) (mix (1/2) altered) = 0 ∧
    0 < tv (mix 1 source) (mix 1 altered) ∧
    0 < tv (source ∅) (altered ∅) ∧
    0 < ∑ S, maskWeight (1/2) S * tv (source S) (altered S) := by
  refine ⟨valid_source,valid_altered,by rw [fair_agree]; simp [tv],
    tv_pos_at zero_disagree,tv_pos_at empty_disagree,?_⟩
  have hn (S : Finset Bool) : 0 ≤ maskWeight (1/2) S * tv (source S) (altered S) := by
    exact mul_nonneg (by unfold maskWeight; norm_num)
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
  have hp : 0 < maskWeight (1/2) (∅ : Finset Bool) := by norm_num [maskWeight]
  exact (mul_pos hp (tv_pos_at empty_disagree)).trans_le
    (single_le_sum (f := fun S => maskWeight (1/2) S * tv (source S) (altered S))
      (fun S _ => hn S) (mem_univ ∅))

end
end Paper.SquareFar.Mixing
