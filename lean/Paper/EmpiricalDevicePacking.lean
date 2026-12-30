import Paper.EmpiricalDeviceStep
import Mathlib.Algebra.BigOperators.Fin

/-!
# SM S9. Little-endian state-vector coordinates for patch replay

Each choice of exterior bits determines a nonoverlapping pair of
amplitudes for a single wire and a nonoverlapping quartet for a two-wire
gate. The formulas below give the exact integer offsets and complex
updates in this storage order.
-/

set_option autoImplicit false
namespace Paper.Empirical.Device

open Finset FinalLayer Paper.Circuit
noncomputable section

variable {n : ℕ}

def slot : Config (Fin n) ≃ Fin (2^n) := finFunctionFinEquiv

theorem pack (x : Config (Fin n)) :
    (slot x).val = ∑ i, (x i).val * 2^i.val := finFunctionFinEquiv_apply x

theorem bit_pack (x : Fin n → Bool) :
    (slot (configBoolEquiv (Fin n) x)).val =
      ∑ i, if x i then 2^i.val else 0 := by
  rw [pack]
  refine sum_congr rfl fun i _ => ?_
  cases h : x i <;> simp [configBoolEquiv,boolToQubit,h]

theorem bit_offset (x : Config (Fin n)) (i : Fin n) :
    (slot (Function.update x i 1)).val =
      (slot (Function.update x i 0)).val + 2^i.val := by
  rw [pack,pack,← sum_erase_add _ _ (mem_univ i)]
  have outside (b : Qubit) :
      (∑ j ∈ univ.erase i, (Function.update x i b j).val * 2^j.val) =
        ∑ j ∈ univ.erase i, (x j).val * 2^j.val :=
    sum_congr rfl fun _ h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [← sum_erase_add _ (fun j => (Function.update x i 0 j).val * 2^j.val) (mem_univ i),
    outside,outside]
  simp

theorem pair_offsets {e : Fin n × Fin n} (he : e.1 ≠ e.2) (x : Config (Fin n)) :
    let k := (slot (pair e x 0 0)).val
    (slot (pair e x 0 1)).val = k + 2^e.2.val ∧
    (slot (pair e x 1 0)).val = k + 2^e.1.val ∧
    (slot (pair e x 1 1)).val = k + 2^e.2.val + 2^e.1.val := by
  have h : (slot (pair e x 0 1)).val = (slot (pair e x 0 0)).val + 2^e.2.val := by
    unfold pair
    rw [Function.update_comm he.symm,Function.update_comm he.symm,bit_offset]
  exact ⟨h,bit_offset _ e.1, (bit_offset _ e.1).trans (congrArg (· + 2^e.1.val) h)⟩

def singleBlocks (i : Fin n) :
    ({x : Config (Fin n) // x i = 0} × Qubit) ≃ Config (Fin n) where
  toFun p := Function.update p.1.val i p.2
  invFun x := (⟨Function.update x i 0,Function.update_self _ _ _⟩,x i)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [Function.update_idem]
      have h := Function.update_eq_self i p.1.val
      rw [p.1.property] at h
      exact h
    · exact Function.update_self _ _ _
  right_inv x := by simp

def pairBlocks {e : Fin n × Fin n} (he : e.1 ≠ e.2) :
    ({x : Config (Fin n) // x e.1 = 0 ∧ x e.2 = 0} × EdgeSpace) ≃ Config (Fin n) where
  toFun p := pair e p.1.val p.2.1 p.2.2
  invFun x := (⟨pair e x 0 0,pair_first _ _ _ _,pair_second he _ _ _⟩,x e.1,x e.2)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change pair e (pair e p.1.val _ _) 0 0 = p.1.val
      rw [pair_pair]
      have h := pair_self e p.1.val
      rw [p.1.property.1,p.1.property.2] at h
      exact h
    · exact Prod.ext (pair_first _ _ _ _) (pair_second he _ _ _)
  right_inv x := (pair_pair _ _ _ _ _ _).trans (pair_self e x)

def packed (ψ : State (Fin n)) (k : ℕ) : ℂ :=
  if hk : k < 2^n then ψ (slot.symm ⟨k,hk⟩) else 0

theorem packed_slot (ψ : State (Fin n)) (x : Config (Fin n)) :
    packed ψ (slot x).val = ψ x := by
  rw [packed,dif_pos (slot x).isLt]
  exact congrArg ψ (slot.symm_apply_apply x)

theorem packed_probability (ψ : State (Fin n)) (x : Fin n → Bool) :
    let v := packed ψ (slot (configBoolEquiv (Fin n) x)).val
    bornProb ψ x = v.re ^ 2 + v.im ^ 2 := by
  rw [packed_slot,bornProb,Complex.sq_norm,Complex.normSq_apply]
  simp [sq]

theorem index_bound (hn : n ≤ 25) (x : Config (Fin n)) :
    (slot x).val < 2^31 :=
  (slot x).isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem packed_single (i : Fin n) (U : Gate Qubit) (ψ : State (Fin n)) (x : Config (Fin n)) :
    let k := (slot (Function.update x i 0)).val
    let j := k + 2^i.val
    let y := packed (applySingle i U ψ)
    y k = U.val 0 0 * packed ψ k + U.val 0 1 * packed ψ j ∧
    y j = U.val 1 0 * packed ψ k + U.val 1 1 * packed ψ j := by
  dsimp only
  rw [← bit_offset]
  simp only [packed_slot]
  exact single_update i U ψ x

theorem packed_pair {e : Fin n × Fin n} (he : e.1 ≠ e.2) (U : Gate Qubit) (t : ℝ)
    (ψ : State (Fin n)) (x : Config (Fin n)) :
    let k := (slot (pair e x 0 0)).val
    let p := k + 2^e.2.val
    let q := k + 2^e.1.val
    let z := p + 2^e.1.val
    let y := packed (applyGate e (lift U t) ψ)
    y k = packed ψ k ∧
    y p = U.val 0 0 * packed ψ p + U.val 0 1 * packed ψ q ∧
    y q = U.val 1 0 * packed ψ p + U.val 1 1 * packed ψ q ∧
    y z = phase t * packed ψ z := by
  dsimp only
  have h := pair_offsets he x
  rw [← h.2.2,← h.2.1,← h.1]
  simp only [packed_slot]
  exact pair_update he U t ψ x

end
end Paper.Empirical.Device
