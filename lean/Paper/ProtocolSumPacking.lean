import Paper.ProtocolSumCollapse
import Paper.EmpiricalDevicePacking
import Mathlib.Data.List.FinRange

/-!
# SM S9. Packed array addresses during masked XEB evaluation

The remaining bits are stored in the original order. Eliminating from
the most significant end leaves all smaller bit positions unchanged.
The two input addresses and one output address in each iteration are
obtained by inserting and removing precisely the selected bit.
-/

set_option autoImplicit false
namespace Paper.Empirical.ProtocolSum

open Finset Paper.Sampler Paper.Circuit
noncomputable section

variable {X : Type}

def address : List X → (X → Bool) → ℕ
  | [], _ => 0
  | i :: l, x => (if x i then 1 else 0) + 2 * address l x

theorem address_lt (l : List X) (x : X → Bool) : address l x < 2^l.length := by
  induction l with
  | nil => simp [address]
  | cons i l ih =>
    rw [address,List.length_cons,pow_succ]
    split <;> omega

private theorem address_map {Y : Type} (l : List X) (f : X → Y) (x : Y → Bool) :
    address (l.map f) x = address l (x ∘ f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [address,ih]

private theorem address_sum {n : ℕ} (x : Fin n → Bool) :
    address (List.finRange n) x = ∑ i, if x i then 2^i.val else 0 := by
  induction n with
  | zero => simp [address]
  | succ n ih =>
    rw [List.finRange_succ_eq_map,address,address_map,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_sum,Fin.val_succ,pow_succ,Function.comp_apply]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp [mul_comm]

theorem address_slot {n : ℕ} (x : Fin n → Bool) :
    address (List.finRange n) x = (Device.slot (configBoolEquiv (Fin n) x)).val :=
  (address_sum x).trans (Device.bit_pack x).symm

theorem address_append (lo hi : List X) (x : X → Bool) :
    address (lo ++ hi) x = address lo x + 2^lo.length * address hi x := by
  induction lo with
  | nil => simp [address]
  | cons i lo ih =>
    rw [List.cons_append,address,address,ih,List.length_cons,pow_succ]
    ring

/-- In first, middle, last order the middle string selects a block,
the last string selects a stride, and the first string selects a column. -/
theorem address_groups (a b c : List X) (x : X → Bool) :
    address ((a ++ b) ++ c) x =
      2^a.length * address b x + 2^(a.length+b.length) * address c x + address a x := by
  rw [address_append,address_append,List.length_append]
  omega

/-- The destination index encodes the high and low digits without
the removed bit. Recover both input addresses by quotient and remainder. -/
def merge (step : ℕ) (k : Bool → ℝ) (v : ℕ → ℝ) (d : ℕ) :=
  let j := step * (d / step) * 2 + d % step
  k false * v j + k true * v (j + step)

theorem merge_index {step low : ℕ} (hl : low < step) (high : ℕ)
    (k : Bool → ℝ) (v : ℕ → ℝ) :
    let base := step * high * 2
    merge step k v (base / 2 + low) =
      k false * v (base + low) + k true * v (base + low + step) := by
  have hs : 0 < step := Nat.zero_lt_of_lt hl
  dsimp only
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.add_comm (step * high) low]
  simp only [merge,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

/-- Both reads are inside this block. In ascending traversal the write
is at or below the lower read, so no later input is overwritten. -/
theorem merge_bounds {step low high count : ℕ} (hl : low < step) (hh : high < count) :
    let base := step * high * 2
    let d := base / 2 + low
    let j := base + low
    d < step * count ∧ d ≤ j ∧ j + step < step * (high+1) * 2 ∧
      j + step < step * count * 2 := by
  have h := Nat.mul_le_mul_left step (Nat.succ_le_of_lt hh)
  rw [Nat.mul_succ] at h
  dsimp only
  rw [Nat.mul_succ step high]
  omega

variable [DecidableEq X]

private theorem address_update {i : X} {l : List X} (hi : i ∉ l) (x : X → Bool)
    (b : Bool) : address l (Function.update x i b) = address l x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    obtain ⟨hne,hn⟩ := hi
    rw [address,address,Function.update_of_ne (Ne.symm hne),ih hn]

theorem merge_address {i : X} {lo hi : List X} (hl : i ∉ lo) (hh : i ∉ hi)
    (k : Bool → ℝ) (v : ℕ → ℝ) (x : X → Bool) :
    merge (2^lo.length) k v (address (lo ++ hi) x) =
      k false * v (address (lo ++ i :: hi) (Function.update x i false)) +
      k true * v (address (lo ++ i :: hi) (Function.update x i true)) := by
  have h := merge_index (address_lt lo x) (address hi x) k v
  dsimp only at h
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.add_comm _ (address lo x)] at h
  rw [address_append,h,address_append,address_append]
  simp only [address_update hl,address,address_update hh,Function.update_self,
    Bool.false_eq_true,ite_false,ite_true]
  congr 3 <;> ring

/-- Scan from high bits to low bits, compressing just the deleted
coordinates. The argument d counts the untouched low bits. -/
def scan (S : Finset X) (k : X → Bool → ℝ) (v : ℕ → ℝ) : ℕ → List X → ℕ → ℝ
  | _, [] => v
  | d, i :: l =>
    let after := scan S k v (d+1) l
    if i ∈ S then merge (2^d) (k i) after else after

theorem scan_spec (S : Finset X) (k : X → Bool → ℝ) (v : ℕ → ℝ)
    (P : (X → Bool) → ℝ) (l lo : List X) (hn : (lo ++ l).Nodup)
    (hv : ∀ x, v (address (lo ++ l) x) = P x) (x : X → Bool) :
    scan S k v lo.length l (address (lo ++ l.filter (· ∉ S)) x) =
      sweep k P (l.filter (· ∈ S)) x := by
  induction l generalizing lo x with
  | nil => exact hv x
  | cons i l ih =>
    have h := ih (lo ++ [i]) (by simpa using hn) (by simpa using hv)
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at h
    by_cases hi : i ∈ S
    · have hl : i ∉ lo := fun hm => (List.nodup_append.mp hn).2.2 hm (by simp)
      have hh : i ∉ l.filter (· ∉ S) := by simp [hi]
      simp only [scan,hi,ite_true,List.filter_cons,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false,decide_true,sweep]
      rw [merge_address hl hh,h,h]
    · simpa [scan,hi] using h x

variable [Fintype X]

theorem scan_reduced (S : Finset X) (k : X → Bool → ℝ) (v : ℕ → ℝ)
    (P : (X → Bool) → ℝ) (l : List X) (hn : l.Nodup) (hc : S ⊆ l.toFinset)
    (hv : ∀ x, v (address l x) = P x) (z : ↥(univ \ S) → Bool) :
    scan S k v 0 l (address (l.filter (· ∉ S)) (pad (univ \ S) z)) =
      reduced k P S z := by
  have h : (l.filter (· ∈ S)).toFinset = S := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hi => List.mem_toFinset.mp (hc hi)
  exact (scan_spec S k v P l [] hn hv _).trans (reduced_order k P S (hn.filter _) h z)

end
end Paper.Empirical.ProtocolSum
