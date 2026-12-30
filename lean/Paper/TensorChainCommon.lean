import Paper.TensorChainDyadic
import Paper.TensorCostColumn

/-!
# Fixed-denominator representations of all partial transfer sums

A single denominator 2^(2(r+1)dn) suffices throughout a query with n=L²
sites. Padding a shorter numerator by powers of two is only a proof of
representability. The machine uses the shorter words. The explicit bound
on the coordinates of a padded numerator includes the terminal dot.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Dyadic
open Finset FinalLayer Paper.Circuit Paper.TensorCost
noncomputable section

variable {L d r : ℕ}

def exponent (L d r : ℕ) := 2*(r+1)*(d*(L*L))

def widthBound (L d r : ℕ) := 32*(d+1)*(L+1)^2*(r+1)

def Representable (L d r : ℕ) (x : ℂ) : Prop :=
  ∃ z : GaussianInt, mag z < 2^widthBound L d r ∧
    GaussianInt.toComplex z = x * (2:ℂ)^exponent L d r

theorem width_room (L d r : ℕ) : eventBits L d r + 1 + exponent L d r < widthBound L d r := by
  unfold eventBits bondBits exponent widthBound
  zify
  apply sub_pos.mp
  ring_nf
  positivity

private theorem power_mag (e : ℕ) : mag ((2:GaussianInt)^e) = 2^e := by
  rw [← show ((2:ℕ):GaussianInt) = 2 by norm_num, ← Nat.cast_pow]
  simp only [mag, Zsqrtd.natCast_re, Zsqrtd.natCast_im, Int.natAbs_natCast,
    Int.natAbs_zero, Nat.max_zero]

theorem of_scaled {z : GaussianInt} {x : ℂ} {e : ℕ} (he : e ≤ exponent L d r)
    (hz : mag z ≤ 2^eventBits L d r) (hx : GaussianInt.toComplex z = x * (2:ℂ)^e) :
    Representable L d r x := by
  let k := exponent L d r - e
  have hk : e + k = exponent L d r := Nat.add_sub_of_le he
  refine ⟨z * 2^k, (mag_mul _ _).trans_lt ?_, ?_⟩
  · rw [power_mag]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hz)).trans_lt
    rw [← pow_succ', ← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt
      (Nat.add_le_add_left (show k ≤ exponent L d r from Nat.sub_le _ _) _) (width_room _ _ _))
  · rw [map_mul, map_pow, map_ofNat, hx, mul_assoc, ← pow_add, hk]

theorem of_gates {z : GaussianInt} {x : ℂ} {k : ℕ} (hk : k ≤ d*(L*L))
    (hz : mag z ≤ 2^eventBits L d r)
    (hx : GaussianInt.toComplex z = x * unitScale r ^ k) :
    Representable L d r x := by
  rw [scale_exp] at hx
  exact of_scaled (Nat.mul_le_mul_left _ hk) hz hx

variable (ls : Layers L d) (r : ℕ) (A : Finset (Site L))
  (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool)
  (hm : WordsBounded ls r) (hc : (List.ofFn ls).flatten.length ≤ d*(L*L))

include hc in
theorem used_bound (j : ℕ) (hj : j ≤ L) : used ls j ≤ d*(L*L) :=
  (used_mono ls hj).trans ((used_full ls).le.trans hc)

include hm hc in
theorem vector_denominator (j : ℕ) (hj : j ≤ L) (b : Fin (dim w d i)) :
    Representable L d r (vector ls r A w i x s j b) :=
  of_gates (used_bound ls hc j hj)
    ((selected_transfer ls A w i x s hm hc).vectors j hj b)
    (vector_scale ls r A w i x s j b)

include hm hc in
theorem partial_denominator (j : ℕ) (hj : j < L) (b : Fin (dim w d i))
    (I : Finset (Fin (dim w d i))) :
    Representable L d r
      (∑ a ∈ I, vector ls r A w i x s j a * decoded ls r A w i x s j a b) :=
  of_gates (used_bound ls hc (j+1) hj)
    (((selected_transfer ls A w i x s hm hc).rows j hj b).partials I)
    (partial_scale ls r A w i x s j b I)

include hm hc in
theorem terminal_denominator (I : Finset (Fin (dim w d i))) :
    Representable L d r
      (∑ a ∈ I, vector ls r A w i x s L a * (if a.val = 0 then 1 else 0)) :=
  of_gates (used_bound ls hc L le_rfl)
    ((selected_transfer ls A w i x s hm hc).terminal.partials I)
    (terminal_scale ls r A w i x s I)

include hm hc in
theorem transfer_denominator :
    Representable L d r (transfer (dim w d i) L (decoded ls r A w i x s)).1 :=
  of_gates hc (selected_transfer ls A w i x s hm hc).result (transfer_scale ls r A w i x s)

end
end Paper.TensorChain.Dyadic
