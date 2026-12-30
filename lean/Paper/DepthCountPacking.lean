import Paper.DepthCountPaths

/-!
# Soundness of the packed signed-area recurrence

A packed row equals an evaluation of the Laurent polynomial at a power
of two, shifted by the area offset. Nonnegative integral output proves
that even a right shift in the update discards no information.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Pack

open Kernel

def B : ℕ := 2 ^ bits
def Z : ℚ := B

theorem B_pos : 0 < B := by unfold B; positivity
theorem Z_pos : 0 < Z := by unfold Z; exact_mod_cast B_pos
theorem Z_ne : Z ≠ 0 := Z_pos.ne'

theorem offset_mono {m n : ℕ} (h : m ≤ n) : offset m ≤ offset n :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

theorem left_eq (x n : ℕ) :
    ((x <<< (bits*n) : ℕ) : ℚ) = (x:ℚ) * Z ^ n := by
  rw [Nat.shiftLeft_eq,pow_mul]
  unfold Z B
  push_cast
  rfl

theorem shift_of_exact (x q : ℕ) (j : ℤ) (he : (x:ℚ) * Z^j = q) :
    shift x j = q := by
  unfold shift
  split
  next hj =>
    have hs : (j.toNat : ℤ) = j := by omega
    apply Nat.cast_injective (R := ℚ)
    rw [left_eq,← zpow_natCast,hs,he]
  next hj =>
    have he' : (x:ℚ) = q * Z^(-j).toNat := by
      rw [← zpow_natCast,show ((-j).toNat : ℤ) = -j by omega,zpow_neg,← he]
      exact (mul_inv_cancel_right₀ (zpow_ne_zero _ Z_ne) _).symm
    have hx : x = q * B^(-j).toNat := by unfold Z at he'; exact_mod_cast he'
    rw [Nat.shiftRight_eq_div_pow,pow_mul,hx]
    exact Nat.mul_div_cancel _ (pow_pos B_pos _)

theorem shift_sub (x v d r : ℕ) (j : ℤ)
    (h : (x:ℚ)*Z^j + v = r + (d:ℚ)) : shift x j + v - d = r := by
  have hz := mul_nonneg (Nat.cast_nonneg (α := ℚ) x) (zpow_nonneg Z_pos.le j)
  have hv : v ≤ r+d := by
    have : (v:ℚ) ≤ r+(d:ℚ) := by linarith only [hz,h]
    exact_mod_cast this
  have he : (x:ℚ)*Z^j = ↑(r+d-v) := by
    rw [Nat.cast_sub hv,Nat.cast_add]
    linarith only [h]
  rw [shift_of_exact _ _ _ he]
  omega

theorem pair_rat (a b x : ℕ) (s : ℤ) :
    (pair a b x s : ℚ) = Z^s.natAbs * ((a:ℚ)*Z^(-s)+(b:ℚ)*Z^s)*x := by
  have h₁ : Z^s.natAbs * Z^(-s) = if 0 ≤ s then 1 else Z^(2*s.natAbs) := by
    rw [← zpow_natCast,← zpow_add₀ Z_ne]
    split
    · rw [show (s.natAbs:ℤ) + -s = 0 by omega,zpow_zero]
    · rw [← zpow_natCast,show (s.natAbs:ℤ) + -s = ↑(2*s.natAbs) by omega]
  have h₂ : Z^s.natAbs * Z^s = if 0 ≤ s then Z^(2*s.natAbs) else 1 := by
    rw [← zpow_natCast,← zpow_add₀ Z_ne]
    split
    · rw [← zpow_natCast,show (s.natAbs:ℤ) + s = ↑(2*s.natAbs) by omega]
    · rw [show (s.natAbs:ℤ) + s = 0 by omega,zpow_zero]
  rw [mul_add, mul_left_comm (Z^s.natAbs) (a:ℚ),mul_left_comm (Z^s.natAbs) (b:ℚ),h₁,h₂]
  unfold pair
  split <;> simp only [Nat.cast_add,left_eq,Nat.cast_mul] <;> ring

def code (a b n : ℕ) (s : ℤ) (w : Path) : ℕ :=
  if y w = s then mono a b w * B^((offset n:ℤ)+area w).toNat else 0

def packed (P : Mode) (a b n : ℕ) (s : ℤ) : ℕ := mass P n (code a b n s)

theorem cast_mass (P : Mode) (n : ℕ) (f : Path → ℕ) :
    ((mass P n f : ℕ) : ℚ) = mass P n (fun w => (f w : ℚ)) := by
  unfold mass
  rw [Nat.cast_list_sum,List.map_map]
  rfl

theorem code_rat {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n)
    (a b : ℕ) (s : ℤ) :
    (code a b n s w : ℚ) = Z^offset n * atRow a b Z s w := by
  unfold code atRow amp
  split
  · have ha := area_offset hw
    rw [Nat.cast_mul,Nat.cast_pow]
    change (mono a b w : ℚ) * Z^((offset n:ℤ)+area w).toNat = _
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega), zpow_add₀ Z_ne,zpow_natCast]
    ring
  · simp

theorem packed_rat (P : Mode) (a b n : ℕ) (s : ℤ) :
    (packed P a b n s : ℚ) = Z^offset n * R P a b Z n s := by
  rw [packed,cast_mass,R,← mass_mul]
  exact mass_congr fun _ hw => code_rat hw a b s

private theorem tang_cast (P : Mode) (a b x d : ℕ) (s : ℤ) :
    (↑(if P.tangential s then pair a b x s else 0) : ℚ) * Z^((d:ℤ)-s.natAbs) =
      Z^d * diag P a b Z s * x := by
  unfold diag
  split
  · rw [pair_rat,zpow_sub₀ Z_ne,zpow_natCast,zpow_natCast]
    have hz := pow_ne_zero s.natAbs Z_ne
    field_simp
    ring
  · simp

private theorem update_rat (P : Mode) (a b m : ℕ) (f g : ℤ → ℕ) (s : ℤ)
    (F G : ℤ → ℚ) (T : ℚ) (r : ℕ)
    (hf : ∀ u, (f u:ℚ) = Z^offset (m-1)*F u)
    (hg : ∀ u, (g u:ℚ) = Z^offset (m-2)*G u)
    (hr : (r:ℚ) = Z^offset m*T)
    (he : T + prev P a b m s * G s =
      diag P a b Z s * F s + neighbor P a b m s * (F (s-1) + F (s+1))) :
    update P a b m f g s = r := by
  let d := offset m - offset (m-1)
  let e := offset m - offset (m-2)
  let v := if P.normal m s then
      (vertical a b s * (f (s-1) + f (s+1))) <<< (bits*d) else 0
  let x := if P.tangential s then pair a b (f s) s else 0
  let j := (d:ℤ)-s.natAbs
  let back := (Kernel.choices P m s * a * b * g s) <<< (bits*e)
  have heq : update P a b m f g s = shift x j + v - back := by
    unfold update x
    dsimp only
    split
    · rfl
    · have h : shift 0 j = 0 := by simp [shift]
      change 0 + v - back = shift 0 j + v - back
      rw [h]
  rw [heq]
  apply shift_sub
  have d₀ : Z^d * Z^offset (m-1) = Z^offset m := by
    rw [← pow_add,Nat.sub_add_cancel (offset_mono (Nat.sub_le m 1))]
  have e₀ : Z^e * Z^offset (m-2) = Z^offset m := by
    rw [← pow_add,Nat.sub_add_cancel (offset_mono (Nat.sub_le m 2))]
  have ht : (x:ℚ)*Z^j = Z^offset m * (diag P a b Z s * F s) := by
    unfold x j
    rw [tang_cast,hf,← d₀]
    ring
  have hv : (v:ℚ) = Z^offset m * (neighbor P a b m s * (F (s-1) + F (s+1))) := by
    unfold v neighbor
    split
    · rw [left_eq,Nat.cast_mul,Nat.cast_add,hf,hf,← d₀]
      ring
    · simp
  have hb : (back:ℚ) = Z^offset m * (prev P a b m s * G s) := by
    unfold back prev
    rw [left_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,hg,← e₀]
    ring
  rw [ht,hv,hb,hr,← mul_add,← mul_add,he]

theorem atIndex_eq (y : ℤ) (f : ℤ → ℕ) : atIndex y f = f y := by
  cases y with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

theorem row_eq (P : Mode) (a b n : ℕ) (s : ℤ) :
    row P a b n s = packed P a b n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero =>
    apply Nat.cast_injective (R := ℚ)
    rw [packed_rat,R_zero,row]
    simp [offset]
  | one =>
    rw [row,atIndex_eq]
    exact update_rat P a b 1 _ _ s (R P a b Z 0) (fun _ => 0) (R P a b Z 1 s) _
      (by intro u; rw [row,R_zero]; simp [offset])
      (by intro; simp) (packed_rat ..)
      (by simpa using R_one P a b Z_ne s)
  | more n ih ih' =>
    rw [row,atIndex_eq]
    split
    next hs =>
      apply Nat.cast_injective (R := ℚ)
      rw [packed_rat,R_out _ _ _ _ hs,mul_zero,Nat.cast_zero]
    next =>
      exact update_rat P a b (n+2) _ _ s (R P a b Z (n+1)) (R P a b Z n)
        (R P a b Z (n+2) s) _
        (by intro u; rw [ih', packed_rat]; rfl)
        (by intro u; rw [ih, packed_rat]; rfl)
        (packed_rat ..) (R_step P a b Z_ne n s)

theorem row_rat (P : Mode) (a b n : ℕ) (s : ℤ) :
    (row P a b n s : ℚ) = Z^offset n * R P a b Z n s := by
  rw [row_eq,packed_rat]

end Paper.DepthCount.Walk.Pack
