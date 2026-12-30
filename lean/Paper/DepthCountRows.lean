import Paper.DepthCountBacktrack
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NormNum

/-!
# The row recurrence at a displacement probe

At normal coordinate s, an east step multiplies the Laurent weight by
a z^(-s) and a west step by b z^s. The two normal steps have the same
multiplier, determined by the parity of the destination row. Along
every immediate reversal the multiplier is a b.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Dir

def mono (a b : ℕ) (w : Path) : ℕ := a ^ index w * b ^ (w.length - index w)

def amp (a b : ℕ) (z : ℚ) (w : Path) : ℚ := (mono a b w : ℚ) * z ^ area w

def atRow (a b : ℕ) (z : ℚ) (s : ℤ) (w : Path) : ℚ :=
  if y w = s then amp a b z w else 0

def R (P : Mode) (a b : ℕ) (z : ℚ) (n : ℕ) (s : ℤ) : ℚ :=
  mass P n (atRow a b z s)

def diag (P : Mode) (a b : ℕ) (z : ℚ) (s : ℤ) : ℚ :=
  if P.tangential s then (a : ℚ)*z^(-s) + (b : ℚ)*z^s else 0

def neighbor (P : Mode) (a b n : ℕ) (s : ℤ) : ℚ :=
  if P.normal n s then (Kernel.vertical a b s : ℚ) else 0

def prev (P : Mode) (a b n : ℕ) (s : ℤ) : ℚ :=
  (Kernel.choices P n s : ℚ) * (a*b : ℚ)

theorem R_zero (P : Mode) (a b : ℕ) (z : ℚ) (s : ℤ) :
    R P a b z 0 s = if s = 0 then 1 else 0 := by
  simp [R,mass_zero,atRow,amp,mono,index,y,area,eq_comm]

theorem R_out (P : Mode) (a b : ℕ) (z : ℚ) {n : ℕ} {s : ℤ} (hs : n < s.natAbs) :
    R P a b z n s = 0 := by
  apply mass_eq_zero
  intro w hw
  unfold atRow
  exact if_neg fun (e : y w = s) => (not_le.mpr hs) (e ▸ row_bound hw)

theorem mono_next (a b : ℕ) (w : Path) (d : Dir) :
    mono a b (d :: w) =
      (match d with
      | east => a
      | west => b
      | north | south => Kernel.vertical a b (y (d :: w))) * mono a b w := by
  have hw := index_le w
  have he : w.length + 1 - index w = w.length - index w + 1 := by omega
  cases d with
  | east => simp only [mono,index,List.length_cons,Nat.add_sub_add_right,pow_succ]; ring
  | west => simp only [mono,index,List.length_cons,he,pow_succ]; ring
  | north =>
    simp only [mono,index,List.length_cons,Kernel.vertical,Kernel.oddRow,y,decide_eq_true_eq]
    rcases show (y w + 1) % 2 = 0 ∨ (y w + 1) % 2 = 1 by omega with h|h <;>
      simp [h,he,pow_succ] <;> ring
  | south =>
    simp only [mono,index,List.length_cons,Kernel.vertical,Kernel.oddRow,y,decide_eq_true_eq]
    rcases show (y w - 1) % 2 = 0 ∨ (y w - 1) % 2 = 1 by omega with h|h <;>
      simp [h,he,pow_succ] <;> ring

theorem amp_east (a b : ℕ) {z : ℚ} (hz : z ≠ 0) (w : Path) :
    amp a b z (east :: w) = ((a : ℚ)*z^(-y w)) * amp a b z w := by
  simp only [amp,mono_next,Nat.cast_mul,area,sub_eq_add_neg,zpow_add₀ hz]
  ring

theorem amp_west (a b : ℕ) {z : ℚ} (hz : z ≠ 0) (w : Path) :
    amp a b z (west :: w) = ((b : ℚ)*z^(y w)) * amp a b z w := by
  simp only [amp,mono_next,Nat.cast_mul,area,zpow_add₀ hz]
  ring

theorem amp_north (a b : ℕ) (z : ℚ) (w : Path) :
    amp a b z (north :: w) = (Kernel.vertical a b (y w + 1) : ℚ) * amp a b z w := by
  simp only [amp,mono_next,Nat.cast_mul,area,y,mul_assoc]

theorem amp_south (a b : ℕ) (z : ℚ) (w : Path) :
    amp a b z (south :: w) = (Kernel.vertical a b (y w - 1) : ℚ) * amp a b z w := by
  simp only [amp,mono_next,Nat.cast_mul,area,y,mul_assoc]

theorem row_back (a b : ℕ) (z : ℚ) (s : ℤ) (d : Dir) (w : Path) :
    atRow a b z s (opp d :: d :: w) = (a*b : ℚ) * atRow a b z s w := by
  have hi : index (opp d :: d :: w) = index w + 1 := by
    cases d <;> simp only [opp,index,y] <;> omega
  have ha : area (opp d :: d :: w) = area w := by
    cases d <;> simp [opp,area,y]
  have hy : y (opp d :: d :: w) = y w := by
    cases d <;> simp [opp,y]
  have hw := index_le w
  have hl : (opp d :: d :: w).length - index (opp d :: d :: w) =
      w.length - index w + 1 := by simp only [List.length_cons,hi]; omega
  unfold atRow amp mono
  rw [hl,hi,hy,ha]
  simp only [pow_succ,Nat.cast_mul]
  split <;> ring

private theorem full_row (P : Mode) (a b : ℕ) {z : ℚ} (hz : z ≠ 0) {n : ℕ} {w : Path}
    (hw : w ∈ paths P n) (s : ℤ) :
    full P w (atRow a b z s) =
    diag P a b z s * atRow a b z s w +
    neighbor P a b (n+1) s * (atRow a b z (s-1) w + atRow a b z (s+1) w) := by
  unfold full
  congr 1
  · by_cases h : y w = s
    · simp only [atRow,diag,y,h,amp_east a b hz,amp_west a b hz,if_true]
      split <;> ring
    · simp [atRow,y,h]
  · simp only [atRow,neighbor,y,amp_north,amp_south]
    have he (hs : y w + 1 = s ∨ y w - 1 = s) :
        (P.rotated || decide (x w % 2 = (P.odd.toNat : ℤ))) = P.normal (n+1) s := by
      unfold Mode.normal
      rw [x_parity hw,show ((↑(n+1) : ℤ) + s) % 2 = (n + y w) % 2 by omega]
    by_cases h₁ : y w + 1 = s
    · rw [he (.inl h₁)]
      simp only [h₁,if_true,if_neg (show y w - 1 ≠ s by omega),
        if_pos (show y w = s-1 by omega),if_neg (show y w ≠ s+1 by omega),add_zero]
      split <;> simp_all only [zero_mul]
    by_cases h₂ : y w - 1 = s
    · rw [he (.inr h₂)]
      simp only [h₂,if_true,if_neg h₁,if_neg (show y w ≠ s-1 by omega),
        if_pos (show y w = s+1 by omega),zero_add]
      split <;> simp_all only [zero_mul]
    simp [h₁,h₂,show y w ≠ s-1 by omega,show y w ≠ s+1 by omega]

theorem unrestricted (P : Mode) (a b : ℕ) {z : ℚ} (hz : z ≠ 0) (n : ℕ) (s : ℤ) :
    mass P n (fun w => full P w (atRow a b z s)) =
    diag P a b z s * R P a b z n s +
    neighbor P a b (n+1) s * (R P a b z n (s-1) + R P a b z n (s+1)) := by
  unfold R
  rw [← mass_mul,← mass_add,← mass_mul,← mass_add]
  exact mass_congr fun _ hw => full_row P a b hz hw s

theorem R_one (P : Mode) (a b : ℕ) {z : ℚ} (hz : z ≠ 0) (s : ℤ) :
    R P a b z 1 s = diag P a b z s * R P a b z 0 s +
      neighbor P a b 1 s * (R P a b z 0 (s-1) + R P a b z 0 (s+1)) := by
  rw [← unrestricted _ _ _ hz 0]
  unfold R
  rw [mass_succ, mass_zero, mass_zero, branch_nil]

theorem R_step (P : Mode) (a b : ℕ) {z : ℚ} (hz : z ≠ 0) (n : ℕ) (s : ℤ) :
    R P a b z (n+2) s + prev P a b (n+2) s * R P a b z n s =
    diag P a b z s * R P a b z (n+1) s +
      neighbor P a b (n+2) s * (R P a b z (n+1) (s-1) + R P a b z (n+1) (s+1)) := by
  rw [← unrestricted _ _ _ hz (n+1), reversal _ _ _ _ (row_back a b z s)]
  unfold R
  rw [← mass_mul]
  congr 1
  apply mass_congr
  intro w _
  by_cases h : y w = s <;> simp [prev,atRow,h,mul_assoc]

end Paper.DepthCount.Walk
