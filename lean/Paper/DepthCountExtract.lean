import Paper.DepthCountArcs
import Mathlib.Data.Nat.ModEq

/-!
# Extracting the high area coefficients without carries

For any fixed probe, the sum of all coefficients is strictly less than
B²−1, including lengths up to 104. The areas have fixed parity on a
coordinate axis. Dividing by a suitable power of B discards precisely
the low coefficients. Reducing modulo B²−1 sums all the remaining ones.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Pack
open Finset Kernel

theorem no_carry {P : Mode} {m a b : ℕ} {S : Finset Path}
    (hm : m ≤ 104) (ha : a ≤ 13) (hb : b ≤ 13) (hs : S ⊆ (paths P m).toFinset) :
    ∑ w ∈ S, mono a b w < B^2 - 1 := by
  have hsize : S.card ≤ 4*3^m :=
    (Finset.card_le_card hs).trans ((List.toFinset_card_le _).trans (size_le P m))
  have hmono (w : Path) (hw : w ∈ S) : mono a b w ≤ 13^m := by
    have hi := index_le w
    have he := length_path (List.mem_toFinset.mp (hs hw))
    unfold mono
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_left hb _)).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le hi,he]
  calc
    _ ≤ S.card • 13^m := Finset.sum_le_card_nsmul S _ _ hmono
    _ ≤ (4*3^104)*13^104 := by
      rw [Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul (hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)))
        (Nat.pow_le_pow_right (by decide) hm)
    _ < _ := by decide +kernel

private theorem low_part {a b off k : ℕ} {S : Finset Path}
    (hc : ∑ w ∈ S, mono a b w < B^2 - 1)
    (hs : ∀ w ∈ S, ((off:ℤ)+area w).toNat + 2 ≤ k) :
    integral a b off S < B^k := by
  by_cases hk : 2 ≤ k
  · calc
      _ ≤ (∑ w ∈ S, mono a b w) * B^(k-2) := by
        rw [integral,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro w hw
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right B_pos (by have := hs w hw; omega))
      _ < B^2 * B^(k-2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos B_pos _)
      _ = B^k := by rw [← pow_add,Nat.add_sub_of_le hk]
  · have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro w hw
      have := hs w hw
      omega
    rw [he,integral,Finset.sum_empty]
    exact pow_pos B_pos _

private theorem pow_mod {j : ℕ} (hj : j%2 = 0) :
    B^j ≡ 1 [MOD B^2-1] := by
  have h : 1 ≡ B^2 [MOD B^2-1] :=
    (Nat.modEq_iff_dvd' (by decide +kernel : 1 ≤ B^2)).mpr (dvd_refl _)
  rw [show j = 2*(j/2) by omega,pow_mul]
  simpa using Nat.ModEq.pow (j/2) h.symm

private theorem high_part {a b off k : ℕ} {S : Finset Path}
    (hs : ∀ w ∈ S, k ≤ ((off:ℤ)+area w).toNat ∧ (((off:ℤ)+area w).toNat-k)%2 = 0) :
    ∃ q, integral a b off S = B^k*q ∧ q ≡ ∑ w ∈ S, mono a b w [MOD B^2-1] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [integral], by rw [Finset.sum_empty]⟩
  | @insert w S hw ih =>
    obtain ⟨q,hq,hr⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    obtain ⟨hu,hv⟩ := hs w (mem_insert_self _ _)
    refine ⟨mono a b w * B^(((off:ℤ)+area w).toNat-k) + q, ?_, ?_⟩
    · unfold integral at hq ⊢
      rw [sum_insert hw,hq,mul_add,mul_left_comm (B^k),← pow_add,Nat.add_sub_of_le hu]
    · rw [sum_insert hw]
      exact (show mono a b w * B^(((off:ℤ)+area w).toNat-k) ≡ mono a b w [MOD B^2-1] by
        simpa using (pow_mod hv).mul_left (mono a b w)).add hr

theorem extract_eq {a b off c m p : ℕ} {S : Finset Path}
    (hc : ∑ w ∈ S, mono a b w < B^2 - 1)
    (ha : ∀ w ∈ S, (area w).natAbs ≤ off)
    (hp : ∀ w ∈ S, area w % 2 = p) :
    extract (integral a b off S) off c m p =
      ∑ w ∈ S, if (cut c m:ℤ) < area w then mono a b w else 0 := by
  let L := S.filter fun w => ¬(cut c m:ℤ) < area w
  let H := S.filter fun w => (cut c m:ℤ) < area w
  let k := off + first c m p
  have hl : ∑ w ∈ L, mono a b w < B^2 - 1 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt hc
  have hh : ∑ w ∈ H, mono a b w < B^2 - 1 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt hc
  have hlo : integral a b off L < B^k := by
    apply low_part hl
    intro w hw
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hw
    have := ha w h₁
    have := hp w h₁
    unfold k first
    omega
  have hup : ∀ w ∈ H, k ≤ ((off:ℤ)+area w).toNat ∧
      (((off:ℤ)+area w).toNat-k)%2 = 0 := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hw
    have := hp w h₁
    unfold k first
    omega
  obtain ⟨q,hq,hr⟩ := high_part (a := a) (b := b) hup
  have he : integral a b off H + integral a b off L = integral a b off S :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [extract,← he,hq,Nat.shiftRight_eq_div_pow,pow_mul,← Finset.sum_filter,
    Nat.shiftLeft_eq,one_mul,mul_comm 2 bits,pow_mul,show (2:ℕ)^bits = B from rfl]
  change ((B^k*q + integral a b off L) / B^k) % (B^2-1) = ∑ w ∈ H, mono a b w
  rw [Nat.mul_add_div (pow_pos B_pos k),Nat.div_eq_of_lt hlo,add_zero]
  exact (show q % (B^2-1) = (∑ w ∈ H, mono a b w) % (B^2-1) from hr).trans
    (Nat.mod_eq_of_lt hh)

theorem horizontal_parity {m : ℕ} {w : Path} (hw : w ∈ axis horizontal m) :
    area w % 2 = 0 := by
  obtain ⟨hw,hy⟩ := mem_filter.mp hw
  simpa [horizontal,hy] using area_parity (List.mem_toFinset.mp hw)

theorem arc_parity {P : Mode} {m : ℕ} {w : Path} (hw : w ∈ normalSet P m) :
    area w % 2 = ↑(if P.rotated && P.odd then m%2 else 0) := by
  obtain ⟨hw,hy⟩ := mem_filter.mp (mem_filter.mp hw).1
  have hp := area_parity (List.mem_toFinset.mp hw)
  have hx := x_parity (List.mem_toFinset.mp hw)
  cases h : P.rotated <;> cases h' : P.odd <;> simp [h,h',hy] at hp hx ⊢ <;> omega

def candidates (c n : ℕ) :=
  (axis horizontal (2*n)).filter fun w => (cut c (2*n):ℤ) < area w

theorem loopAt_eq {a b : ℕ} (ha : 0 < a) (ha' : a ≤ 13) (hb : b ≤ 13)
    (n c : ℕ) (hn : n ≤ 52) :
    loopAt a b n c = ∑ w ∈ candidates c n, mono a b w := by
  have hu : axis horizontal (2*n) ⊆ (paths horizontal (2*n)).toFinset :=
    Finset.filter_subset _ _
  have hs (w : Path) (hw : w ∈ axis horizontal (2*n)) : (area w).natAbs ≤ 2*offset n :=
    half_offset (List.mem_toFinset.mp (hu hw)) (mem_filter.mp hw).2
  rw [loopAt,loop_integral _ _ _ ha, candidates,Finset.sum_filter]
  exact extract_eq (no_carry (by omega : 2*n ≤ 104) ha' hb hu) hs
    (fun _ hw => horizontal_parity hw)

theorem arcAt_eq (P : Mode) (m c : ℕ) (hm : 0 < m) (hu : m ≤ 56) :
    arcAt P m c = arcCount P c m := by
  have hs : normalSet P m ⊆ (paths P m).toFinset :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have he : arcSet P c m = (normalSet P m).filter fun w => (cut c m:ℤ) < area w := by
    ext w
    simp [normalSet,axis,and_assoc]
  rw [arcAt,arc_integral _ _ hm,
    extract_eq (no_carry (by omega : m ≤ 104) (by decide : 1 ≤ 13)
      (by decide : 1 ≤ 13) hs) (fun _ hw => axis_bound (mem_filter.mp hw).1)
      (fun _ hw => arc_parity hw),
    ← Finset.sum_filter,arcCount,he]
  simp [mono]

theorem maxArc_eq (m c : ℕ) (hm : 0 < m) (hu : m ≤ 56) :
    maxArc m c = maxArcCount c m := by
  simp only [maxArc,maxArcCount,arcAt_eq _ _ _ hm hu]

end Paper.DepthCount.Walk.Pack
