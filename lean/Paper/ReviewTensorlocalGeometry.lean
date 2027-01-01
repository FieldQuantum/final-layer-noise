import Paper.ReviewTensorlocalReserve

/-!
# Methods, scale and geometric factors

Explicit ceiling and grid inequalities, the parenthesis in the finite
reserve sum, and the convergent series of reflected corner positions.
-/
set_option autoImplicit false
namespace Paper.Methods

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.SlidingCost Paper.Sampler
open Paper.WholeCost
noncomputable section

variable {L d w : ℕ}

/-- Agreement with the real fourth root including exact fourth powers. -/
theorem cells_ceil (d : ℕ) : K_of_d d = ⌈(d : ℝ) ^ ((1:ℝ) / 4)⌉₊ := by
  let x := (d : ℝ) ^ ((1:ℝ) / 4)
  have hx : 0 ≤ x := by unfold x; positivity
  have hpow : x^4 = d := by
    unfold x
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) d) (by decide : (4:ℕ) ≠ 0))
  apply Nat.le_antisymm
  · apply K_of_d_le_of_le_pow
    have h := pow_le_pow_left₀ hx (Nat.le_ceil x) 4
    rw [hpow] at h
    exact_mod_cast h
  · apply Nat.ceil_le.mpr
    change x ≤ (K_of_d d : ℝ)
    by_contra! h
    have hv := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide : (4:ℕ) ≠ 0)
    rw [hpow] at hv
    have hv' : (K_of_d d)^4 < d := by exact_mod_cast hv
    exact not_lt_of_ge (K_of_d_pow_ge d) hv'

theorem grid_scale (hd : 1 ≤ d) (hbig : 12 * side d ≤ L) :
    let D := (side d : ℝ)
    let N := (N_of_Ld L d : ℝ)
    (L:ℝ) / D ≤ N ∧ N ≤ L ∧
      ∀ j < N_of_Ld L d, rowStart L d (j+1) - rowStart L d j ≤ side d := by
  intro D N
  have hN := grid_nonempty hd hbig
  have hle := rowStart_le hd hN (N_of_Ld L d)
  rw [rowStart_end hd hN] at hle
  have hD : 0 < D := by unfold D; exact_mod_cast side_pos hd
  refine ⟨(div_le_iff₀ hD).mpr ?_, ?_, ?_⟩
  · rw [mul_comm]
    unfold D N
    exact_mod_cast hle
  · unfold N
    exact_mod_cast (show N_of_Ld L d ≤ L from Nat.div_le_self _ _)
  · intro j _
    have h := rowStart_gap hd hN (Nat.le_succ j)
    rw [show j.succ - j = 1 by omega, Nat.mul_one] at h
    change rowStart L d (j+1) ≤ rowStart L d j + side d at h
    omega

theorem finite_reveal_cost (hd : 1 ≤ d) (hp : UnreadPair d) (hN : 1 ≤ N_of_Ld L d)
    (T C : Finset (Site L)) (i : Site L) (P Q : Labels)
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (blockWindow T d w i ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (blockWindow T d w i ∪ C)) Q Prod.snd) :
    meanResidual L d (blockWindow T d w i) C i ≤ distanceSum d i C +
      16 * exp 1 * discount^(P.card + Q.card) *
        (sites L * discount^(outsideRows L d w (blockOf L d i).1).card +
          (side d : ℝ)^2 * ∑ q ∈ range (pastRows L d w (blockOf L d i).1).card,
            discount^q) := by
  obtain ⟨xs,hxs,he,hc⟩ := finite_reserve_sum hd hN T C i P Q hC hP hQ
  have hB : Disjoint (blockWindow T d w i) xs.toFinset := by
    rw [he]
    exact (blockWindow_disjoint_old hd hN T w i).mono_right hC
  have hi : i ∉ xs.toFinset := by
    rw [he]
    exact fun hi => not_mem_oldRegion hd hN w i (hC hi)
  have horder := (any_order d i hxs hB).trans
    (unread_order hp hN (not_mem_blockWindow hd hN T w i) hxs hB hi)
  rw [he] at horder
  refine horder.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hc)
    (by positivity)).trans_eq ?_)
  unfold distanceSum
  ring

theorem finite_parenthesis {k : ℕ} (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) :
    sites L * discount^(outsideRows L d w k).card +
        (side d : ℝ)^2 * (∑ q ∈ range (pastRows L d w k).card, discount^q) ≤
      (12*(side d:ℝ))^2 + (side d : ℝ)^2 / (1-discount) := by
  refine add_le_add (reserve_tail hd hk hw hbig) ?_
  exact (mul_le_mul_of_nonneg_left (BandAudit.finite_geom discount_pos.le
    discount_lt_one _) (sq_nonneg (side d:ℝ))).trans_eq (by ring)

theorem corner_series (D τ : ℝ) (hτ : 0 < τ) :
    D^2 * (∑' f : ℕ, ∑' t : ℕ, exp (-τ*((f : ℝ)+t)/2)) =
      D^2 / (1 - exp (-τ/2))^2 := by
  let x := exp (-τ/2)
  have hx : 0 ≤ x := (exp_pos _).le
  have hx1 : x < 1 := exp_lt_one_iff.mpr (by linarith)
  have h (f t : ℕ) : exp (-τ*((f : ℝ)+t)/2) = x^f * x^t := by
    unfold x
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  simp_rw [h,tsum_mul_left,tsum_geometric_of_lt_one hx hx1,tsum_mul_right,
    tsum_geometric_of_lt_one hx hx1]
  unfold x
  rw [div_eq_mul_inv (D^2), ← inv_pow, sq ((1 - exp (-τ / 2))⁻¹)]

end
end Paper.Methods
