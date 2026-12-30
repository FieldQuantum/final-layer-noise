import Paper.ArxivLocalInterfaceWitness
import Paper.ReviewS8squareCyclicPayoff

/-!
# SM S3, charges counted on each successful history (lines 998–1010, 1471)

The two bounds use the same modulo-three witness boxes and the same
physical history. The first counts up to eight charges per gate. The
second counts up to four by tracking the changed site. Incomplete
periods contribute a nonnegative number of extra changes.
-/

set_option autoImplicit false
namespace Paper.ArxivLocalInterface
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.LocalGeometry
open Paper.CoarseGrid Paper.SwapScheduleConcrete Paper.FixedInterfaces
open Paper.ReviewSlide Paper.ReviewS8squareCyclic
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

/-- The trace starts at the boundary of the remaining n reverse layers.
At this time any one has an allowed ancestor within distance d-n. -/
theorem history_updates (B : Box L d K) (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {n : ℕ} (hn : n ≤ d) {S : ℕ → Labels}
    (ht : Trace (reverseSlice σ B.sites B.wall d 0 n) S)
    (h₀ : S 0 ⊆ B.points)
    (hstart : ∀ y ∈ S 0, ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d-n)
    (hend : B.reaches (S (reverseSlice σ B.sites B.wall d 0 n).length)) :
    let m := changes (reverseSlice σ B.sites B.wall d 0 n) S
    n/4 * B.k ≤ (18*8)*m ∧ n/4 * B.k ≤ (18*4)*m := by
  dsimp only
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hshort : n < 4
    · simp only [show n/4 = 0 by omega, zero_mul, Nat.zero_le, and_self]
    have hbad := slice_disagreements B h hn hend h₀ ht.speed hstart
    let es := reverseSlice σ B.sites B.wall d (n-4) 4
    let fs := reverseSlice σ B.sites B.wall d 0 (n-4)
    have heq : reverseSlice σ B.sites B.wall d 0 n = es ++ fs := by
      have he := reverseSlice_add σ B.sites B.wall d 0 (n-4) 4
      rwa [show n-4+4=n by omega, Nat.zero_add] at he
    rw [heq] at ht hend ⊢
    rw [List.length_append] at hend
    have hsweep := B.core_sweep hσ h ht.left
    have hstep : B.k ≤ (18*8)*changes es S ∧ B.k ≤ (18*4)*changes es S :=
      ⟨hbad.trans ((Nat.mul_le_mul_left 18 (charge hsweep)).trans_eq (mul_assoc _ _ _).symm),
        hbad.trans ((Nat.mul_le_mul_left 18 (four_charges hsweep ht.left.copies)).trans_eq
          (mul_assoc _ _ _).symm)⟩
    let T (j : ℕ) := S (es.length+j)
    have hnext (y : Point) (hy : y ∈ T 0) :
        ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d-(n-4) := by
      obtain ⟨x, hx, hxy⟩ := ht.left.speed y hy
      obtain ⟨a, ha, hax⟩ := hstart x hx
      exact ⟨a, ha, (ptDist_triangle a x y).trans (by omega)⟩
    have hsub : T 0 ⊆ B.points := ht.left.slice_subset h₀
    have htail := ih (n-4) (by omega) (by omega) ht.right hsub hnext hend
    rw [changes_append, show n/4 = (n-4)/4+1 by omega, add_mul, one_mul]
    simp only [mul_add, add_comm ((n-4)/4 * B.k)]
    exact ⟨Nat.add_le_add hstep.1 htail.1, Nat.add_le_add hstep.2 htail.2⟩

/-- A complete coin path has t₀ = ⌊d/2⌋ layers below the cut. Neither
choice of charging rule needs to divide by a possibly zero branch mass. -/
theorem successful_path (B : Box L d K) (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {H : Labels} (hh : H ⊆ B.allowed.image siteToPoint)
    {a b : GroupBranch} (ha : a ∈ Coins.paths [] (B.scheduledHigh σ) H)
    (hb : b ∈ Coins.paths [] (B.scheduledLow σ) a.cur)
    (hend : B.reaches b.cur) :
    let m := Coins.changes (B.scheduledLow σ) b
    (d/2/4)*B.k ≤ 144*m ∧ (d/2/4)*B.k ≤ 72*m := by
  obtain ⟨ht, h₀, ht'⟩ := coin_trace ha
  obtain ⟨hu, hu₀, hu'⟩ := coin_trace hb
  have hsub : a.state 0 ⊆ B.points := h₀.symm ▸ hh.trans (image_subset_image (B.allowed_sub h))
  have hmid : b.state 0 ⊆ B.points := by
    rw [hu₀, ← ht']
    exact Trace.slice_subset (a := d/2) (n := d-d/2) ht hsub
  have hstart (y : Point) (hy : y ∈ b.state 0) :
      ∃ x ∈ B.allowed.image siteToPoint, ptDist x y ≤ d-d/2 := by
    rw [hu₀, ← ht'] at hy
    obtain ⟨x, hx, hxy⟩ := Trace.speed (a := d/2) (n := d-d/2) ht y hy
    exact ⟨x, hh (h₀ ▸ hx), hxy⟩
  exact history_updates B hσ h (n := d/2) (by omega) hu hmid hstart (hu'.symm ▸ hend)

/-- With d ≥ 16, the original and improved update counts give coefficients
1/(16⋅18⋅8) and 1/(16⋅18⋅4) respectively. -/
theorem path_cost (B : Box L d K) (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {H : Labels} (hh : H ⊆ B.allowed.image siteToPoint)
    {a b : GroupBranch} (ha : a ∈ Coins.paths [] (B.scheduledHigh σ) H)
    (hb : b ∈ Coins.paths [] (B.scheduledLow σ) a.cur)
    {c : ℝ} (hc : c = 1/2304 ∨ c = 1/1152) :
    (4/5:ℝ)^Coins.changes (B.scheduledLow σ) b * (if B.reaches b.cur then 1 else 0) ≤
      (4/5:ℝ)^(c*d*B.k) := by
  by_cases hend : B.reaches b.cur
  case neg =>
    rw [if_neg hend, mul_zero]
    positivity
  rw [if_pos hend, mul_one, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  let m := Coins.changes (B.scheduledLow σ) b
  have hd := h.hd
  have hs := Nat.mul_le_mul_right B.k (show d ≤ 16 * (d/2/4) by omega)
  rw [mul_assoc] at hs
  obtain ⟨ho, hi⟩ := successful_path B hσ h hh ha hb hend
  rcases hc with rfl | rfl
  · have hn : d*B.k ≤ 2304*m := hs.trans (Nat.mul_le_mul_left 16 ho |>.trans_eq
      (mul_assoc _ _ _).symm)
    have hr : (d:ℝ)*B.k ≤ 2304*(m:ℝ) := by exact_mod_cast hn
    linarith only [hr]
  · have hn : d*B.k ≤ 1152*m := hs.trans (Nat.mul_le_mul_left 16 hi |>.trans_eq
      (mul_assoc _ _ _).symm)
    have hr : (d:ℝ)*B.k ≤ 1152*(m:ℝ) := by exact_mod_cast hn
    linarith only [hr]

/-- SM 949–953 and 1003–1012. Average the path estimate under the coin
law, keeping multiplicities. A zero-weight midpoint contributes zero. -/
theorem constrained_mass (B : Box L d K) (hσ : DepthGeometry.Cyclic σ)
    (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint)
    {c : ℝ} (hc : c = 1/2304 ∨ c = 1/1152) :
    B.scheduledRestricted σ U ≤ B.scheduledMidpoint σ U * (4/5:ℝ)^(c*d*B.k) := by
  rw [B.scheduledRestricted_exact, Box.scheduledMidpoint, sum_mul]
  refine sum_le_sum fun H hH => ?_
  change B.scheduledMiddle σ U H * _ ≤ B.scheduledMiddle σ U H * _
  have hn : 0 ≤ B.scheduledMiddle σ U H :=
    flowList_nonneg _ (fun _ _ => seedPts_nonneg _ _ _) _ hH
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  obtain ⟨A, hA, a, ha, hcur⟩ := B.middle_source σ
    (hu.trans (image_subset_image (B.allowed_sub h))) (mem_powerset.mp hH) hp
  subst H
  apply mul_le_mul_of_nonneg_left _ hp.le
  have he := List.sum_map_mul_right (Coins.paths [] (B.scheduledLow σ) a.cur)
    (·.w) ((4/5:ℝ)^(c*d*B.k))
  rw [Coins.normalized, one_mul] at he
  refine le_trans (List.sum_le_sum ?_) he.le
  intro b hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (path_cost B hσ h (hA.trans hu) ha hb hc)
    (by rw [Coins.probability hb]; positivity)

end
end Paper.ArxivLocalInterface
