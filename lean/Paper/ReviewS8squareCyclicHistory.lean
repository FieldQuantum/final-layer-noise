import Paper.ReviewS8squareCyclicCore

/-!
# A lower bound for every constrained physical history
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {L d K : ℕ} (B : Box L d K)


open ReviewS8squareCyclic

variable {σ : ℕ → Fin 4}

/-- Count actual unequal gates on each successful history, including boundary gates
that change only one site of the core. Discarding an incomplete final period
can only decrease this count. -/
theorem history_changes (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {n : ℕ} (hn : n ≤ d) {S : ℕ → Labels}
    (hb : Trace (reverseSlice σ B.sites B.wall d 0 n) S)
    (h₀ : S 0 ⊆ B.points)
    (hstart : ∀ y ∈ S 0, ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d-n)
    (hend : B.reaches (S (reverseSlice σ B.sites B.wall d 0 n).length)) :
    n/4 * B.k ≤ 32 * changes (reverseSlice σ B.sites B.wall d 0 n) S := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hshort : n < 4
    · rw [show n / 4 = 0 by omega,zero_mul]
      exact Nat.zero_le _
    have hbad := B.disagreements h hn hend h₀ hb.speed hstart
    let es := reverseSlice σ B.sites B.wall d (n-4) 4
    let fs := reverseSlice σ B.sites B.wall d 0 (n-4)
    have heq : reverseSlice σ B.sites B.wall d 0 n = es ++ fs := by
      have he := reverseSlice_add σ B.sites B.wall d 0 (n-4) 4
      rwa [show n-4+4=n by omega,Nat.zero_add] at he
    rw [heq] at hb hend ⊢
    rw [List.length_append] at hend
    have hm := four_charges (B.core_sweep hσ h hb.left) hb.left.copies
    have hunit : B.k ≤ 32 * changes es S := by
      unfold changes es
      omega
    let T (j : ℕ) := S (es.length+j)
    have ht : ∀ y ∈ T 0, ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d-(n-4) := by
      intro y hy
      obtain ⟨x,hx,hxy⟩ := hb.left.speed y hy
      obtain ⟨a,ha,hax⟩ := hstart x hx
      exact ⟨a,ha,(ptDist_triangle a x y).trans (by omega)⟩
    have ht₀ : T 0 ⊆ B.points := hb.left.slice_subset h₀
    have hh : (n-4)/4 * B.k ≤ 32 * changes fs T :=
      ih (n-4) (by omega) (by omega) hb.right ht₀ ht hend
    rw [changes_append,show n/4 = (n-4)/4+1 by omega,add_mul,one_mul]
    change _ ≤ 32 * (changes es S + changes fs T)
    omega

/-- The two coin records on either side of the midpoint specify a full physical
history. Every successful record obeys the same update lower bound. -/
theorem coin_changes (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {H : Labels} (hh : H ⊆ B.allowed.image siteToPoint)
    {a b : GroupBranch} (ha : a ∈ Coins.paths [] (B.scheduledHigh σ) H)
    (hb : b ∈ Coins.paths [] (B.scheduledLow σ) a.cur)
    (hend : B.reaches b.cur) :
    d/8 * B.k ≤ 32 * Coins.changes (B.scheduledLow σ) b := by
  obtain ⟨ht,h₀,ht'⟩ := coin_trace ha
  obtain ⟨hu,hu₀,hu'⟩ := coin_trace hb
  have hsub : a.state 0 ⊆ B.points := by
    rw [h₀]
    exact hh.trans (image_subset_image (B.allowed_sub h))
  have hmid : b.state 0 ⊆ B.points := by
    rw [hu₀,←ht']
    exact Trace.slice_subset (a := d/2) (n := d-d/2) ht hsub
  have hstart : ∀ y ∈ b.state 0, ∃ x ∈ B.allowed.image siteToPoint, ptDist x y ≤ d-d/2 := by
    rw [hu₀,←ht']
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Trace.speed (a := d/2) (n := d-d/2) ht y hy
    exact ⟨x,hh (h₀ ▸ hx),hxy⟩
  rw [show d/8 = d/2/4 by omega]
  exact B.history_changes hσ h (n := d/2) (by omega) hu hmid hstart (hu'.symm ▸ hend)


end
end Paper.ReviewSlide.Box
