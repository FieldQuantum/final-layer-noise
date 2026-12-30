import Paper.BandParameters
import Paper.GroupOrderGeometry

/-!
# From costs of individual physical sites to the two-dimensional band sum

The two axes are reversed independently. A site is charged once to its own
block. Unused slots in a partial block are filled with zero cost and a
zero-valued leaf, so no regularity of the edge block sizes is required.
-/

set_option autoImplicit false
namespace Paper.GroupAssembly
open Finset Real BandAudit
open FinalLayer hiding side
open Paper.Circuit Paper.GroupOrder Paper.BandClosure
noncomputable section

variable {P : Parameters} {L N D w : ℕ} {γ : ℝ}

/-- The two local obligations are kept together so that padding the block
does not change the random variable used for its cost. -/
def Controlled (P : Parameters) (G : Partition L N D) (w : ℕ) (γ : ℝ) (f t : ℕ) (a : ℝ) : Prop :=
  ∃ x : ℕ → ℝ,
    a ≤ trials (1-(1-γ)^N) (pastCount G w f) x ∧
    ∀ k ≤ pastCount G w f, ∃ j u, j+u = min w (f+t+k) ∧
      LossTree P.B (sites L * exp (-P.lam * w)) P.v P.η P.r j u (x k)

theorem zero_controlled (P : Parameters) (G : Partition L N D) (w : ℕ) (γ : ℝ) (f t : ℕ) :
    Controlled P G w γ f t 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simpa using (trials_geometric (1-(1-γ)^N) 0 0 1
      (pastCount G w f)).symm.le
  · intro k _
    exact ⟨0, _, Nat.zero_add _, LossTree.whole
      (mul_nonneg P.leaf_nn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
        (pow_nonneg P.discount _)))⟩

/-- Reindex a sum by the numbers of complete future rows and columns. -/
theorem reflected_blocks (G : Partition L N D) (a : Site L → ℝ) :
    ∑ i, a i = ∑ f ∈ range N, ∑ t ∈ range N,
      ∑ i ∈ blockSites G (N-(f+1),N-(t+1)), a i := by
  let F := fun j k => ∑ i ∈ blockSites G (j,k), a i
  calc
    _ = ∑ p ∈ grid N, ∑ i ∈ blockSites G p, a i :=
      (sum_fiberwise_of_maps_to (fun i _ => blockOf_in_grid G i) a).symm
    _ = ∑ j ∈ range N, ∑ k ∈ range N, F j k :=
      sum_product _ _ (fun p => ∑ i ∈ blockSites G p, a i)
    _ = ∑ f ∈ range N, ∑ k ∈ range N, F (N-1-f) k :=
      (sum_range_reflect (fun j => ∑ k ∈ range N, F j k) N).symm
    _ = _ := by
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_range_reflect (F (N-1-f)) N]
      refine sum_congr rfl fun t _ => ?_
      rw [show N-1-f = N-(f+1) by omega, show N-1-t = N-(t+1) by omega]

/-- An exact assembly, including the physical number of complete old rows. -/
theorem assemble (G : Partition L N D) (hD : P.D = D) (hbig : 12*D ≤ L)
    (error : ℝ) (row block : Site L → ℝ)
    (hcost : error ≤ (∑ i, row i) + ∑ i, block i)
    (hr : ∀ i, row i ≤ P.A * (sites L * exp (-P.lam * w)))
    (hb : ∀ i, Controlled P G w γ (N - ((blockOf G i).1 + 1))
      (N - ((blockOf G i).2 + 1)) (block i)) :
    Nonempty (Inputs P L w γ error) := by
  obtain ⟨hN,hNL,hwidth,hcover⟩ := grid_shape G hbig w
  let F (f t : ℕ) := blockSites G (N-(f+1),N-(t+1))
  have aux (f t : ℕ) : ∃ g : Fin (P.D^2) → ℝ,
      (f < N → t < N → (∑ i ∈ F f t, block i) = ∑ j, g j) ∧
      ∀ j, Controlled P G w γ f t (g j) := by
    by_cases h : f < N ∧ t < N
    · have hp : (N-(f+1),N-(t+1)) ∈ grid N :=
        grid_mem.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      have hcard : (F f t).card ≤ P.D^2 := by
        rw [hD]
        exact (blockSites_card_bounds G hp).2
      have hc (i) (hi : i ∈ F f t) : Controlled P G w γ f t (block i) := by
        have he : blockOf G i = (N-(f+1),N-(t+1)) := (mem_filter.mp hi).2
        have hm := hb i
        rw [he] at hm
        change Controlled P G w γ (N-(N-(f+1)+1)) (N-(N-(t+1)+1)) (block i) at hm
        rwa [show N-(N-(f+1)+1) = f by omega, show N-(N-(t+1)+1) = t by omega] at hm
      obtain ⟨g,hg,hg'⟩ := BandAssembly.pad (F f t) hcard block (Controlled P G w γ f t)
        (zero_controlled P G _ _ _ _) hc
      exact ⟨g,fun _ _ => hg,hg'⟩
    exact ⟨fun _ => 0,fun hf ht => (h ⟨hf,ht⟩).elim,fun _ => zero_controlled P G _ _ _ _⟩
  choose g hg hc using aux
  unfold Controlled at hc
  choose x hx ht using hc
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Site L) = L^2 by
    simp [Site, sq])).symm
  have he : ∑ i, row (e i) = ∑ i, row i := Equiv.sum_comp e row
  refine ⟨{
    N := N
    b := pastCount G w
    grid := hN
    grid_le := hNL
    width := hD.symm ▸ hwidth
    cover := ?_
    row := fun i => row (e i)
    block := g
    x := x
    decomposition := ?_
    sliding := fun i => hr (e i)
    iid := fun f _ t _ i => hx f t i
    tree := fun f _ t _ i => ht f t i
  }⟩
  · intro f hf
    rw [hD]
    exact hcover f hf
  · rw [he]
    refine hcost.trans_eq (congrArg ((∑ i, row i) + ·) ?_)
    rw [reflected_blocks G]
    exact sum_congr rfl fun f hf => sum_congr rfl fun t ht' =>
      hg f t (mem_range.mp hf) (mem_range.mp ht')

/-- Use the slower of the two discounts. The loss comparison only needs
a uniform rate on block sizes in the finite interval from one to D². -/
theorem parameters {A B lam v : ℝ} (hside : 1 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ P : Parameters, P.D = D ∧ P.A = A ∧ P.B = B ∧ P.lam = lam ∧
      P.v = v ∧ ∀ k : ℕ, 0 < k → k ≤ D^2 → P.η ≤ lossRate k P.r := by
  let ξ := max v (exp (-lam/2))
  have hx : ξ < 1 := max_lt hv' (exp_lt_one_iff.mpr (by linarith))
  have hx0 : 0 < ξ := (exp_pos _).trans_le (le_max_right _ _)
  let r := (1+ξ)/2
  have hr : ξ < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨η,hη,hη',hu⟩ := BlockDeletion.uniform_rate
    (pow_pos (show 0 < D from hside) 2) (hx0.trans hr) hr'
  exact ⟨⟨D,A,B,lam,v,ξ,η,r,hside,hA,hB,hlam,hv,le_max_left _ _,le_max_right _ _,
      hη,hη'.le,hr,hr'⟩,rfl,rfl,rfl,rfl,rfl,hu⟩

end
end Paper.GroupAssembly
