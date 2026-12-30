import Paper.BandGeometry
import Paper.BandConsequences

/-!
# From costs of individual physical sites to the two-dimensional band sum

The two axes are reversed independently. A site is charged once to its own
block. Unused slots in a partial block are filled with zero cost and a
zero-valued leaf, so no regularity of the edge block sizes is required.
-/

set_option autoImplicit false
namespace Paper.BandAssembly
open Finset Real BandAudit
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
noncomputable section

/-- The two local obligations are kept together so that padding the block
does not change the random variable used for its cost. -/
def Controlled (P : Parameters) (L d w : ℕ) (γ : ℝ) (f t : ℕ) (a : ℝ) : Prop :=
  ∃ x : ℕ → ℝ,
    a ≤ trials (1-(1-γ)^N_of_Ld L d) (pastCount L d w f) x ∧
    ∀ k ≤ pastCount L d w f, ∃ j u, j+u = min w (f+t+k) ∧
      LossTree P.B (sites L * exp (-P.lam * w)) P.v P.η P.r j u (x k)

variable {P : Parameters} {L d w : ℕ} {γ : ℝ}

theorem zero_controlled (P : Parameters) (L d w : ℕ) (γ : ℝ) (f t : ℕ) :
    Controlled P L d w γ f t 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simpa using (trials_geometric (1-(1-γ)^N_of_Ld L d) 0 0 1
      (pastCount L d w f)).symm.le
  · intro k _
    exact ⟨0, _, Nat.zero_add _, LossTree.whole
      (mul_nonneg P.leaf_nn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
        (pow_nonneg P.discount _)))⟩

/-- Embed a finite fiber in a common index type. The zero extension
preserves the sum and every pointwise predicate satisfied at zero. -/
theorem pad {X : Type} (s : Finset X) {m : ℕ} (hs : s.card ≤ m)
    (a : X → ℝ) (R : ℝ → Prop) (hz : R 0) (hr : ∀ i ∈ s, R (a i)) :
    ∃ g : Fin m → ℝ, (∑ i ∈ s, a i) = ∑ k, g k ∧ ∀ k, R (g k) := by
  let e : ↥s ↪ Fin m := (Fintype.equivFin ↥s).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hs))
  let b : ↥s → ℝ := fun i => a i
  let g := Function.extend e b (fun _ => 0)
  have h0 (k : Fin m) (hk : k ∉ Set.range e) : g k = 0 :=
    Function.extend_apply' _ _ k hk
  have he (i : ↥s) : g (e i) = a i := e.injective.extend_apply _ _ _
  refine ⟨g, ?_, ?_⟩
  · rw [← sum_coe_sort s]
    exact Fintype.sum_of_injective e e.injective b g h0 (fun i => (he i).symm)
  · intro k
    by_cases h : k ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [he]
      exact hr i i.property
    · rwa [h0 k h]

/-- Reindex a sum by the numbers of complete future rows and columns. -/
theorem reflected_blocks (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (a : Site L → ℝ) :
    let N := N_of_Ld L d
    ∑ i, a i = ∑ f ∈ range N, ∑ t ∈ range N,
      ∑ i ∈ blockSites L d (N-(f+1),N-(t+1)), a i := by
  intro N
  let F := fun j k => ∑ i ∈ blockSites L d (j,k), a i
  calc
    _ = ∑ p ∈ grid N, ∑ i ∈ blockSites L d p, a i :=
      (sum_fiberwise_of_maps_to (fun i _ => blockOf_in_grid hd hN i) a).symm
    _ = ∑ j ∈ range N, ∑ k ∈ range N, F j k :=
      sum_product _ _ (fun p => ∑ i ∈ blockSites L d p, a i)
    _ = ∑ f ∈ range N, ∑ k ∈ range N, F (N-1-f) k :=
      (sum_range_reflect (fun j => ∑ k ∈ range N, F j k) N).symm
    _ = _ := by
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_range_reflect (F (N-1-f)) N]
      refine sum_congr rfl fun t _ => ?_
      rw [show N-1-f = N-(f+1) by omega, show N-1-t = N-(t+1) by omega]

/-- An exact assembly, including the physical number of complete old rows. -/
theorem assemble (hd : 1 ≤ d) (hD : P.D = side d) (hbig : 12*side d ≤ L)
    (error : ℝ) (row block : Site L → ℝ)
    (hcost : error ≤ (∑ i, row i) + ∑ i, block i)
    (hr : ∀ i, row i ≤ P.A * (sites L * exp (-P.lam * w)))
    (hb : ∀ i, Controlled P L d w γ (N_of_Ld L d - ((blockOf L d i).1 + 1))
      (N_of_Ld L d - ((blockOf L d i).2 + 1)) (block i)) :
    Nonempty (Inputs P L w γ error) := by
  obtain ⟨hN,hNL,hwidth,hcover⟩ := grid_shape hd hbig w
  let N := N_of_Ld L d
  let F (f t : ℕ) := blockSites L d (N-(f+1),N-(t+1))
  have aux (f t : ℕ) : ∃ g : Fin (P.D^2) → ℝ,
      (f < N → t < N → (∑ i ∈ F f t, block i) = ∑ j, g j) ∧
      ∀ j, Controlled P L d w γ f t (g j) := by
    by_cases h : f < N ∧ t < N
    · have hp : (N-(f+1),N-(t+1)) ∈ grid N :=
        grid_mem.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      have hcard : (F f t).card ≤ P.D^2 := by
        rw [hD]
        exact (blockSites_card_bounds hd hN hp).2
      have hc (i) (hi : i ∈ F f t) : Controlled P L d w γ f t (block i) := by
        have he : blockOf L d i = (N-(f+1),N-(t+1)) := (mem_filter.mp hi).2
        have hm := hb i
        rw [he] at hm
        change Controlled P L d w γ (N-(N-(f+1)+1)) (N-(N-(t+1)+1)) (block i) at hm
        rwa [show N-(N-(f+1)+1) = f by omega, show N-(N-(t+1)+1) = t by omega] at hm
      obtain ⟨g,hg,hg'⟩ := pad (F f t) hcard block (Controlled P L d w γ f t)
        (zero_controlled _ _ _ _ _ _ _) hc
      exact ⟨g,fun _ _ => hg,hg'⟩
    exact ⟨fun _ => 0,fun hf ht => (h ⟨hf,ht⟩).elim,fun _ => zero_controlled _ _ _ _ _ _ _⟩
  choose g hg hc using aux
  unfold Controlled at hc
  choose x hx ht using hc
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Site L) = L^2 by
    simp [Site, sq])).symm
  have he : ∑ i, row (e i) = ∑ i, row i := Equiv.sum_comp e row
  refine ⟨{
    N := N
    b := pastCount L d w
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
    rw [reflected_blocks hd hN]
    exact sum_congr rfl fun f hf => sum_congr rfl fun t ht' =>
      hg f t (mem_range.mp hf) (mem_range.mp ht')

end
end Paper.BandAssembly
