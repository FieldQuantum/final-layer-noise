import Paper.ReleaseRowsLaw

/-!
# The ordered selection on a physical window

The selected tuple is a restriction of the independent draws indexed by
the complete old blocks. Its length and indices depend on the loss flags.
No assumption is made on the locations of the other losses in the mask.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows
open Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.BandFlags
open Paper.SingleSiteConcrete (patternWeight chosenBlocks chosenBlocks_distinct_rows succRows)
noncomputable section

variable {L N D w : ℕ} {G : Partition L N D} {i : Site L} {γ : ℝ}
  {B : Finset (Site L)}

abbrev Pattern (G : Partition L N D) (w : ℕ) (i : Site L) :=
  Fin (count G w i) × Fin N → Bool

/-- The blocks of the first min(w,H) successes, in sweep order. -/
abbrev selectedBlocks (G : Partition L N D) (w : ℕ) (i : Site L) (pat : Pattern G w i) :=
  fun j => blocks G w i (chosenBlocks w pat j)

/-- Restriction of the full draw to just the selected coordinates. -/
def tuple (J : Picks G w i) (pat : Pattern G w i) :
    BlockIteration.Picks (selectedBlocks G w i pat) := fun j => J (chosenBlocks w pat j)

/-- The actual physical positions are in strictly increasing rows,
including with nonuniform row heights and arbitrary choices of sites. -/
theorem physical_order (J : Picks G w i) (pat : Pattern G w i) :
    StrictMono (fun j => (rep J (chosenBlocks w pat j)).1.val) := by
  let a := chosenBlocks w pat
  have he (j) : (blockOf G (rep J (a j))).1 = (a j).1.val :=
    congrArg Prod.fst (mem_filter.mp (J (a j)).property).2
  intro u v huv
  have hj : (a u).1 < (a v).1 := ((succRows pat).orderEmbOfFin rfl).strictMono
    (show Fin.castLE (min_le_left _ _) u < Fin.castLE (min_le_left _ _) v from huv)
  have hu := (site_row_interval G (rep J (a u))).2
  have hv := (site_row_interval G (rep J (a v))).1
  rw [he] at hu hv
  exact hu.trans_le ((rowStart_mono (show (a u).1.val+1 ≤ (a v).1.val from hj)).trans hv)

/-- Pointwise facts used before averaging. Every witness is an actual
old loss, and all preceding representatives in that same row survived. -/
theorem selection (J : Picks G w i) (S : Finset (Site L)) :
    let pat := flags (rep J) S
    BlockIteration.selected (tuple J pat) ⊆ S ∩ oldOf w i ∧
      ∀ j, let q := chosenBlocks w pat j
           rep J q ∈ S ∧ ∀ c < q.2, rep J (q.1,c) ∉ S := by
  intro pat
  refine ⟨?_,RouteReveal.first_lost w (rep J) S⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact mem_inter.mpr ⟨(RouteReveal.first_lost w (rep J) S j).1,
    blocks_old G w i _ (tuple J pat j).property⟩

/-- Full conditional law of the ordered tuple at the observed window.
Arbitrary tests may depend on the entire flag pattern. The uniform
average at the right runs over the actual selected block sizes. -/
theorem selected_law (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1))
    (f : ∀ pat, BlockIteration.Picks (selectedBlocks G w i pat) → ℝ) :
    conditional G γ w i B (fun J S =>
      let pat := flags (rep J) S
      f pat (tuple J pat)) =
      ∑ pat, patternWeight γ pat *
        ((∑ u, f pat u) / Fintype.card (BlockIteration.Picks (selectedBlocks G w i pat))) := by
  rw [conditional_flags G hB hm (fun J pat => f pat (tuple J pat)),sum_comm,sum_div]
  refine sum_congr rfl fun pat _ => ?_
  rw [← mul_sum,mul_div_assoc]
  have hinj : Function.Injective (chosenBlocks w pat) := by
    intro j k he
    by_contra hne
    exact chosenBlocks_distinct_rows w pat hne (congrArg Prod.fst he)
  exact congrArg (patternWeight γ pat * ·) (MaskAverage.restrict_uniform
    (fun p => ↥(blocks G w i p)) (fun p => (blocks_nonempty G w i p).to_subtype)
    (chosenBlocks w pat) hinj (f pat))

/-- Conditional comparison only needs a bound on compatible masks. -/
theorem conditional_mono (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hm : 0 < joint γ w i B (fun _ => 1))
    {f g : Picks G w i → Finset (Site L) → ℝ}
    (h : ∀ J S, i ∉ S → retainedWindow (univ \ S) w i = B → f J S ≤ g J S) :
    conditional G γ w i B f ≤ conditional G γ w i B g := by
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun J _ => ?_) (Nat.cast_nonneg _)) hm.le
  unfold joint
  refine sum_le_sum fun S _ => ?_
  split
  · rename_i ho
    exact mul_le_mul_of_nonneg_left (h J S ho.1 ho.2)
      (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))
  · exact le_rfl

theorem ignore_picks (G : Partition L N D) (γ : ℝ) (w : ℕ) (i : Site L)
    (B : Finset (Site L)) (f : Finset (Site L) → ℝ) :
    conditional G γ w i B (fun _ S => f S) =
      joint γ w i B f / joint γ w i B (fun _ => 1) := by
  have hn : (Fintype.card (Picks G w i) : ℝ) ≠ 0 := by
    haveI := picks_nonempty G w i
    exact_mod_cast Fintype.card_ne_zero
  rw [conditional,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hn]

end
end Paper.ReleaseRows
