import Paper.ReviewBandchainSigns
import Paper.ReviewBandchainDeterminant

/-!
# Component exchange for a fixed physical circuit and record (SM S3)

The support index is the subtype of the measured sites M. The record z
lives only on F, so there are no unused random bits in the determinant.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CycleCircuit.Reveal Paper.CycleCircuit.WalshCost
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]
  {F M : Finset V} {i j : ↥M}

/-- With the two endpoints set, the marginal record is exactly the
four-entry table used for the conditional covariance. -/
theorem entry_joint (p : (V → Bool) → ℝ)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool) (a b : Bool) :
    Sampler.marginalDist p M (setBits (Sampler.restrict M (Sampler.pad F z)) i j a b) =
      record p F i.val j.val z a b := by
  unfold Sampler.marginalDist Sampler.marginalOn record joint
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  rw [mem_filter,mem_filter,Sampler.agreeOn_pad_iff Subset.rfl]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_,?_,?_⟩,?_⟩
  · intro v hv
    have hvm : v ∈ M := hM.symm ▸ mem_insert_of_mem (mem_insert_of_mem hv)
    let w : ↥M := ⟨v,hvm⟩
    have hwi : w ≠ i := fun he => hi ((congrArg Subtype.val he : v = i.val) ▸ hv)
    have hwj : w ≠ j := fun he => hj ((congrArg Subtype.val he : v = j.val) ▸ hv)
    simpa only [setBits,Function.update_of_ne hwj,Function.update_of_ne hwi,
      Sampler.restrict] using h w
  · simpa only [setBits,Function.update_of_ne hij,Function.update_self] using h i
  · simpa only [setBits,Function.update_self] using h j
  · rintro ⟨ha,hb,hc⟩ w
    by_cases hwj : w = j
    · subst w
      simpa only [setBits,Function.update_self] using hc
    by_cases hwi : w = i
    · subst w
      simpa only [setBits,Function.update_of_ne hij,Function.update_self] using hb
    have hw : w.val ∈ insert i.val (insert j.val F) := (congrArg (w.val ∈ ·) hM).mp w.property
    rw [mem_insert,mem_insert] at hw
    have hf : w.val ∈ F := (hw.resolve_left (fun e => hwi (Subtype.ext e))).resolve_left
      (fun e => hwj (Subtype.ext e))
    simpa only [setBits,Function.update_of_ne hwj,Function.update_of_ne hwi,
      Sampler.restrict] using ha _ hf

theorem scaled_joint (p : (V → Bool) → ℝ)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool) :
    (fun a b => (2:ℝ)^(Fintype.card ↥M) * Sampler.marginalDist p M
        (setBits (Sampler.restrict M (Sampler.pad F z)) i j a b)) =
      scaled p F i.val j.val z := by
  have hni : i.val ∉ insert j.val F :=
    fun h => (mem_insert.mp h).elim (fun e => hij (Subtype.ext e)) hi
  have hc : Fintype.card ↥M = F.card + 2 := by
    rw [Fintype.card_coe,hM,card_insert_of_not_mem hni,card_insert_of_not_mem hj]
  funext a b
  rw [entry_joint p hM hij hi hj,hc]
  rfl

/-- The fixed-circuit identity with a union-dependent multiplier and a
genuine exterior record. No gate or measurement average occurs here. -/
theorem exchange_record (p : (V → Bool) → ℝ)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool)
    {block : ↥M → Point} (g : Finset ↥M → ℝ)
    (hloc : LocalMoments block (walsh (Sampler.marginalDist p M)))
    (hg : ∀ A, block i ∈ A.image block → block j ∈ A.image block →
      linked touch (A.image block) (block i) (block j) → g A = 1) :
    D (WalshCost.exterior (walsh (Sampler.marginalDist p M))
        (Sampler.restrict M (Sampler.pad F z)) i j) i j (unionWeight g) =
      determinant (scaled p F i.val j.val z) := by
  have he : LocalMoments block (WalshCost.exterior (walsh (Sampler.marginalDist p M))
        (Sampler.restrict M (Sampler.pad F z)) i j) :=
    signed_local hloc (reset (Sampler.restrict M (Sampler.pad F z)) i j)
  rw [WalshCost.exchange _ i j g he hg,
    unweighted _ _ hij,scaled_joint p hM hij hi hj]

end
end Paper.ReviewBandchain
