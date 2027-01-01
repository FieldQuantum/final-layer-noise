import Paper.MaskAverageLaw
import Paper.GroupAssemblyMask

/-!
# First erasures in the ordered successful rows

SM 1892–1918 and 3304. The selector used by the actual mask proof
takes the leftmost successful column of each of the first successful
rows. The cutoff can be smaller than the number of such rows.
-/
set_option autoImplicit false
namespace Paper.RouteReveal
open Finset
open Paper.SingleSiteConcrete (chosenBlocks chosenBlocks_pat_true succRows)
open Paper.GroupOrder Paper.GroupAssembly
noncomputable section

variable {b N : ℕ}

/-- The selected row is the one with the prescribed rank among successful
rows. Every earlier column in that row has a zero flag. -/
theorem first_flag (cap : ℕ) (pat : Fin b × Fin N → Bool)
    (k : Fin (min (succRows pat).card cap)) :
    let q := chosenBlocks cap pat k
    q.1 = (succRows pat).orderEmbOfFin rfl (Fin.castLE (min_le_left _ _) k) ∧
      pat q = true ∧ ∀ c < q.2, pat (q.1,c) = false := by
  intro q
  refine ⟨rfl,chosenBlocks_pat_true cap pat k,?_⟩
  intro c hc
  by_contra! h
  have hm : c ∈ univ.filter (fun t => pat (q.1,t) = true) :=
    mem_filter.mpr ⟨mem_univ _,by simpa using h⟩
  exact (not_le_of_gt hc) (min'_le _ c hm)

/-- With enough room, each successful row contributes exactly once. -/
theorem all_rows (cap : ℕ) (pat : Fin b × Fin N → Bool)
    (hcap : (succRows pat).card ≤ cap) (r : Fin b) (hr : r ∈ succRows pat) :
    ∃! k, (chosenBlocks cap pat k).1 = r := by
  obtain ⟨k,he⟩ := ((succRows pat).orderIsoOfFin rfl).surjective ⟨r,hr⟩
  have hk : (succRows pat).orderEmbOfFin rfl k = r := congrArg Subtype.val he
  let u : Fin (min (succRows pat).card cap) := ⟨k.val,by rw [min_eq_left hcap]; exact k.isLt⟩
  refine ⟨u,hk,fun v hv => ?_⟩
  exact Classical.byContradiction fun h =>
    SingleSiteConcrete.chosenBlocks_distinct_rows cap pat h (hv.trans hk.symm)

/-- In the actual mask the chosen site is lost and every earlier
representative in the same group row survives. -/
theorem first_lost {V : Type} [DecidableEq V] (cap : ℕ) (rep : Fin b × Fin N → V)
    (S : Finset V) (k : Fin (min (succRows (BandFlags.flags rep S)).card cap)) :
    let q := chosenBlocks cap (BandFlags.flags rep S) k
    rep q ∈ S ∧ ∀ c < q.2, rep (q.1,c) ∉ S := by
  intro q
  obtain ⟨_,h,hpre⟩ := first_flag cap (BandFlags.flags rep S) k
  exact ⟨of_decide_eq_true h,fun c hc => of_decide_eq_false (hpre c hc)⟩

/-- The compact enumeration of the past rows preserves their physical
order even for a group grid with nonuniform row heights. -/
theorem physical_order {L D : ℕ} (G : Partition L N D) (w r cap : ℕ)
    (pat : Fin (pastRows G w r).card × Fin N → Bool) :
    StrictMono (fun k => (pastLabel G w r (chosenBlocks cap pat k)).1) := by
  intro a b hab
  exact ((pastRows G w r).orderEmbOfFin rfl).strictMono
    (((succRows pat).orderEmbOfFin rfl).strictMono
      (show Fin.castLE (min_le_left _ _) a < Fin.castLE (min_le_left _ _) b from hab))

end
end Paper.RouteReveal
