import Paper.ArxivRevealRounding
import Paper.ReviewBandchainTelescope
import Paper.ReviewTensorHistory

/-!
# SM S3, lines 359–399. One reveal for each omitted site

Use the affine and two-column identities of V2. Reindex by j ∈ Cᵢ so
that each term refers to the exact set Fⱼ before j, independently of the
circuit and the observed values. This is the conditioning set needed in
the two-point estimate.
-/

set_option autoImplicit false
namespace Paper.ArxivReveal
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit.Reveal
open Paper.ReviewBandchain
open Paper.ReviewTensor (history_partition)
noncomputable section

variable {L w : ℕ} {T : Finset (Site L)} {i j : Site L}
  {p : (Site L → Bool) → ℝ}

/-- The reveal list at i is a permutation of the old retained sites. -/
structure Order (T : Finset (Site L)) (w : ℕ) where
  sites : Site L → List (Site L)
  nodup : ∀ i, (sites i).Nodup
  covers : ∀ i, (sites i).toFinset = retainedOld T w i

/-- A default order exists for every T and w, including empty histories. -/
def defaultOrder (T : Finset (Site L)) (w : ℕ) : Order T w where
  sites i := (retainedOld T w i).toList
  nodup _ := nodup_toList _
  covers _ := toList_toFinset _

variable (A : Order T w)

local instance : BEq (Site L) := instBEqOfDecidableEq

/-- Fⱼ in SM 388, the window and the strict predecessors of j. -/
def known (i j : Site L) :=
  before (retainedWindow T w i) (A.sites i) ((A.sites i).idxOf j)

/-- Each pair obeys the exclusions in SM 402. Revealing j cannot
introduce an omitted output site or a future site. -/
theorem admissible (hj : j ∈ retainedOld T w i) :
    i ≠ j ∧ i ∉ known A i j ∧ j ∉ known A i j ∧
      retainedWindow T w i ⊆ known A i j ∧ insert j (known A i j) ⊆ T ∩ pastOf i := by
  obtain ⟨hBC,hdis⟩ := history_partition T w i
  have hsub : known A i j ⊆ T ∩ pastOf i := by
    rw [← hBC]
    refine union_subset_union Subset.rfl ?_
    rw [← A.covers]
    exact fun v hv => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hjp : j ∈ T ∩ pastOf i := hBC ▸ mem_union_right (retainedWindow T w i) hj
  have hi : i ∉ T ∩ pastOf i := fun h => not_mem_pastOf i (mem_inter.mp h).2
  refine ⟨fun e => hi (e ▸ hjp),fun h => hi (hsub h),?_,subset_union_left,insert_subset hjp hsub⟩
  intro h
  have hm := (mem_union.mp h).resolve_left (disjoint_left.mp hdis.symm hj)
  obtain ⟨k,hk,he⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hm)
  have hidx := List.idxOf_getElem (A.nodup i) k (lt_min_iff.mp hk).2
  rw [he] at hidx
  exact (lt_min_iff.mp hk).1.ne hidx.symm

/-- Change from list positions to an ordinary sum on Cᵢ without
multiplicities, preserving the record of previous reveals. -/
theorem reindex (i : Site L) (f : Finset (Site L) → Site L → ℝ) :
    (∑ k : Fin (A.sites i).length,
      f (before (retainedWindow T w i) (A.sites i) k) ((A.sites i).get k)) =
    ∑ j ∈ retainedOld T w i, f (known A i j) j := by
  rw [← A.covers]
  refine sum_bij (fun k _ => (A.sites i).get k)
    (fun k _ => List.mem_toFinset.mpr (List.get_mem _ k))
    (fun _ _ _ _ h => (A.nodup i).get_inj_iff.mp h) ?_ ?_
  · intro j hj
    have h := List.idxOf_lt_length (List.mem_toFinset.mp hj)
    exact ⟨⟨_,h⟩,mem_univ _,List.idxOf_get h⟩
  · intro k _
    rw [known,List.get_idxOf (A.nodup i)]

/-- The signed telescope of SM 390–391 before absolute values. -/
theorem telescope (p : (Site L → Bool) → ℝ) (i : Site L) (x : Site L → Bool) :
    condSpinOn p (T ∩ pastOf i) i x - condSpinOn p (retainedWindow T w i) i x =
      ∑ j ∈ retainedOld T w i,
        (condSpinOn p (insert j (known A i j)) i x - condSpinOn p (known A i j) i x) := by
  have h := signed_reveals p (retainedWindow T w i) (A.sites i) i x
  rw [A.covers,(history_partition T w i).1] at h
  exact h.trans (reindex A i fun F j => condSpinOn p (insert j F) i x - condSpinOn p F i x)

/-- Full spin and bit versions of the average in SM 396–399. Only
positive records of F are used in either expectation. -/
theorem reveal_records (hp : ∀ x, 0 ≤ p x) (F : Finset (Site L)) (i j : Site L) :
    let Z := univ.filter (fun z => 0 < marginalDist p F z)
    delta p F i j =
      (∑ z ∈ Z, marginalDist p F z * |condCovOn p F i j (pad F z)|) / 2 ∧
    delta p F i j =
      2 * ∑ z ∈ Z, marginalDist p F z * |bitCovariance p F i j (pad F z)| := by
  intro Z
  have hr : BandChain.Reads F (fun x => |condCovOn p F i j x|) :=
    fun _ _ h => congrArg abs (condCovOn_congr h)
  have he : delta p F i j =
      (∑ z ∈ Z, marginalDist p F z * |condCovOn p F i j (pad F z)|) / 2 := by
    rw [positive_records hp hr]
    change _ = averageCov p F i j / 2
    rw [averageCov_eq_delta hp]
    ring
  refine ⟨he,he.trans ?_⟩
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [covariance_bit,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  ring

/-- Triangle inequality with one charge for each omitted site. -/
theorem site_reveals (hp : ∀ x, 0 ≤ p x) (hi : i ∈ T) :
    deltaSite p T w i / 2 ≤ ∑ j ∈ retainedOld T w i, delta p (known A i j) i j := by
  have h := sequence_spin hp (retainedWindow T w i) (A.sites i) i
  rw [A.covers,(history_partition T w i).1] at h
  rw [deltaSite,if_pos hi]
  refine h.trans_eq ?_
  rw [reindex A i (fun F j => averageCov p F i j),sum_div]
  exact sum_congr rfl fun j _ => by rw [averageCov_eq_delta hp]; ring

end
end Paper.ArxivReveal
