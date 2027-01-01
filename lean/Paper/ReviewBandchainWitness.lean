import Paper.ReviewBandchainGeometry

/-!
# A finite-law example for the distinction between the two sums (SM S2)

A past site and a later site in a block to the left carry copies of the
target bit. The physical prefix sees the former, and the block prefix
already sees the latter before adding the old band. This example is a
statement about the comparison of laws and needs no gate average.
-/

set_option autoImplicit false
namespace Paper.ReviewBandchain.Example
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.GroupChain
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def word (T : Finset V) (b : Bool) : V → Bool := fun v => if v ∈ T then b else false

def law (T : Finset V) (x : V → Bool) : ℝ :=
  (if x = word T false then 1/2 else 0) + (if x = word T true then 1/2 else 0)

theorem law_nonneg (T : Finset V) (x : V → Bool) : 0 ≤ law T x := by
  unfold law
  split_ifs <;> norm_num

theorem law_sum (T : Finset V) : ∑ x, law T x = 1 := by
  norm_num [law,sum_add_distrib]

theorem average (T : Finset V) (f : (V → Bool) → ℝ) :
    ∑ x, law T x * f x = (f (word T false) + f (word T true)) / 2 := by
  simp [law,add_mul,ite_mul,sum_add_distrib]
  ring

theorem on_event (T : Finset V) (E : (V → Bool) → Prop) [DecidablePred E] :
    ∑ x ∈ univ.filter E, law T x =
      (if E (word T false) then 1/2 else 0) + (if E (word T true) then 1/2 else 0) := by
  simp [law,sum_add_distrib]

omit [Fintype V] in
theorem agrees {A T : Finset V} (ha : (A ∩ T).Nonempty) (b c : Bool) :
    agreeOn A (word T b) (word T c) ↔ c = b := by
  obtain ⟨i,hi⟩ := ha
  constructor
  · intro h
    simpa [word,(mem_inter.mp hi).2] using h i (mem_inter.mp hi).1
  · rintro rfl j _
    rfl

theorem spin_seen {A T : Finset V} {i : V} (hi : i ∈ T) (ha : (A ∩ T).Nonempty)
    (b : Bool) :
    condSpinOn (law T) A i (word T b) = signBit b := by
  unfold condSpinOn condFalseOn marginalOn
  simp only [on_event,agrees ha]
  cases b <;> norm_num [word,hi,signBit]

theorem spin_unseen {T : Finset V} {i : V} (hi : i ∈ T) (x : V → Bool) :
    condSpinOn (law T) ∅ i x = 0 := by
  unfold condSpinOn condFalseOn marginalOn
  simp only [on_event]
  norm_num [agreeOn,word,hi]

theorem gap {L N D : ℕ} (P : Partition L N D) (w : ℕ)
    {T : Finset (Site L)} {i : Site L} (hi : i ∈ T)
    (hp : (T ∩ pastOf i).Nonempty)
    (hb : (blockWindow T P w i ∩ T).Nonempty)
    (he : extendedWindow T P w i = ∅) :
    deltaSite (law T) T w i = 1 ∧
      blockShift (law T) T P w i + rowShift (law T) T P w i = 0 := by
  have hw : retainedWindow T w i = ∅ := by
    apply subset_empty.mp
    rw [← he]
    exact retainedWindow_subset P T w i
  have hp' : ((T ∩ pastOf i) ∩ T).Nonempty := by
    obtain ⟨v,hv⟩ := hp
    exact ⟨v,mem_inter.mpr ⟨hv,(mem_inter.mp hv).1⟩⟩
  have hb' : ((blockWindow T P w i ∪ (T ∩ oldRegion P w (blockOf P i).1)) ∩ T).Nonempty :=
    hb.mono (inter_subset_inter subset_union_left Subset.rfl)
  have hr : rowShift (law T) T P w i = 0 := by
    rw [rowShift_eq P (law_nonneg T),he,hw]
    simp [BandChain.shift,condSpinOn]
  constructor
  · rw [deltaSite,if_pos hi,hw,average]
    norm_num [spin_seen hi hp',spin_unseen hi,signBit]
  · rw [hr,add_zero,blockShift,residualNorm_eq_prediction_diff (law_nonneg T)
      ((blockWindow_disjoint_old P T w i).mono_right inter_subset_right),average]
    simp [spin_seen hi hb',spin_seen hi hb]

open Paper.CoarseGrid Paper.CycleCircuit

/-- The first site in the lower-right block is the target. The other
two retained sites lie two rows above and one row below respectively. -/
theorem gap_example :
    let P := grouped (L := 40) (d := 1) (by decide) (by decide)
    let i : Site 40 := (20,20)
    let T : Finset (Site 40) := {i,(18,20),(21,19)}
    (∀ x, 0 ≤ law T x) ∧ (∑ x, law T x = 1) ∧
    deltaSite (law T) T 1 i = 1 ∧
      blockShift (law T) T P 1 i + rowShift (law T) T P 1 i = 0 := by
  intro P i T
  let o : Site 40 := (18,20)
  let f : Site 40 := (21,19)
  have ho : o ∈ T := by simp [T,o]
  have hf : f ∈ T := by simp [T,f]
  have hk : K_of_d 1 = 1 := le_antisymm (K_of_d_le_of_le_pow (by decide)) (K_of_d_pos le_rfl)
  have hiB : GroupOrder.blockOf P i = (1,1) := by
    rw [grouped_block]
    unfold coarseBlock CoarseGrid.blockOf cellOf N_of_Ld
    rw [hk]
    norm_num [i,axisIndex]
    decide
  have hfB : GroupOrder.blockOf P f = (1,0) := by
    rw [grouped_block]
    unfold coarseBlock CoarseGrid.blockOf cellOf N_of_Ld
    rw [hk]
    norm_num [f,axisIndex]
    decide
  have hstart : rowStart P 1 = 20 := by
    dsimp only [rowStart,P,grouped,coarseCount,N_of_Ld]
    rw [hk]
    rfl
  refine ⟨law_nonneg _,law_sum _,gap P 1 (by simp [T]) ⟨o,mem_inter.mpr ⟨ho,?_⟩⟩
    ⟨f,mem_inter.mpr ⟨?_,hf⟩⟩ ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,by decide⟩
  · apply mem_union_right
    rw [mem_inter,band,mem_filter,mem_blockPast,hiB,hfB]
    simp [hf]
  · apply eq_empty_of_forall_not_mem
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨ht,hp⟩ := mem_inter.mp hv
    rw [hiB,hstart] at hv'
    rcases mem_insert.mp ht with rfl|h
    · exact not_mem_pastOf _ hp
    rcases mem_insert.mp h with rfl|h
    · exact (by decide : ¬ (20:ℕ)-1 ≤ ((18:Fin 40):ℕ)) hv'
    have hfe : v = f := mem_singleton.mp h
    subst v
    exact (by decide : ¬ (rowMajor 40).symm ((21,19) : Site 40) <
      (rowMajor 40).symm ((20,20) : Site 40)) (mem_filter.mp hp).2

end
end Paper.ReviewBandchain.Example
