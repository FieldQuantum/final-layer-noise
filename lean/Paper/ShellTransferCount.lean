import Paper.ShellTransferPhysical

/-!
# The physical estimate in terms of all unread group rows and columns

For the measured sites, including the endpoints, the relevant quantity
is a completely determined integer. One representative per occupied row
or column of the complement realizes the larger projection cardinality.
-/
set_option autoImplicit false

namespace Paper.ShellTransfer
open Finset Real FinalLayer MeasureTheory Paper.Circuit Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4}

def unreadGroups (P : Tiling L d) (S : Finset (Site L)) : Labels :=
  grid (groups L d) \ S.image (groupOf P)

def unreadCount (P : Tiling L d) (S : Finset (Site L)) : ℕ :=
  max ((unreadGroups P S).image Prod.fst).card ((unreadGroups P S).image Prod.snd).card

theorem unreadGroups_iff {P : Tiling L d} {S : Finset (Site L)} {A : Labels} :
    A ⊆ unreadGroups P S ↔ A ⊆ grid (groups L d) ∧ unread (groupOf P) S A := by
  rw [unread_iff]
  constructor
  · intro h
    exact ⟨fun _ ha => (mem_sdiff.mp (h ha)).1,fun x hx ha =>
      (mem_sdiff.mp (h ha)).2 (mem_image_of_mem _ hx)⟩
  · rintro ⟨h,h'⟩ p hp
    refine mem_sdiff.mpr ⟨h hp,?_⟩
    intro hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact h' x hx hp

theorem projection (U : Labels) (c : Point → ℕ) :
    ∃ A ⊆ U, Set.InjOn c A ∧ A.card = (U.image c).card := by
  let I := U.image c
  have h : ∀ i ∈ I, ∃ p ∈ U, c p = i := fun _ hi => mem_image.mp hi
  choose! f hf hc using h
  refine ⟨I.image f,?_,?_,card_image_of_injOn ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hf i hi
  · intro p hp q hq he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact congrArg f ((hc i hi).symm.trans (he.trans (hc j hj)))
  · intro i hi j hj he
    exact (hc i hi).symm.trans ((congrArg c he).trans (hc j hj))

theorem unreadCount_greatest (P : Tiling L d) (S : Finset (Site L)) :
    IsGreatest {m : ℕ | ∃ A ⊆ grid (groups L d), unread (groupOf P) S A ∧
      separate A ∧ A.card = m} (unreadCount P S) := by
  constructor
  · unfold unreadCount
    rcases max_choice ((unreadGroups P S).image Prod.fst).card
        ((unreadGroups P S).image Prod.snd).card with h | h
    · obtain ⟨A,hA,hi,hc⟩ := projection (unreadGroups P S) Prod.fst
      obtain ⟨hg,hu⟩ := unreadGroups_iff.mp hA
      exact ⟨A,hg,hu,Or.inl (fun _ hp _ hq hn e => hn (hi hp hq e)),hc.trans h.symm⟩
    · obtain ⟨A,hA,hi,hc⟩ := projection (unreadGroups P S) Prod.snd
      obtain ⟨hg,hu⟩ := unreadGroups_iff.mp hA
      exact ⟨A,hg,hu,Or.inr (fun _ hp _ hq hn e => hn (hi hp hq e)),hc.trans h.symm⟩
  · rintro _ ⟨A,hg,hu,hs,rfl⟩
    have bound (c : Point → ℕ) (hc : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → c p ≠ c q) :
        A.card ≤ ((unreadGroups P S).image c).card := by
      have hi : Set.InjOn c A := fun _ hp _ hq h => Classical.byContradiction
        (fun hn => hc _ hp _ hq hn h)
      rw [← card_image_of_injOn hi]
      exact card_le_card (image_subset_image (unreadGroups_iff.mpr ⟨hg,hu⟩))
    exact hs.elim (fun h => (bound Prod.fst h).trans (le_max_left _ _))
      (fun h => (bound Prod.snd h).trans (le_max_right _ _))

/-- One physical tiling works for every reveal set. The measured sites
are removed before counting available group rows and columns. -/
theorem sharp_pair (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L) :
    ∃ P : Tiling L d, NoSplit P (σ (d-1)) ∧
      ∀ (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L),
        i ≠ j → i ∉ F → j ∉ F →
        let μ := productHaar (Index σ L d)
        let C := fun U => Reveal.averageCov (measurement σ L d W U) F i j
        let D := fun U => Reveal.delta (measurement σ L d W U) F i j
        let z := √(2*exp (-50*DepthProof.scale d))
        let β := |log z|/12
        let R := blockGap (groupOf P i) (groupOf P j)
        let m := unreadCount P (insert i (insert j F))
        let H := exp 1 * ((groups L d:ℝ)^2 * exp (-(R:ℝ)) + exp (-β * (m:ℝ)))
        Integrable C μ ∧ Integrable D μ ∧
          (∫ U, C U ∂μ) ≤ 144 * H ∧ (∫ U, D U ∂μ) ≤ 72 * H := by
  have hN := enough_blocks hd hL
  obtain ⟨P,hP⟩ := partition_exists hd hN (σ (d-1))
  refine ⟨P,hP,?_⟩
  intro W F i j hij hi hj μ C D z β R m H
  have hsize := size_of_endpoints hij
  refine ⟨(specialCov_transfer hσ hsize (by omega) W hj i).1,
    specialDelta_integrable hσ hsize (by omega) W hj i,?_⟩
  obtain ⟨A,hg,hu,hs,hc⟩ := (unreadCount_greatest P (insert i (insert j F))).1
  have h := sharp_absolute_pair hσ hd (by omega) P hP W F i j A A hij hi hj hg hg hu hu hs hs
  simp only [max_self,hc] at h
  exact h

end
end Paper.ShellTransfer
