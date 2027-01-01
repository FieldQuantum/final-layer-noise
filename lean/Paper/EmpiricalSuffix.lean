import Paper.EmpiricalSuffixStep
import Paper.EmpiricalFrame

/-!
# Row-major replay by one binary basis

For every retained mask and every binary generator table, the stamped
Gaussian elimination sweep computes twice the rank-error sum. Combined
with the affine-support theorem this is an exact sum of conditional TV
errors for the observed distribution of a purified circuit.
-/

set_option autoImplicit false
namespace Paper.Empirical.Suffix

open Finset FinalLayer Paper.ObservableMean Paper.Circuit Paper.Sampler Paper.Empirical.Binary

variable {I : Type} [Fintype I] [LinearOrder I] {L : ℕ}

/-- Insert the retained observation at the next site, if present. -/
def step (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (z : List (Tagged I) × ℕ) : List (Tagged I) × ℕ :=
  if i ∈ T then
    let z' := insertRow (tag M i) z.1
    (z'.1,z.2 + increment (i.1.val-w) z'.2)
  else z

def sweep (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) :
    ℕ → List (Tagged I) × ℕ
  | 0 => ([],0)
  | n+1 =>
    let z := sweep M T w n
    if hn : n < L*L then step M T w (rowMajor L ⟨n,hn⟩) z else z

def hits (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) : ℕ :=
  (sweep M T w (L*L)).2

theorem step_spec (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (z : List (Tagged I) × ℕ)
    (hb : Valid M (T ∩ pastOf i) z.1)
    (hz : (∑ j ∈ T ∩ pastOf i, rankSite (Submodule.span F (Set.range M)) T w j) =
      (z.2:ℝ)/2) :
    Valid M (T ∩ insert i (pastOf i)) (step M T w i z).1 ∧
    (∑ j ∈ T ∩ insert i (pastOf i), rankSite (Submodule.span F (Set.range M)) T w j) =
      ((step M T w i z).2:ℝ)/2 := by

  by_cases hi : i ∈ T
  · have he : T ∩ insert i (pastOf i) = insert i (T ∩ pastOf i) := by
      ext j
      by_cases hj : j = i <;> simp [hj,hi]
    have hn : i ∉ T ∩ pastOf i := fun h => not_mem_pastOf _ (mem_inter.mp h).2
    rw [step,if_pos hi,he,sum_insert hn,hz,hb.step w]
    refine ⟨hb.add i,?_⟩
    simp only [Nat.cast_add]
    ring
  · have he : T ∩ insert i (pastOf i) = T ∩ pastOf i := by
      ext j
      by_cases hj : j = i <;> simp [hj,hi]
    rw [he,step,if_neg hi]
    exact ⟨hb,hz⟩

theorem sweep_spec (M : I → Site L → F) (T : Finset (Site L)) (w n : ℕ) (hn : n ≤ L*L) :
    Valid M (T ∩ prefixSites L n) (sweep M T w n).1 ∧
    (∑ i ∈ T ∩ prefixSites L n, rankSite (Submodule.span F (Set.range M)) T w i) =
      ((sweep M T w n).2:ℝ)/2 := by
  induction n with
  | zero => simp [sweep,prefixSites_zero,valid_empty]
  | succ n ih =>
    have ht : n < L*L := by omega
    obtain ⟨hb,hv⟩ := ih ht.le
    rw [sweep,dif_pos ht,prefixSites_succ ht]
    rw [← pastOf_eq_prefixSites ht] at hb hv ⊢
    exact step_spec M T w _ _ hb hv

theorem hits_eq (M : I → Site L → F) (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, rankSite (Submodule.span F (Set.range M)) T w i) =
      (hits M T w : ℝ)/2 := by
  simpa only [prefixSites_full,inter_univ,hits] using (sweep_spec M T w (L*L) le_rfl).2

theorem frame_eq (f : Site L ↪ I) (gs : Binary.Gates I) (T : Finset (Site L)) (w : ℕ) :
    frameCount f gs T w = (hits (fun j => frameBits gs j ∘ f) T w : ℝ)/2 :=
  hits_eq _ _ _

theorem hits_frame_sum (f : Site L ↪ I) (gs : Binary.Gates I) (hg : CliffordList gs)
    (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, bitError (observed f (out gs)) T w i) =
      (hits (fun j => frameBits gs j ∘ f) T w : ℝ)/2 := by
  rw [frame_sum f gs hg,frame_eq]

/-- Average over trajectories only after performing a complete sweep on each
purified frame and retained mask. The right side is the empirical observable. -/
theorem hits_frame_mixture {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y]
    (f : Site L ↪ I) (gs : Ω → Binary.Gates I) (hg : ∀ a, CliffordList (gs a))
    (T : Ω → Finset (Site L)) (w : ℕ) (K : ∀ a, (↥(T a) → Bool) → Y → ℝ)
    (hK : ∀ a, Stochastic (K a)) {u : Ω → ℝ} (hu : ∀ a, 0 ≤ u a) :
    let law := fun a => observed f (out (gs a))
    let target := fun a => marginalDist (law a) (T a)
    let proposal := fun a => rowSampler (law a) (T a) w
    let d := tv (push u (fun a => push (target a) (K a)))
      (push u (fun a => push (proposal a) (K a)))
    let est := mean u (fun a => mean (proposal a) (shortfall (target a) (proposal a)))
    d ≤ est ∧ est ≤ mean u (fun a =>
      (hits (fun j => frameBits (gs a) j ∘ f) (T a) w : ℝ)/2) := by
  simpa only [frame_eq] using frame_mixture f gs hg T w K hK hu

end Paper.Empirical.Suffix
