import Paper.EmpiricalWeakCollision

/-!
# SM S9. Last-row count for every readout mask

The effective last-row count is zero when no query omits a retained
outcome. Otherwise the row span is exactly w+1 and only the retained
sites in that last row contribute to the collision bound.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration.Collision

open Finset Paper.Sampler Paper.ObservableMean
open Paper.Empirical.Patch Paper.Empirical.Patch.Split
open Paper.Circuit (Site)
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] {L : ℕ}

def full (e : X ↪ Site L) (T : Finset X) (w : ℕ) :=
  ∀ i ∈ T, ∀ j ∈ T, (e i).1.val ≤ (e j).1.val+w

def last (e : X ↪ Site L) (T : Finset X) (r w : ℕ) :=
  T.filter fun i => (e i).1.val = r+w+1

def lastCount (e : X ↪ Site L) (T : Finset X) (r w : ℕ) : ℕ :=
  if full e T w then 0 else (last e T r w).card

omit [DecidableEq X] in
theorem full_count (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (h : full e T w) : lastCount e T r w = 0 := if_pos h

omit [DecidableEq X] in
theorem spans (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    ¬full e T w ↔
      (∃ i ∈ T, (e i).1.val = r) ∧ (∃ j ∈ T, (e j).1.val = r+w+1) := by
  constructor
  · unfold full
    push_neg
    rintro ⟨j,hj,i,hi,hlt⟩
    have := hRows j hj
    have := hRows i hi
    exact ⟨⟨i,hi,by omega⟩,⟨j,hj,by omega⟩⟩
  · rintro ⟨⟨i,hi,he⟩,⟨j,hj,hf⟩⟩ h
    have := h j hj i hi
    omega

omit [DecidableEq X] in
theorem span_count (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1)
    (h₀ : ∃ i ∈ T, (e i).1.val = r) (h₁ : ∃ j ∈ T, (e j).1.val = r+w+1) :
    lastCount e T r w = (last e T r w).card :=
  if_neg ((spans e T r w hRows).mpr ⟨h₀,h₁⟩)

omit [DecidableEq X] in
theorem last_mono (e : X ↪ Site L) {T U : Finset X} (h : T ⊆ U) (r w : ℕ) :
    lastCount e T r w ≤ lastCount e U r w := by
  by_cases hT : full e T w
  · rw [full_count _ _ _ _ hT]
    exact Nat.zero_le _
  have hU : ¬ full e U w := fun hu => hT (fun i hi j hj => hu i (h hi) j (h hj))
  rw [lastCount,lastCount,if_neg hT,if_neg hU]
  exact card_le_card (filter_subset_filter _ h)

theorem tail_set (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    late e T r \ early e T r w = last e T r w := by
  ext i
  simp only [late,early,last,mem_filter,mem_sdiff]
  by_cases hi : i ∈ T
  · have := hRows i hi
    simp only [hi,true_and]
    omega
  · simp [hi]

variable [Fintype X] {P : (X → Bool) → ℝ}

theorem proposal_sq (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    (∑ z, proposal P e T w z ^ 2) ≤
      (2:ℝ)^(lastCount e T r w) * ∑ z, marginalDist P T z ^ 2 := by
  by_cases h : full e T w
  · rw [no_omission hp hs e T w h,full_count e T r w h,pow_zero,one_mul]
  have hb := block_sq hp (cover e T r w)
  rw [tail_set e T r w hRows] at hb
  rw [lastCount,if_neg h,funext (proposal_block hp hs e T r w hRows)]
  exact hb

end
end Paper.Empirical.Calibration.Collision
