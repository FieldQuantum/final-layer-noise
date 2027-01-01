import Paper.CyclePrecisionMask

/-!
# The executable fixed-count program and its charge

The input mask S is the set of erasures. The output is indexed by
its complement. The two natural inputs M and J give the requested
base reciprocal M n^J. The service has no access to the random seed.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision.Service
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.OracleInput Paper.ReadoutSeeds
open Paper.CycleCircuit Paper.CycleColumns Paper.TensorCost Paper.Sampler
open Paper.SpecialUnitary (embed productHaar)

variable {σ : ℕ → Fin 4} {L d k K M J T j : ℕ}
variable {o : Service σ L d} {U : Gates σ L d} {X : Ensemble σ L d}

abbrev FixedTape (k M J : ℕ) (S : Finset (Site L)) :=
  KeptTape (univ \ S) (maskHeader L k M J).1

def drawFixed (o : Service σ L d) (K k M J : ℕ) (S : Finset (Site L))
    (seed : FixedTape k M J S) : ↥(univ \ S) → Bool :=
  o.drawRetained K (maskHeader L k M J).1 (univ \ S) seed

def timeFixed (o : Service σ L d) (K k M J : ℕ) (S : Finset (Site L))
    (seed : FixedTape k M J S) : ℕ :=
  maskTime L k M J + o.timeRetained K (maskHeader L k M J).1 (univ \ S) seed

noncomputable def fixedLaw (o : Service σ L d) (K k M J : ℕ) (S : Finset (Site L))
    (x : ↥(univ \ S) → Bool) : ℝ :=
  ((univ.filter fun seed : FixedTape k M J S => o.drawFixed K k M J S seed = x).card : ℝ) /
    Fintype.card (FixedTape k M J S)

noncomputable def fixedTV (o : Service σ L d) (K k M J : ℕ) (S : Finset (Site L))
    (X : Ensemble σ L d) : ℝ :=
  tv (marginalDist (born σ L d (embed X)) (univ \ S)) (o.fixedLaw K k M J S)

theorem fixed_seed {S : Finset (Site L)} (hS : S.card = k) (M J : ℕ) :
    let n := L*L
    Fintype.card (FixedTape k M J S) = 2^((n-k)*bits n (fixedRequest n k M J)) := by
  have hc : Fintype.card (Site L) = L*L := by simp [Site]
  have hk : k ≤ L*L := hS ▸ (card_le_univ S).trans_eq hc
  dsimp only [FixedTape]
  rw [kept_seed,(maskHeader_spec hk M J).1,card_sdiff (subset_univ S),
    card_univ,hc,hS]

theorem fixedLaw_eq (o : Service σ L d) (hk : k ≤ L*L) (K M J : ℕ)
    (S : Finset (Site L)) :
    o.fixedLaw K k M J S =
      o.retainedLaw K (fixedRequest (L*L) k M J) (univ \ S) := by
  change o.retainedLaw K (maskHeader L k M J).1 (univ \ S) = _
  rw [(maskHeader_spec hk M J).1]

theorem fixedTV_eq (o : Service σ L d) (hk : k ≤ L*L) (K M J : ℕ)
    (S : Finset (Site L)) (X : Ensemble σ L d) :
    o.fixedTV K k M J S X = o.loss K (fixedRequest (L*L) k M J) S X := by
  rw [fixedTV, fixedLaw_eq o hk,loss]

theorem Entries.fixedTV_transcript (h : o.Entries (embed X) T j)
    (hk : k ≤ L*L) (K M J : ℕ) (S : Finset (Site L)) :
    let n := L*L
    let m := fixedRequest n k M J
    o.fixedTV K k M J S X = keptError (allowance d T j n m) K m S X (o.transcript m) := by
  rw [fixedTV_eq o hk,h.loss_eq]

theorem Entries.fixedTV_le (h : o.Entries (embed X) T j)
    (hk : k ≤ L*L) (K M J : ℕ) (S : Finset (Site L)) :
    o.fixedTV K k M J S X ≤ keptBound σ L d K (fixedRequest (L*L) k M J) S X := by
  rw [h.fixedTV_transcript hk]
  exact keptError_le (h.available _) K S

theorem Entries.fixed_bad (h : o.Entries (embed X) T j) (hk : k ≤ L*L)
    {S : Finset (Site L)} {t : ℝ} (ht : t ≤ o.fixedTV K k M J S X) :
    X ∈ failure σ L d K (fixedRequest (L*L) k M J) S t := by
  rw [h.fixedTV_transcript hk] at ht
  exact ⟨_,_,h.available _,ht⟩

theorem Entries.timeFixed_le (h : o.Entries U T j) (hk : k ≤ L*L)
    (K M J : ℕ) (S : Finset (Site L)) (seed : FixedTape k M J S) :
    let n := L*L
    let m := fixedRequest n k M J
    o.timeFixed K k M J S seed ≤ maskTime L k M J +
      totalBudget d K (allowance d T j n m) n m := by
  intro n m
  apply (Nat.add_le_add_left (h.timeRetained_le K (maskHeader L k M J).1
    (univ \ S) seed) (maskTime L k M J)).trans
  rw [(maskHeader_spec hk M J).1]

theorem polynomial_fixed (d K T j J : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L k M : ℕ) (U : Gates σ L d) (o : Service σ L d),
      k ≤ L*L → o.Entries U T j → ∀ (S : Finset (Site L)) (seed : FixedTape k M J S),
        o.timeFixed K k M J S seed ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,h⟩ := mask_polynomial d K T j J
  exact ⟨B,q,fun _ _ _ _ _ _ hk ho S seed =>
    (ho.timeFixed_le hk K _ _ S seed).trans (h _ _ _ hk)⟩

end Paper.CyclePrecision.Service
