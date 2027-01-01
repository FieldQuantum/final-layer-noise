import Paper.DepthGeometrySchedule

/-!
# Exact four-layer counts and arbitrary cyclic order
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


/-- Every interval of length four contains a permutation of the matchings.
The start of the interval may be anywhere in a period. -/
def Cyclic (σ : ℕ → Fin 4) : Prop :=
  ∀ t, ∃ π : Equiv.Perm (Fin 4), ∀ i : Fin 4, σ (t + i.val) = π i

theorem cyclic_of_perm (π : Equiv.Perm (Fin 4)) :
    Cyclic (fun t => π ⟨t % 4, Nat.mod_lt t (by decide)⟩) := by
  intro t
  refine ⟨(Equiv.addLeft (⟨t % 4, Nat.mod_lt t (by decide)⟩ : Fin 4)).trans π, ?_⟩
  intro i
  simp only [Equiv.trans_apply, Equiv.coe_addLeft]
  congr 1
  apply Fin.ext
  simp [Fin.val_add]

theorem remaining_add (σ : ℕ → Fin 4) {s t d : ℕ} (hs : s ≤ t) (ht : t ≤ d) :
    remaining σ d s = remaining σ t s + remaining σ d t := by
  funext b
  simp only [remaining, Pi.add_apply, sum_Ico_consecutive _ hs ht]

theorem remaining_length (σ : ℕ → Fin 4) (d t : ℕ) (b : Bool) :
    remaining σ d t b ≤ d - t := by
  have hh := sum_le_sum (s := Ico t d) (fun i _ => step_le (σ i) b)
  simpa only [remaining, sum_const, smul_eq_mul, Nat.card_Ico, mul_one] using hh

variable {σ : ℕ → Fin 4}

theorem Cyclic.period (hσ : Cyclic σ) (t : ℕ) (b : Bool) :
    remaining σ (t+4) t b = 2 := by
  obtain ⟨π,hπ⟩ := hσ t
  have he : (∑ i : Fin 4, step (σ (t + i.val)) b) = 2 := by
    simp_rw [hπ]
    rw [Equiv.sum_comp π (fun m => step m b)]
    cases b <;> decide
  rw [Fin.sum_univ_eq_sum_range (fun i => step (σ (t+i)) b) 4] at he
  simpa only [remaining, Nat.add_sub_cancel_left, sum_Ico_eq_sum_range] using he



theorem Cyclic.interval_bound (hσ : Cyclic σ) (t n : ℕ) (b : Bool) :
    remaining σ (t+n) t b ≤ n / 2 + 1 := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases hn : n < 4
    · by_cases hs : n ≤ 2
      · have := remaining_length σ (t+n) t b
        omega
      have hh := congrFun (remaining_add σ (show t ≤ t+n by omega)
        (show t+n ≤ t+4 by omega)) b
      rw [Pi.add_apply,hσ.period] at hh
      omega
    have hprev := ih (n-4) (by omega) (t+4)
    rw [show t+4+(n-4) = t+n by omega] at hprev
    rw [remaining_add σ (show t ≤ t+4 by omega) (show t+4 ≤ t+n by omega),
      Pi.add_apply,hσ.period]
    omega

theorem Cyclic.remaining_bound (hσ : Cyclic σ) (d t : ℕ) (b : Bool) :
    remaining σ d t b ≤ d / 2 + 1 := by
  by_cases ht : t ≤ d
  · have hh := hσ.interval_bound t (d-t) b
    rw [Nat.add_sub_of_le ht] at hh
    omega
  have := remaining_length σ d t b
  omega

theorem Cyclic.remaining_clearance (hσ : Cyclic σ) {d ℓ : ℕ} (hd : 550 ≤ d)
    (hℓ : 12*d ≤ 5*ℓ) (t : ℕ) (b : Bool) :
    2 * remaining σ d t b + 1 < ℓ := by
  have := hσ.remaining_bound d t b
  omega


end

end Paper.DepthGeometry
