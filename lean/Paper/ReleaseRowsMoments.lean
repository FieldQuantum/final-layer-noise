import Paper.ReleaseRowsLaw
import Paper.NewCostRows

/-!
# Binomial count and cap at a retained target (SM S4)

The law counts every successful complete row. Only the subsequent
iteration caps the number used. The exact law and cap hold throughout
the sweep. The two-sided estimate on the mean uses a late target.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows
open Finset Real FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.BandFlags
open Paper.SingleSiteConcrete (succRows)
noncomputable section

variable {L N D w : ℕ} {G : Partition L N D} {i : Site L} {γ : ℝ}
  {B : Finset (Site L)}

/-- H before capping, computed from actual lost representatives. -/
def successes (J : Picks G w i) (S : Finset (Site L)) : ℕ :=
  (succRows (flags (rep J) S)).card

/-- For count statistics the conditional mask and random representatives
can be replaced by the unrestricted mask and any one fixed valid array. -/
theorem count_test (J : Picks G w i) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (g : ℕ → ℝ) :
    conditional G γ w i B (fun K S => g (successes K S)) =
      ∑ S : Finset (Site L), maskWeight γ S * g (successes J S) := by
  unfold successes
  rw [conditional_rows G hB hm (fun A => g A.card),LiteralScale.row_count,
    maskWeight_succRows_eq_trials γ (rep J) (rep_injective J) g]

/-- Exact conditional mass for every h, including h greater than k. -/
theorem binomial (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (h : ℕ) :
    let k := count G w i
    let p := 1-(1-γ)^N
    conditional G γ w i B (fun J S => if successes J S = h then 1 else 0) =
      (k.choose h : ℝ) * p^h * (1-p)^(k-h) := by
  let J := Classical.choice (picks_nonempty G w i)
  rw [count_test J hB hm (fun z => if z = h then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero]
  exact MaskAverage.successful_rows γ (rep J) (rep_injective J) h

theorem mean (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) :
    conditional G γ w i B (fun J S => (successes J S : ℝ)) =
      (count G w i : ℝ) * (1-(1-γ)^N) := by
  let J := Classical.choice (picks_nonempty G w i)
  rw [count_test J hB hm (fun z => (z : ℝ))]
  exact NewCost.mean_rows γ (rep J) (rep_injective J)

/-- SM S4, late sweep. The constants depend only on the upper bound D
on physical block width and height, with n = L². -/
theorem mean_order (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hl : 16*D ≤ L) (ht : L < 2*(i.1.val+1)) (hw : 4*w ≤ L) :
    let μ := conditional G γ w i B (fun J S => (successes J S : ℝ))
    let scale := min ((L:ℝ)^2 * γ) L
    (1-exp (-1))/(8*(D:ℝ)^2) * scale ≤ μ ∧ μ ≤ scale := by
  obtain ⟨hN,hN'⟩ := grid_bounds G
  have hk := late_count G i hl ht hw
  dsimp only
  rw [mean G hB hm]
  exact ⟨NewCost.mean_lower h₀ h₁ (by exact_mod_cast G.positive)
    (by exact_mod_cast hN') (by exact_mod_cast hk),
    NewCost.mean_upper h₀ h₁ hN ((count_lt G w i).le.trans hN)⟩

/-- An unrestricted lower estimate for every target would be false.
In particular this applies to the first row, even when γ is positive. -/
theorem early_zero (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (ht : i.1.val ≤ w) :
    conditional G γ w i B (fun J S => (successes J S : ℝ)) = 0 := by
  rw [mean G hB hm,no_rows G i ht,Nat.cast_zero,zero_mul]

/-- The moment used after keeping just the first min(w,H) successes. -/
theorem capped_moment (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let k := count G w i
    let p := 1-(1-γ)^N
    conditional G γ w i B (fun J S => a^min w (successes J S)) ≤
      a^w + (1-p+p*a)^k ∧
      a^w + (1-p+p*a)^k ≤ a^w + exp (-((1-a)*(k*p))) := by
  let J := Classical.choice (picks_nonempty G w i)
  dsimp only
  rw [count_test J hB hm (fun z => a^min w z)]
  exact NewCost.cap h₀ h₁ ha ha' w (rep J) (rep_injective J)

end
end Paper.ReleaseRows
