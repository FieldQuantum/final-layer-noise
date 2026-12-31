import Paper.ReleaseCorollaryObservable
import Paper.NewChannelLimit

/-!
# S5 and S7 for one nonunital channel in any product basis

The hypothesis Φ(I) ≠ I gives a lower bound that is independent of
the basis, site, and representation of the map. The side threshold
can depend on the channel. The program, width constant, and polynomial
bounds on its work are chosen before the channel.
-/
set_option autoImplicit false
namespace Paper.ReleaseCorollary
open Real Filter Asymptotics FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.NewObservable (minimum localRate)
open Paper.RouteNonunital (lowerBound)
noncomputable section

variable {L d K : ℕ} {Z : ℝ} {Φ : QMap}

/-- The Bloch lower bound applies directly to the eigenvalue gap of
the pulled-back effect of a linear CPTP map. -/
theorem lower_local (h : CPTP Φ) (hn : Φ 1 ≠ 1) (V : Gate Qubit) :
    0 < lowerBound Φ ∧ lowerBound Φ ≤ localRate h V := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff _).mp h
  obtain ⟨hp,_,hb⟩ := RouteNonunital.basis_bound h hn
  rw [NewObservable.localRate_action]
  exact ⟨hp,hb N rfl V⟩

/-- Different sites may use different channels. A uniform lower bound
on their Bloch estimates suffices for every product measurement basis. -/
theorem lower_minimum [Nonempty (Site L)] {Ψ : Site L → QMap}
    (h : ∀ i, CPTP (Ψ i)) (hn : ∀ i, Ψ i 1 ≠ 1)
    {r : ℝ} (hr : ∀ i, r ≤ lowerBound (Ψ i)) (V : Site L → Gate Qubit) :
    r ≤ minimum h V :=
  Finset.le_inf' _ _ fun i _ => (hr i).trans (lower_local (h i) (hn i) (V i)).2

/-- A common choice of time bounds and a uniform threshold over all
product bases. They may be chosen anew for each size, independently of
the realized random circuit. -/
def EveryBasis (d K T j P k C q B u L : ℕ) (Φ : QMap) (ε : ℝ) : Prop :=
  ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ V : Site L → Gate Qubit,
    AtAccuracy σ d K T j P k C q B u (fun _ : Site L => Φ) V ε

/-- The side threshold is uniform over all additional sitewise
channels satisfying the same positive lower bound. -/
theorem eventually_uniform (H : Product d K Z) (T j P k : ℕ) :
    ∃ C q B u : ℕ, ∀ r : ℝ, 0 < r →
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n ∧ δ n ≤ 1) →
    (fun n => log (1/δ n)) =o[atTop] (fun n : ℕ => (n:ℝ)) →
    ∀ᶠ L : ℕ in atTop,
      let n := L*L
      Z*log (2/δ n)/(n:ℝ) ≤ r ∧
      ∀ (Ψ : Site L → QMap), (∀ i, CPTP (Ψ i)) → (∀ i, Ψ i 1 ≠ 1) →
      (∀ i, r ≤ lowerBound (Ψ i)) →
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ V : Site L → Gate Qubit,
        AtAccuracy σ d K T j P k C q B u Ψ V (δ n) := by
  obtain ⟨C,q,B,u,h⟩ := H T j P k
  refine ⟨C,q,B,u,?_⟩
  intro r hr δ he hs
  have ht := NewChannel.threshold_limit Z (he.mono fun _ a => a.1) hs
  have ha : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  filter_upwards [eventually_ge_atTop 1,ha.eventually he,
    ha.eventually (ht.eventually_le_const hr)] with L hL he' hrate
  letI : Nonempty (Site L) := ⟨(⟨0,hL⟩,⟨0,hL⟩)⟩
  intro n
  refine ⟨hrate,?_⟩
  intro Ψ hΨ hn hb σ hσ V
  have hm := lower_minimum hΨ hn hb V
  exact h hσ L hL _ he'.1 he'.2 Ψ hΨ V
    (Or.inl ((NewObservable.rate_iff (Nat.mul_pos hL hL)).mp (hrate.trans hm)))

/-- For one fixed nonunital channel there is no asymptotic rate premise
left on the basis. The time is polynomial in n and inverse accuracy,
which need not be polynomial in n alone for all sequences δ here. -/
theorem nonunital (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j P k : ℕ, ∃ C q B u : ℕ,
    ∀ (Φ : QMap), CPTP Φ → Φ 1 ≠ 1 →
      0 < lowerBound Φ ∧
      ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n ∧ δ n ≤ 1) →
      (fun n => log (1/δ n)) =o[atTop] (fun n : ℕ => (n:ℝ)) →
      ∀ᶠ L : ℕ in atTop,
        let n := L*L
        Z*log (2/δ n)/(n:ℝ) ≤ lowerBound Φ ∧
        EveryBasis d K T j P k C q B u L Φ (δ n) := by
  obtain ⟨K,Z,hK,hZ,H⟩ := product hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j P k
  obtain ⟨C,q,B,u,h⟩ := eventually_uniform H T j P k
  refine ⟨C,q,B,u,?_⟩
  intro Φ hΦ hn
  have hp := (RouteNonunital.basis_bound hΦ hn).1
  refine ⟨hp,?_⟩
  intro δ he hs
  filter_upwards [h _ hp δ he hs] with L hL
  exact ⟨hL.1,fun {_} hσ => hL.2 (fun _ => Φ) (fun _ => hΦ) (fun _ => hn)
    (fun _ => le_rfl) hσ⟩

end
end Paper.ReleaseCorollary
