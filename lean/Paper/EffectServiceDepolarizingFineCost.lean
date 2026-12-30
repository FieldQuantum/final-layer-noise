import Paper.EffectServiceDepolarizingResult
import Paper.EffectServiceCache
import Paper.EffectServiceFineCost

/-!
# Strip runtime and table sharing for product-basis depolarizing sampling

The five scalar inputs per site suffice for the same logged precision
and exponential factor as the product-effect sampler. The integer
multiple of the inverse tolerance can in particular be three.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing.Access
open Real Finset FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Sufficient)
open Paper.EffectSampler (Tape)
open Paper.EffectSampler.Service (linearFactor extra)
open Paper.OracleInput (rows)

variable {σ : ℕ → Fin 4} {L d N : ℕ} {Z : ℝ}

theorem run_eq_cached (o : Access σ L d) (K m : ℕ) (s : Tape L m) :
    o.run K m s = o.adapter.cached K m s :=
  (o.adapter.cached_eq K m s).symm

def batch (o : Access σ L d) (K m : ℕ) (s : Fin N → Tape L m) :
    (Fin N → Site L → Bool) × ℕ :=
  o.adapter.batch K m s

theorem batch_eq (o : Access σ L d) (K m : ℕ) (s : Fin N → Tape L m) :
    (o.batch K m s).1 = fun i => (o.run K m (s i)).1 :=
  o.adapter.batch_eq K m s

theorem batch_cost (o : Access σ L d) (K m : ℕ) (s : Fin N → Tape L m) (hN : 1 ≤ N)
    {C : ℕ} (h : ∀ r, o.time K m r ≤ C) : (o.batch K m s).2 ≤ N*C := by
  apply (o.adapter.batch_charge K m s hN).trans
  exact (sum_le_sum (s := univ) fun i _ => h (s i)).trans_eq (by simp)

theorem methods (d K a T j : ℕ) (hd : 4 ≤ d) (hZ : 0 < Z) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ →
      ∀ (L : ℕ) (γ ε : ℝ) (U : Gates σ L d) (V : Site L → Gate Qubit)
        (o : Access σ L d), 1 ≤ L → 0 < ε → ε ≤ 1 →
        Sufficient Z (L*L) γ ε → o.Model U γ V T j →
      let m := a*⌈1/ε⌉₊
      let n := L*L
      let w := rows L K (512*m)
      let C := B*(n+1)^q*2^(4*(d+1)*(w+2*d+1))
      request (precision n m) ≤ EffectSampler.request d n m ∧
      EffectSampler.request d n m ≤ linearFactor d a Z * n ∧
      (w:ℝ) ≤ 4*K*(2+log ((n:ℝ)/ε)/log 2 + extra a) ∧
      (∀ s : Tape L m, (o.run K m s).2 ≤ C) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s : Fin N → Tape L m, (o.batch K m s).2 ≤ N*C := by
  obtain ⟨A,r,hb⟩ := overhead_polynomial T j
  obtain ⟨B,q,hc⟩ := EffectSampler.Service.methods d K a A r hd hZ
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε U V o hL he he' hr ho m n w C
  obtain ⟨hq,hw,ht⟩ := hc σ hσ L γ ε U _ o.adapter hL he he' ho.le_one hr (ho.for_service hb)
  exact ⟨request_le_gate L d m,hq,hw,ht,fun _ hN s => o.batch_cost K m s hN ht⟩

end Paper.EffectTableDepolarizing.Access
