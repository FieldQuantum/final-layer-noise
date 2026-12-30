import Paper.RouteCliffordLifts
import Paper.RouteCliffordFigure

/-!
# Figure 4b. Uniform projective Cliffords and the unsigned replay

The two upper bounds are independent of the Pauli lift. Consequently
the ideal trial distribution used by the unsigned replay bounds the
mean physical TV also for the uniform projective Clifford ensemble.
The physical output law itself can depend on signs.
-/

set_option autoImplicit false

namespace Paper.RouteClifford

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Binary
open Paper.ObservableMean
noncomputable section

variable {L m : ℕ}

abbrev SignedIDs (L : ℕ) := Fin (circuitEdges L 10).length → Fin 720 × PairLabel

def unsignedIDs (ids : SignedIDs L) : GateIDs L := fun j => (ids j).1

def uniformSigned (L : ℕ) (ids : SignedIDs L) : ℝ :=
  iid (fun _ : Fin 720 × PairLabel => (1 : ℝ) / 11520) ids

def signedGates (L : ℕ) (e : Fin 720 ≃ Generator.Action) (ids : SignedIDs L) :=
  lattice (L := L) (d := 10) (fun j => signedGate (e (ids j).1) (ids j).2)
    (fun _ => signed_clifford _ _)

theorem signed_law (L : ℕ) :
    (∀ x, 0 ≤ uniformSigned L x) ∧ ∑ x, uniformSigned L x = 1 := by
  refine ⟨fun x => iid_nonneg (fun _ => by norm_num) x, ?_⟩
  apply iid_sum
  norm_num [PairLabel, PLabel]

/-- Forgetting the independent Pauli choices gives the product law on
the 720 IDs. -/
theorem forget_uniform (L : ℕ) (f : GateIDs L → ℝ) :
    mean (uniformSigned L) (fun ids => f (unsignedIDs ids)) = mean (uniformIDs L) f := by
  let j := (circuitEdges L 10).length
  let e := Equiv.arrowProdEquivProdArrow (Fin j) (fun _ => Fin 720) (fun _ => PairLabel)
  let ν : (Fin j → PairLabel) → ℝ := iid (fun _ => (1 : ℝ) / 16)
  have hs : ∑ t, ν t = 1 := by
    apply iid_sum
    norm_num [PairLabel, PLabel]
  unfold mean
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun ids _ => ?_
  have he (t) : uniformSigned L (e.symm (ids,t)) = uniformIDs L ids * ν t := by
    unfold uniformSigned uniformIDs ν iid
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by norm_num
  change (∑ t, uniformSigned L (e.symm (ids,t)) * f ids) = _
  simp_rw [he]
  rw [← sum_mul, ← mul_sum, hs, mul_one]

private theorem flag_relabel {a b : ℕ} (e : b = a) (p : ℝ)
    (f : (Fin a → Bool) → ℝ) (g : (Fin b → Bool) → ℝ)
    (h : ∀ z, f z = g (fun i => z (Fin.cast e i))) :
    (∑ z, flagWeight p z * f z) = ∑ z, flagWeight p z * g z := by
  subst b
  exact sum_congr rfl fun z _ => congrArg (flagWeight p z * ·) (h z)

theorem unsigned_retained (p q : ℝ) (w : ℕ) (gs : List (Operation (Site L))) :
    retainedMean p q w gs = retainedMean p q w (gs.map unsigned) := by
  apply flag_relabel (by simp)
  intro z
  refine sum_congr rfl fun S _ => congrArg (maskWeight (2*q) S * ·) (congrArg violation ?_)
  have he := unsigned_observable (marked_same gs z) S w
  unfold observable at he
  apply Nat.cast_injective (R := ℝ)
  linarith only [he]

theorem forget_signed (e : Fin 720 ≃ Generator.Action) (ids : SignedIDs L) :
    (signedGates L e ids).map unsigned = gates L e (unsignedIDs ids) := by
  have h (a s) : asAction (signedGate a s) (signed_clifford a s) = a :=
    Subtype.ext (signed_forward a s)
  simp only [signedGates, gates, lattice, List.map_map, Function.comp_def,
    unsigned, unsignedIDs, h]

theorem signed_means (L : ℕ) (e : Fin 720 ≃ Generator.Action) (p q : ℝ) (w : ℕ) :
    mean (uniformSigned L) (retainedMean p q w ∘ signedGates L e) =
        mean (uniformIDs L) (retainedMean p q w ∘ gates L e) ∧
      mean (uniformSigned L) (population p q w ∘ signedGates L e) =
        mean (uniformIDs L) (population p q w ∘ gates L e) := by
  constructor
  · rw [← forget_uniform]
    refine sum_congr rfl fun ids _ => ?_
    simp only [Function.comp_apply]
    rw [unsigned_retained, forget_signed]
  · rw [← forget_uniform]
    refine sum_congr rfl fun ids _ => ?_
    simp only [Function.comp_apply]
    rw [unsigned_population, forget_signed]

/-- Uniform signed circuits on the left, independent unsigned replay
trials on the right. This applies both to equal rates and to readout only. -/
theorem signed_batch (L : ℕ) (e : Fin 720 ≃ Generator.Action)
    {C : Replay.Decoder} (hC : Replay.Correct C) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hm : 0 < m) :
    let G := signedGates L e
    let k := trialCount (gates L e) C 8
    let ν := trialWeight (gates L e) (uniformIDs L) p q
    let draws : (Fin m → Trial (gates L e)) → ℝ := iid ν
    let retained := mean draws (empirical (violation ∘ k))
    let plotted := mean draws (empirical (fun x => (k x : ℝ) / 2))
    mean (uniformSigned L) (fun i => tv (target p q (G i)) (sampler p q 8 (G i))) ≤ retained ∧
      retained ≤ plotted ∧ plotted = mean (uniformSigned L) (population p q 8 ∘ G) := by
  obtain ⟨hs,_,hle,hpl⟩ := figure_batch L e hC hp hq hm
  obtain ⟨hex,hpop⟩ := signed_means L e p q 8
  refine ⟨?_,hle,hpl.trans hpop.symm⟩
  dsimp only
  rw [empirical_mean hs.2 _ hm, (trial_means (gates L e) (uniformIDs L) p q 8 hC).1, ← hex]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (physical _ _ hp hq).1
    ((signed_law L).1 i)

end
end Paper.RouteClifford
