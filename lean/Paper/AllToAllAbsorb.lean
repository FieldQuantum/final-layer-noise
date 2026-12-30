import Paper.AllToAllInput

/-! # Absorption of input rotations

For every input site, multiply its first touching gate on the right.
Composing these translations absorbs a product of arbitrary rotations.
The translated two-qubit unitaries are returned to SU(4) by phases,
which leave the complete density matrix unchanged. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary
noncomputable section

section Sites
variable {V ι : Type} [DecidableEq V]

private def label (e : ι → V × V) (U : ι → Gate EdgeSpace) (k : ι) :=
  ((e k).1,(e k).2,U k)

private theorem input_one (e : ι → V × V) (hp : ∀ k, (e k).1 ≠ (e k).2)
    (v : V) (B : Gate Qubit) (ks : List ι) (hn : ks.Nodup)
    (ht : ∃ k ∈ ks, (e k).1 = v ∨ (e k).2 = v) :
    ∃ A : ι → Gate EdgeSpace, (∀ k ∉ ks, A k = 1) ∧
      ∀ (U : ι → Gate EdgeSpace) (ψ : State V),
        applyGateList (ks.map (label e U)) (applySingle v B ψ) =
        applyGateList (ks.map (label e (U * A))) ψ := by
  classical
  induction ks with
  | nil => simp at ht
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.nodup_cons.mp hn
    by_cases hv : (e k).1 = v ∨ (e k).2 = v
    · let W := if (e k).1 = v then liftLeft B else liftRight B
      let A : ι → Gate EdgeSpace := fun j => if j = k then W else 1
      refine ⟨A,fun j hj => if_neg (fun h => hj (List.mem_cons.mpr (Or.inl h))),?_⟩
      intro U ψ
      have he : ks.map (label e (U * A)) = ks.map (label e U) := by
        apply List.map_congr_left
        intro j hj
        have hne : j ≠ k := fun h => hk (h ▸ hj)
        simp [label,A,hne]
      have hg : applySingle v B ψ = applyGate (e k) W ψ := by
        unfold W
        split
        · rename_i h
          rw [← h]
          simpa only [applyGate_one,mul_one] using applySingle_absorb_left (hp k) B 1 ψ
        · rename_i h
          rw [← hv.resolve_left h]
          simpa only [applyGate_one,mul_one] using applySingle_absorb_right (hp k) B 1 ψ
      change applyGateList (ks.map (label e U)) (applyGate (e k) (U k) (applySingle v B ψ)) =
        applyGateList (ks.map (label e (U * A))) (applyGate (e k) ((U * A) k) ψ)
      rw [he,hg,← applyGate_mul (hp k),Pi.mul_apply,show A k = W from if_pos rfl]
    · have ht' : ∃ j ∈ ks, (e j).1 = v ∨ (e j).2 = v := by
        obtain ⟨j,hj,h⟩ := ht
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hv h).elim
        exact ⟨j,hj,h⟩
      obtain ⟨A,hA,he⟩ := ih hks ht'
      refine ⟨A,fun j hj => hA j (fun h => hj (List.mem_cons_of_mem _ h)),?_⟩
      intro U ψ
      change applyGateList (ks.map (label e U)) (applyGate (e k) (U k) (applySingle v B ψ)) =
        applyGateList (ks.map (label e (U * A))) (applyGate (e k) ((U * A) k) ψ)
      rw [← applySingle_applyGate_comm (Ne.symm (not_or.mp hv).1) (Ne.symm (not_or.mp hv).2),
        he,Pi.mul_apply,hA k hk,mul_one]

theorem input_absorb [Fintype V] (es : List (V × V))
    (hp : ∀ e ∈ es, e.1 ≠ e.2) (ht : ∀ v, (touchingIndices es v).Nonempty)
    (W : V → Gate Qubit) :
    ∃ A : GateTable es, ∀ (U : GateTable es) (ψ : State V),
      applyGateList (zipGates es U) (applyAllSingles W ψ) =
      applyGateList (zipGates es (U * A)) ψ := by
  suffices ∀ l : List V, ∃ A : GateTable es, ∀ (U : GateTable es) (ψ : State V),
      applyGateList (zipGates es U) (applySingleList l W ψ) =
      applyGateList (zipGates es (U * A)) ψ from this _
  intro l
  induction l with
  | nil => exact ⟨1,fun U _ => by rw [mul_one]; rfl⟩
  | cons v l ih =>
    obtain ⟨k,hk⟩ := ht v
    obtain ⟨A,_,hA⟩ := input_one es.get (fun j => hp _ (List.get_mem es j)) v (W v)
      (List.finRange _) (List.nodup_finRange _) ⟨k,List.mem_finRange k,(mem_filter.mp hk).2⟩
    obtain ⟨B,hB⟩ := ih
    refine ⟨B * A,?_⟩
    intro U ψ
    change applyGateList (zipGates es U) (applySingleList l W (applySingle v (W v) ψ)) = _
    rw [hB,← mul_assoc]
    exact hA (U * B) ψ

end Sites

private theorem su_right_invariant : haarSU4.IsMulRightInvariant := by
  haveI : SecondCountableTopology SU4 :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  constructor
  intro g
  let ν := haarSU4.map (· * g)
  have hmeas : Measurable (fun U : SU4 => U * g) :=
    (continuous_id.mul continuous_const).measurable
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hmeas.aemeasurable
  haveI : ν.IsHaarMeasure := Measure.isHaarMeasure_map_mul_right haarSU4 g
  have h : ν = (Measure.haarScalarFactor ν haarSU4) • haarSU4 :=
    Measure.isMulLeftInvariant_eq_smul ν haarSU4
  have hu := congrArg (fun μ : Measure SU4 => μ Set.univ) h
  simp only [measure_univ,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,mul_one] at hu
  have hone : Measure.haarScalarFactor ν haarSU4 = 1 := by
    rw [← ENNReal.coe_inj]
    simpa using hu.symm
  change ν = haarSU4
  rw [h,hone,one_smul]

theorem su_right_preserving {ι : Type} [Fintype ι] (A : ι → SU4) :
    MeasurePreserving (MeasurableEquiv.mulRight A) (productHaar ι) (productHaar ι) := by
  haveI := su_right_invariant
  exact measurePreserving_pi (fun _ => haarSU4) (fun _ => haarSU4)
    (fun i => measurePreserving_mul_right haarSU4 (A i))

section Phase
variable {V : Type} [DecidableEq V] [Fintype V]

theorem density_phase (es : List (V × V)) {U W : GateTable es} (hp : SamePhase W U) :
    density (state es W) = density (state es U) := by
  obtain ⟨c,hc,hψ⟩ := state_phase es hp
  have h : c * star c = 1 := by rw [Complex.star_def,Complex.mul_conj',hc]; norm_num
  ext x y
  rw [hψ]
  simp only [density,Matrix.of_apply,StarMul.star_mul]
  rw [show c * state es U x * (star (state es U y) * star c) =
    c * star c * (state es U x * star (state es U y)) by ring,h,one_mul]

/-- The density law is unchanged for every fixed vector of single-qubit
input rotations. The representatives in SU(4) are chosen pointwise for
these fixed rotations, so the proof needs no measurable root selection. -/
theorem absorb_input_integral (es : List (V × V))
    (hp : ∀ e ∈ es, e.1 ≠ e.2) (ht : ∀ v, (touchingIndices es v).Nonempty)
    (W : V → Gate Qubit) (f : Mat (Config V) → ℂ) :
    (∫ S, f (density (applyGateList (zipGates es (embed S)) (productInput W)))
      ∂productHaar (Fin es.length)) =
    ∫ S, f (density (state es (embed S))) ∂productHaar (Fin es.length) := by
  obtain ⟨A,hA⟩ := input_absorb es hp ht W
  choose R z hz hR using fun i => representative (A i)
  have he (S : Fin es.length → SU4) : SamePhase (embed (S * R)) (embed S * A) := by
    intro i
    refine ⟨z i,hz i,?_⟩
    change (S i).val.val * (R i).val.val = z i • ((S i).val.val * (A i).val)
    rw [hR,mul_smul_comm]
  refine Eq.trans ?_ ((su_right_preserving R).integral_comp'
    (fun S => f (density (state es (embed S)))))
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun S => by
    change f (density (applyGateList (zipGates es (embed S)) (applyAllSingles W (ketZero V)))) =
      f (density (state es (embed (S * R))))
    rw [density_phase es (he S),hA]
    rfl

end Phase
end
end Paper.AllToAll
