import Paper.NewSingleRotation
import Paper.RoutePriorSphere
import Paper.RoutePriorCompactBlock
import Paper.ReviewMaskavgLoss

/-!
# S4. Signed records under independent special-unitary rotations

The three norm identities refer to actual inserted SU(2) gates.
The exterior record probability is part of the signed table.
-/
set_option autoImplicit false
namespace Paper.NewSingle
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SphereAxis Paper.HaarMeasure Paper.SpecialUnitary
open Paper.ChannelsConcrete (pauliXGate)
open Paper.Sampler Paper.ReviewMaskavg Paper.RoutePrior
open Paper.ReviewMaskavg.Surface (axis directions vector)
open Paper.DepthGeometry (Cyclic)
noncomputable section

/-- A genuine joint probability with the diagonal signed table, including
the endpoint t = 1/4 where one target outcome has vanishing mass. -/
theorem diagonal_distribution {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) :
    let h := fun u v : Bool => if u = v then signBit u*t else 0
    (∀ s u v, 0 ≤ realize h s u v) ∧
    (∑ u, ∑ v, ∑ s, realize h s u v) = 1 ∧
    (∀ u v, (∑ s, realize h s u v) = 1/4) ∧
    (∑ u, ∑ v, ∑ s, signBit s * realize h s u v) = 0 ∧
    (∀ u v, (∑ s, signBit s * realize h s u v) = h u v) ∧
    (∑ u, ∑ v, |h u v|) = 2*t ∧ (∑ v, |∑ u, h u v|) = 2*t ∧
    (∑ u, |∑ v, h u v|) = 2*t ∧ (∑ u, ∑ v, h u v) = 0 := by
  intro h
  have hd := diagonal_example t
  rw [abs_of_pos ht] at hd
  have hb : ∀ u v, |h u v| ≤ 1/4 := by
    intro u v
    cases u <;> cases v <;> simp [h,signBit,abs_of_pos ht] <;> linarith
  obtain ⟨hn,ho,hu,ha,he⟩ := two_bit_distribution h hb hd.2.2.2
  exact ⟨hn,ho,hu,ha,he,hd⟩

variable {m : ℕ} {Z : Type}

theorem oriented (s : Bits m) (x : Frame m) :
    directions (orient concreteAxisLaw s (embed2 (fun i => project (x i)))) =
      directions (orient concreteAxisLaw s x) := by
  funext i
  have h : dirU2 (project (x i)).val = dirU2 (x i) :=
    congrArg (fun v => (EuclideanSpace.equiv (Fin 3) ℝ) v.val) (axis_project (x i))
  apply Subtype.ext
  change vector (if s i then pauliXGate * (project (x i)).val else (project (x i)).val) =
    vector (if s i then pauliXGate * x i else x i)
  cases e : s i <;> simp [vector,dirU2_antipodal,h]

/-- Any measurable statistic of the complete signed data has the same
mean under inserted SU(2) rotations as under U(2). -/
theorem su_test {g : Z → Frame m → ℝ} (hg : ∀ z, AffineAxes concreteAxisLaw (g z))
    {f : (Z → Bits m → ℝ) → ℝ} (hf : Measurable f) :
    let T := fun x z s => g z (orient concreteAxisLaw s x)
    (∫ x, f (T (embed2 x)) ∂axes haarSU2 m) = ∫ x, f (T x) ∂axes haarU2 m := by
  intro T
  let p := fun x : Frame m => fun i => project (x i)
  have hp : MeasurePreserving p (axes haarU2 m) (axes haarSU2 m) :=
    measurePreserving_pi _ _ (fun _ => project_law)
  have hm : Measurable T :=
    measurable_pi_lambda _ fun z => measurable_pi_lambda _ fun s =>
      (hg z).meas.comp (orientation_law concreteAxisLaw s).measurable
  have he (x : Frame m) : T (embed2 (p x)) = T x := by
    funext z s
    obtain ⟨u,hu⟩ := (readAxes_bijective m).2 (ofAffine (hg z))
    have h : u.val ∘ directions = g z := congrArg (fun v : Space m => (v.val : Frame m → ℝ)) hu
    unfold T
    rw [← h,Function.comp_apply,Function.comp_apply,oriented s x]
  exact (map_mean hp (hf.comp (hm.comp (embed2_measurable m)))).symm.trans (by
    simp only [Function.comp_apply, he])

theorem su_records [Fintype Z] {g : Z → Frame m → ℝ} (hg : ∀ z, AffineAxes concreteAxisLaw (g z)) :
    let T := fun x z s => g z (orient concreteAxisLaw s (embed2 x))
    (∫ x, ∑ z, tableNorm (T x z) ∂axes haarSU2 m) = 2^m * ∑ z, normMean haarU2 (g z) ∧
    (∑ i, ∫ x, ∑ z, eraseOne (T x z) i ∂axes haarSU2 m) / (m:ℝ) =
      2^m * ∑ z, single concreteAxisLaw (g z) ∧
    (∫ x, ∑ z, eraseAll (T x z) ∂axes haarSU2 m) = 2^m * ∑ z, full haarU2 (g z) := by
  intro T
  obtain ⟨hn,ho,ha⟩ := records hg
  refine ⟨?_,?_,?_⟩
  · exact (su_test hg (f := fun p => ∑ z, tableNorm (p z))
      (by unfold tableNorm; fun_prop)).trans hn
  · refine Eq.trans ?_ ho
    congr 1
    exact sum_congr rfl fun i _ => su_test hg (f := fun p => ∑ z, eraseOne (p z) i)
      (by unfold eraseOne; fun_prop)
  · exact (su_test hg (f := fun p => ∑ z, eraseAll (p z))
      (by unfold eraseAll; fun_prop)).trans ha

/-- Physical realization of the three record identities, before the gate average.
The set C may be the old history left after any disjoint prior losses. -/
theorem physical_records {σ : ℕ → Fin 4} {L d : ℕ} {B C V : Finset (Site L)} {i : Site L}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (enum : Fin m ≃ ↥V) (hB : Disjoint V B) (hC : Disjoint V C) (hi : i ∉ V)
    (U : Index σ L d → SU4) :
    let R := leftAction (cycleFactors hσ hL hd V enum ∘ embed2)
    let T := fun x => recordTable B C V enum i (born σ L d (embed (R x U)))
    ∃ g : ((↥B → Bool) × (↥C → Bool)) → Frame m → ℝ,
    (∀ z, AffineAxes concreteAxisLaw (g z)) ∧
    (∀ x z s, T x z s = g z (orient concreteAxisLaw s (embed2 x))) ∧
    (∫ x, ∑ z, tableNorm (T x z) ∂axes haarSU2 m) = 2^m * ∑ z, normMean haarU2 (g z) ∧
    (∑ j, ∫ x, ∑ z, eraseOne (T x z) j ∂axes haarSU2 m) / (m:ℝ) =
      2^m * ∑ z, single concreteAxisLaw (g z) ∧
    (∫ x, ∑ z, eraseAll (T x z) ∂axes haarSU2 m) = 2^m * ∑ z, full haarU2 (g z) := by
  intro R T
  obtain ⟨g,hg,hT⟩ := rotated_records hσ hL hd enum hB hC hi U
  have he : T = fun x z s => g z (orient concreteAxisLaw s (embed2 x)) :=
    funext fun x => funext fun z => hT (embed2 x) z
  rw [he]
  exact ⟨g,hg,fun _ _ _ => rfl,su_records hg⟩

end
end Paper.NewSingle
