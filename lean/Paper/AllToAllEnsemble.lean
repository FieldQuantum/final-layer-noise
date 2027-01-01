import Paper.AllToAllCollision
import Paper.AllToAllMask
import Paper.SpecialUnitary

/-! SU(4) Haar circuit expectation over schedules of perfect matchings.
Integrability is established for every fixed schedule. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary
open Paper.CircuitDisintegration (wordZ)
noncomputable section

section Serial
variable {V : Type} [DecidableEq V] [Fintype V]

/-- Gatewise phases alter the final vector only by a common phase. -/
theorem state_phase (es : List (V × V)) {U W : GateTable es} (hp : SamePhase W U) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ state es W = fun x => c * state es U x := by
  let run (A : GateTable es) (l : List (Fin es.length)) := applyGateList
    (l.map fun i => ((es.get i).1,(es.get i).2,A i)) (ketZero V)
  have h (l : List (Fin es.length)) :
      ∃ c : ℂ, ‖c‖ = 1 ∧ run W l = fun x => c * run U l x := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨1,norm_one,by simp [run,applyGateList]⟩
    | append_singleton l i ih =>
      obtain ⟨b,hb,he⟩ := ih
      obtain ⟨z,hz,hg⟩ := hp i
      have hstep (A) : run A (l ++ [i]) = applyGate (es.get i) (A i) (run A l) := by
        simp [run,applyGateList,List.foldl_append]
      refine ⟨z*b,by rw [norm_mul,hz,hb,one_mul],?_⟩
      rw [hstep,hstep,he,CircuitDisintegration.applyGate_smul]
      funext x
      simp only [applyGate,hg,Matrix.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  exact h (List.finRange es.length)

theorem born_phase (es : List (V × V)) {U W : GateTable es} (hp : SamePhase W U) :
    bornProb (state es W) = bornProb (state es U) := by
  obtain ⟨c,hc,hs⟩ := state_phase es hp
  funext x
  rw [hs,bornProb,bornProb,norm_mul,hc,one_mul]

theorem continuous_word (A : Finset V) :
    Continuous (fun ψ : State V => walsh (bornProb ψ) A) := by
  unfold walsh bornProb
  exact continuous_finset_sum _ fun x _ =>
    (((continuous_apply (configBoolEquiv V x)).norm).pow 2).mul continuous_const

/-- Integrable test functions on all SU(4) gates of a fixed edge list. -/
theorem su_integrable (es : List (V × V)) {f : State V → ℝ} (hf : Continuous f) :
    Integrable (fun A => f (state es (embed A))) (productHaar (Fin es.length)) := by
  haveI : SecondCountableTopology SU4 :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have he : Continuous (embed (ι := Fin es.length)) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hc : Continuous (state es) := continuous_pi (continuous_state es)
  exact (hf.comp (hc.comp he)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


/-- Transfer the exact Walsh moments from U(4) to SU(4). -/
theorem su_word_square (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (A : Finset V) :
    (∫ U, walsh (bornProb (state es (embed U))) A ^ 2 ∂productHaar (Fin es.length)) =
      pauliRun es (productOn univ zeroSite) (wordZ A) := by
  let f (U : GateTable es) := walsh (bornProb (state es U)) A ^ 2
  have hcont : Continuous f :=
    ((continuous_word A).comp (continuous_pi (continuous_state es))).pow 2
  have hint : Integrable f (circuitHaar (Fin es.length)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hphase : ∀ W U, SamePhase W U → f W = f U := fun _ _ h => by
    unfold f; rw [born_phase es h]
  have h := (SpecialUnitary.transfer hint hphase 1).2
  simp only [one_mul,f] at h
  rw [h, ← haar_pauli_square es hp (wordZ A)]
  simp_rw [pauliSquare_wordZ]

end Serial

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

/-- The experiment samples an independent uniform matching at each layer and an
independent Haar-distributed SU(4) gate at each occurrence in the resulting
schedule. The input of the state vector circuit is the computational zero state. -/
def expectation (d : ℕ) (f : State V → ℝ) : ℝ :=
  avg fun σ : Schedule V d =>
    ∫ U, f (state (edges σ) (embed U)) ∂productHaar (Fin (edges σ).length)

/-- Every continuous test entering the sampling result has a defined integral
on each schedule, even for masks retaining no outcomes. -/
theorem expectation_integrable {f : State V → ℝ} (hf : Continuous f) (σ : Schedule V d) :
    Integrable (fun U => f (state (edges σ) (embed U))) (productHaar (Fin (edges σ).length)) :=
  su_integrable _ hf

theorem expectation_mono (d : ℕ) {f g : State V → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ ψ, normSqState ψ = 1 → f ψ ≤ g ψ) :
    expectation d f ≤ expectation d g := by
  apply avg_le
  intro σ
  exact integral_mono (expectation_integrable hf σ) (expectation_integrable hg σ)
    fun U => hle _ (state_norm _ (proper_edges σ) (embed U))

theorem expectation_mul (d : ℕ) (a : ℝ) (f : State V → ℝ) :
    expectation d (fun ψ => a * f ψ) = a * expectation d f := by
  unfold expectation
  simp_rw [integral_const_mul]
  rw [avg_mul]

theorem expectation_sum {I : Type} [Fintype I] (d : ℕ) (f : I → State V → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    expectation d (fun ψ => ∑ i, f i ψ) = ∑ i, expectation d (f i) := by
  unfold expectation
  rw [← avg_sum]
  exact avg_congr fun σ => integral_finset_sum _ fun i _ => expectation_integrable (hf i) σ


theorem expectation_add (d : ℕ) {f g : State V → ℝ} (hf : Continuous f) (hg : Continuous g) :
    expectation d (fun ψ => f ψ + g ψ) = expectation d f + expectation d g := by
  unfold expectation
  rw [← avg_add]
  exact avg_congr fun σ => integral_add (expectation_integrable hf σ) (expectation_integrable hg σ)

theorem expectation_const (heven : Even (Fintype.card V)) (d : ℕ) (a : ℝ) :
    expectation d (fun _ : State V => a) = a := by
  letI := layer_nonempty heven
  unfold expectation
  apply Eq.trans _ (avg_const (I := Schedule V d) a)
  apply avg_congr
  intro σ
  simp

theorem expectation_jensen (heven : Even (Fintype.card V)) (d : ℕ)
    {f : State V → ℝ} (hf : Continuous f) :
    expectation d f ^ 2 ≤ expectation d (fun ψ => f ψ ^ 2) := by
  let m := expectation d f
  have h : expectation d (fun ψ => 2*m * f ψ) ≤
      expectation d (fun ψ => f ψ^2 + m^2) :=
    expectation_mono d (continuous_const.mul hf) ((hf.pow 2).add continuous_const)
      fun ψ _ => by linarith [sq_nonneg (f ψ - m)]
  rw [expectation_mul, expectation_add d (hf.pow 2) continuous_const, expectation_const heven] at h
  unfold m at h
  linarith

theorem expectation_word_square (hd : 0 < d) (A : Finset V) :
    expectation d (fun ψ => walsh (bornProb ψ) A ^ 2) = expand (weights d) (wordZ A) := by
  rw [expand, linear_test d (fun H => swapCoeff H (wordZ A))]
  apply avg_congr
  intro σ
  rw [su_word_square _ (proper_edges σ),zero_expand hd σ]
  rfl

open Paper.Sampler (marginalDist)

/-- Collision as the Walsh-square test on the entire retained cube. -/
theorem retained_collision (p : (V → Bool) → ℝ) (T : Finset V) :
    (2:ℝ)^T.card * ∑ y, marginalDist p T y ^ 2 =
      ∑ A : Finset ↥T, walsh p (A.image Subtype.val) ^ 2 := by
  simpa only [Fintype.card_coe,SquareFar.walsh_marginal] using collision_walsh (marginalDist p T)


/-- Exact normalized collision probability after discarding any fixed mask. -/
theorem expected_collision (hd : 0 < d) (S : Finset V) :
    (2:ℝ)^(univ \ S).card *
      expectation d (fun ψ => ∑ y, marginalDist (bornProb ψ) (univ \ S) y ^ 2) =
      ∑ H, weights d H * (1/2 : ℝ)^(H ∩ S).card := by
  rw [← expectation_mul]
  simp_rw [retained_collision]
  rw [expectation_sum d (fun (A : Finset ↥(univ \ S)) (ψ : State V) =>
    walsh (bornProb ψ) (A.image Subtype.val) ^ 2) (fun _ => (continuous_word _).pow 2)]
  simp_rw [expectation_word_square hd]
  exact expansion_marginal _ _


theorem full_collision (p : (V → Bool) → ℝ) :
    (∑ y, marginalDist p univ y ^ 2) = ∑ x, p x ^ 2 := by
  let e : (V → Bool) ≃ (↥(univ : Finset V) → Bool) := {
    toFun := Paper.Sampler.restrict univ
    invFun := fun y i => y ⟨i,mem_univ i⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← e.sum_comp (fun y => marginalDist p univ y ^ 2)]
  refine sum_congr rfl fun x _ => ?_
  have hf (z : V → Bool) : Paper.Sampler.agreeOn univ (Paper.Sampler.pad univ (e x)) z ↔ z = x := by
    rw [Paper.Sampler.agreeOn_pad_iff Subset.rfl]
    exact funext_iff.symm.trans e.injective.eq_iff
  simp [marginalDist,Paper.Sampler.marginalOn,sum_filter,hf]

/-- The full-register swap mass is the collision probability of the actual
random circuit, multiplied by the dimension of the register. -/
theorem swap_mass (V : Type) [LinearOrder V] [Fintype V] (hd : 0 < d) :
    Z V d = (2:ℝ)^Fintype.card V *
      expectation d (fun ψ : State V => ∑ y, bornProb ψ y ^ 2) := by
  have h (p : (V → Bool) → ℝ) :
      (∑ y, marginalDist p (univ \ ∅) y ^ 2) = ∑ x, p x ^ 2 := by
    have hc (T : Finset V) (ht : T = univ) :
        (∑ y, marginalDist p T y ^ 2) = ∑ x, p x ^ 2 := by subst T; exact full_collision p
    exact hc _ sdiff_empty
  simpa only [h,sdiff_empty,card_univ,inter_empty,card_empty,pow_zero,mul_one,
    Z,total] using (expected_collision hd (∅ : Finset V)).symm

end
end Paper.AllToAll
