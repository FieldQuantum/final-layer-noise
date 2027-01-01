import Paper.AllToAllInput

/-!
# Auxiliary product-Haar input for an arbitrary list of physical gates

The list need not cover every wire. For a paired Pauli observable,
an off-diagonal term is removed by left multiplication of the last
gate touching a selected wire, or of its input rotation when idle.
-/

set_option autoImplicit false

namespace Paper.DepthProof.Auxiliary
open FinalLayer Finset MeasureTheory Paper.HaarMeasure Paper.AllToAll
open Paper.Circuit Paper.CircuitDisintegration
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

abbrev Draw (es : List (V × V)) := (V → Gate Qubit) × GateTable es

def law (es : List (V × V)) : Measure (Draw es) :=
  (inputHaar V).prod (circuitHaar (Fin es.length))

instance (es : List (V × V)) : IsProbabilityMeasure (law es) := by
  unfold law
  infer_instance

def evolve (es : List (V × V)) (u : Draw es) : State V :=
  applyGateList (zipGates es u.2) (productInput u.1)

theorem product_normalized (A : V → Gate Qubit) : normSqState (productInput A) = 1 := by
  rw [← innerState_self_re,productInput,all_inner,innerState_self_re,ketZero_normSq]

theorem continuous_evolve (es : List (V × V)) : Continuous (evolve es) := by
  suffices ∀ (ks : List (Fin es.length)) x, Continuous (fun u : Draw es =>
      applyGateList (ks.map fun k => ((es.get k).1,(es.get k).2,u.2 k)) (productInput u.1) x)
    from continuous_pi (fun x => this _ x)
  intro ks
  induction ks using List.reverseRecOn with
  | nil => exact fun x => (continuous_apply x).comp (continuous_productInput.comp continuous_fst)
  | append_singleton ks k ih =>
    intro x
    simp only [List.map_append,List.map_singleton,applyGateList,List.foldl_append,
      List.foldl_cons,List.foldl_nil,Prod.mk.eta]
    exact continuous_applyGate _ ((continuous_apply k).comp continuous_snd) ih x

theorem integrable_mixed (es : List (V × V)) (p q : Word V) :
    Integrable (fun u => moment (evolve es u) p * moment (evolve es u) q) (law es) := by
  have hc := ((continuous_moment p).mul (continuous_moment q)).comp (continuous_evolve es)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem diagonal (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (p : Word V) :
    (∫ u, moment (evolve es u) p * moment (evolve es u) p ∂law es) = expand (coeffs es) p := by
  let ψ := fun A : V → Gate Qubit => Paper.AllToAll.pure (productInput A)
  let z := fun _ : Unit => (1:ℝ)
  let F := heisAvg (inputHaar V) ψ z es
  have hn (A) : ∑ x, ∑ a, ‖ψ A x a‖^2 = 1 := by
    simp only [Fintype.sum_unique,ψ,Paper.AllToAll.pure]
    exact product_normalized A
  have h (k) (hk : k < es.length) :
      F k = pauliUpdate (F (k+1)) (es.get ⟨es.length-1-k, by omega⟩) := by
    have ht := heisAvg_haarPass (inputHaar V) ψ hn
      (fun x _ => ((continuous_apply x).comp continuous_productInput).measurable) z
      (by intro a; simp [z]) es hp k hk
    exact funext (haar_transport ht)
  have hend : F es.length = expand (seed univ) := by
    funext q
    unfold F
    rw [heisAvg_end]
    exact input_square q
  rw [law,integral_prod _ (integrable_mixed es p p)]
  simp only [← sq]
  change F 0 p = _
  rw [transport_list es F h,hend,run_expand es hp]
  rfl

theorem local_single (v : V) (a : PLabel) (ψ : State V) :
    applyAllSingles (localPauli v a) ψ = applySingle v (pauliGate a) ψ := by
  suffices ∀ l : List V, l.Nodup → ∀ φ : State V,
      applySingleList l (localPauli v a) φ = if v ∈ l then applySingle v (pauliGate a) φ else φ by
    simpa [applyAllSingles] using this _ (nodup_toList (univ : Finset V)) ψ
  intro l
  induction l with
  | nil => simp [applySingleList]
  | cons x l ih =>
    intro hn φ
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    change applySingleList l _ (applySingle x (localPauli v a x) φ) = _
    rw [ih hn]
    by_cases he : x = v
    · subst x
      simp [localPauli,hx]
    simp [localPauli,he,Ne.symm he,applySingle_one]


variable {ι : Type}

private def runAt (e : ι → V × V) (ks : List ι) (W : V → Gate Qubit) (U : ι → Gate EdgeSpace) :=
  applyGateList (ks.map fun k => ((e k).1,(e k).2,U k)) (productInput W)

private theorem runAt_snoc (e : ι → V × V) (ks : List ι) (k : ι)
    (W : V → Gate Qubit) (U : ι → Gate EdgeSpace) :
    runAt e (ks ++ [k]) W U = applyGate (e k) (U k) (runAt e ks W U) := by
  simp [runAt,applyGateList,List.foldl_append]

private theorem runAt_congr (e : ι → V × V) (ks : List ι) (W : V → Gate Qubit)
    (U B : ι → Gate EdgeSpace) (hB : ∀ k ∈ ks, B k = 1) :
    runAt e ks W (B * U) = runAt e ks W U := by
  unfold runAt
  refine congrArg (fun l => applyGateList l (productInput W)) ?_
  apply List.map_congr_left
  intro k hk
  rw [Pi.mul_apply,hB k hk,one_mul]

private theorem runAt_single [DecidableEq ι] (e : ι → V × V) (hp : ∀ k, (e k).1 ≠ (e k).2)
    (ks : List ι) (hn : ks.Nodup) (v : V) (a : PLabel) :
    ∃ (A : V → Gate Qubit) (B : ι → Gate EdgeSpace), (∀ k ∉ ks, B k = 1) ∧
      ∀ W U, runAt e ks (A * W) (B * U) =
        applySingle v (pauliGate a) (runAt e ks W U) := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨localPauli v a,1,fun _ _ => rfl,fun W U => ?_⟩
    change productInput _ = applySingle v (pauliGate a) (productInput W)
    rw [← local_single,productInput,productInput,all_compose]
  | append_singleton ks k ih =>
    obtain ⟨hks,_,hd⟩ := List.nodup_append.mp hn
    have hk : k ∉ ks := fun h => hd h List.mem_cons_self
    by_cases ht : v = (e k).1 ∨ v = (e k).2
    · let D := if v = (e k).1 then liftLeft (pauliGate a) else liftRight (pauliGate a)
      let B : ι → Gate EdgeSpace := fun j => if j = k then D else 1
      refine ⟨1,B,fun j hj => if_neg (fun he => hj (by simp [he])),fun W U => ?_⟩
      have hB : ∀ j ∈ ks, B j = 1 := fun j hj => if_neg fun h : j = k => hk (h ▸ hj)
      rw [one_mul,runAt_snoc,runAt_snoc,runAt_congr _ _ _ _ B hB,Pi.mul_apply,
        show B k = D from if_pos rfl]
      unfold D
      split
      · rename_i he
        rw [he,applySingle_absorb_left (hp k)]
      · rename_i he
        rw [ht.resolve_left he,applySingle_absorb_right (hp k)]
    obtain ⟨A,B,hB,h⟩ := ih hks
    refine ⟨A,B,fun j hj => hB j (fun he => hj (List.mem_append_left _ he)),fun W U => ?_⟩
    rw [runAt_snoc,runAt_snoc,h,Pi.mul_apply,hB k hk,one_mul,
      applySingle_applyGate_comm (not_or.mp ht).1 (not_or.mp ht).2]

theorem rotate (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (v : V) (a : PLabel) :
    ∃ A : Draw es, ∀ u, evolve es (A * u) = applyAllSingles (localPauli v a) (evolve es u) := by
  obtain ⟨A,B,_,h⟩ := runAt_single es.get (fun k => hp _ (List.get_mem _ k))
    _ (List.nodup_finRange _) v a
  refine ⟨(A,B),fun u => ?_⟩
  rw [local_single]
  exact h u.1 u.2

omit [DecidableEq V] in
theorem preserving (es : List (V × V)) (A : Draw es) :
    MeasurePreserving (MeasurableEquiv.mulLeft A) (law es) (law es) := by
  have h₁ : MeasurePreserving (MeasurableEquiv.mulLeft A.1) (inputHaar V) (inputHaar V) :=
    measurePreserving_pi (fun _ => haarU2) (fun _ => haarU2)
      (fun i => measurePreserving_mul_left haarU2 (A.1 i))
  exact h₁.prod (measurePreserving_circuitHaar_leftMul A.2)

theorem mixed (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (p q : Word V) :
    (∫ u, moment (evolve es u) p * moment (evolve es u) q ∂law es) =
      if p = q then expand (coeffs es) p else 0 := by
  split
  · rename_i he
    subst q
    exact diagonal es hp p
  rename_i hn
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  obtain ⟨a,ha⟩ := opposite_sign hv
  obtain ⟨A,hA⟩ := rotate es hp v a
  have h := (preserving es A).integral_comp'
    (fun u => moment (evolve es u) p * moment (evolve es u) q)
  have he (u : Draw es) : evolve es (MeasurableEquiv.mulLeft A u) =
      applyAllSingles (localPauli v a) (evolve es u) := hA u
  simp only [he,moment_local] at h
  simp_rw [mul_mul_mul_comm (commSign a (p v)) _ (commSign a (q v)),ha] at h
  rw [integral_const_mul] at h
  linarith

theorem product_density (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2)
    (u v : TwoStrings V) :
    (∫ ω, tensorEntry (density (evolve es ω)) u v ∂law es) =
      (1/4 : ℂ)^Fintype.card V * ∑ H, (coeffs es H : ℂ) * partialSwap H u v :=
  density_of_mixed _ _ (integrable_mixed es) (mixed es hp) _ _

end
end Paper.DepthProof.Auxiliary
