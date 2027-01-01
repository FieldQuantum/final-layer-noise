import Paper.AllToAllEnsemble

/-! # Independent gate and matching draws in S8

A schedule uses exactly d times n/2 gates. Consequently one can draw the
entire U(4) Haar tape independently, even before choosing the matchings.
For continuous functions of the measured law this experiment has the same
expectations as the SU(4) schedule experiment.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open FinalLayer (Gate EdgeSpace)
open Finset MeasureTheory Paper.AllToAll Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

/-- Each perfect matching uses half as many gates as there are sites. -/
theorem card_layer (M : Layer V) : M.val.card = Fintype.card V / 2 := by
  let δ (x : V) (e : V × V) : ℕ := (if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0)
  have hx (x : V) : ∑ e ∈ M.val, δ x e = 1 := by
    have h := layer_perfect M
    obtain ⟨e,he,ht⟩ := h.covers x (mem_univ x)
    rw [sum_eq_single_of_mem e he]
    · have hn := (h.proper e he).1.ne
      rcases ht with rfl|rfl
      · simp [δ,hn]
      · simp [δ,hn.symm]
    · intro f hf hne
      have ha : ¬touches f x := fun htf => hne (h.unique x f e hf he htf ht)
      simp only [touches, not_or] at ha
      simp [δ,ha.1,ha.2]
  have he (e : V × V) : ∑ x : V, δ x e = 2 := by simp [δ,sum_add_distrib]
  have h : Fintype.card V = M.val.card * 2 := by
    calc
      _ = ∑ x : V, ∑ e ∈ M.val, δ x e := by simp [hx]
      _ = _ := by rw [sum_comm]; simp [he]
  omega

/-- Counting gate occurrences includes repeated uses of a pair at different times. -/
theorem length_edges (σ : Schedule V d) : (edges σ).length = d * (Fintype.card V / 2) := by
  induction d with
  | zero => simp [edges_zero]
  | succ d ih =>
    rw [edges_succ,List.length_append,length_toList,card_layer,ih,Nat.succ_mul,add_comm]

/-- The normalized counting law gives each layer an independent uniform draw. -/
theorem schedule_product (f : Fin d → Layer V → ℝ) :
    avg (fun σ : Schedule V d => ∏ i, f i (σ i)) = ∏ i, avg (f i) := by
  simp only [avg,Schedule,Fintype.card_fun,Fintype.card_fin,prod_mul_distrib,
    prod_const,card_univ,Nat.cast_pow,inv_pow]
  rw [Fintype.prod_sum f]

/-- Probability of each matching sequence, in terms of the perfect matching count. -/
theorem schedule_atom (h : Even (Fintype.card V)) (σ : Schedule V d) :
    avg (fun τ : Schedule V d => if τ = σ then 1 else 0) =
      ((pairingCount (Fintype.card V / 2) : ℝ)⁻¹) ^ d := by
  have hw : (univ : Finset V).card = 2 * (Fintype.card V / 2) := by
    rw [card_univ]
    obtain ⟨m,hm⟩ := h
    omega
  simp [avg,Schedule,Layer,Fintype.card_fun,card_pairings hw,inv_pow]

/-- Tape length is independent of the matching sequence. -/
abbrev TapeIndex (V : Type) [Fintype V] (d : ℕ) := Fin (d * (Fintype.card V / 2))

def assign (σ : Schedule V d) (U : TapeIndex V d → Gate EdgeSpace) : GateTable (edges σ) :=
  fun i => U (Fin.cast (length_edges σ) i)

/-- Choose uniform perfect matchings and independent Haar U(4) gates for zero input. -/
def haarMean (d : ℕ) (f : State V → ℝ) : ℝ :=
  avg fun σ : Schedule V d =>
    ∫ U, f (state (edges σ) (assign σ U)) ∂circuitHaar (TapeIndex V d)

theorem tape_integrable (σ : Schedule V d) {f : State V → ℝ} (hf : Continuous f) :
    Integrable (fun U => f (state (edges σ) (assign σ U))) (circuitHaar (TapeIndex V d)) := by
  have hc : Continuous (assign σ) := continuous_pi fun i => continuous_apply _
  exact (hf.comp ((continuous_pi (continuous_state _)).comp hc)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Equivalent sampling order with the tape drawn before the matching choices. -/
theorem tape_first (d : ℕ) {f : State V → ℝ} (hf : Continuous f) :
    haarMean d f = ∫ U, avg (fun σ : Schedule V d => f (state (edges σ) (assign σ U)))
      ∂circuitHaar (TapeIndex V d) := by
  simp only [haarMean,avg]
  rw [integral_const_mul,integral_finset_sum _ (fun σ _ => tape_integrable σ hf)]

private theorem reindex_tape {k l : ℕ} (h : k = l) (f : (Fin k → Gate EdgeSpace) → ℝ) :
    (∫ U, f (fun i => U (Fin.cast h i)) ∂circuitHaar (Fin l)) =
      ∫ U, f U ∂circuitHaar (Fin k) := by
  subst l
  rfl

/-- Equality for all continuous tests depending only on the Born law. No
phase invariance is imposed on the state vectors themselves. -/
theorem haarMean_eq (d : ℕ) {f : State V → ℝ} (hf : Continuous f)
    (hp : ∀ ψ φ, bornProb ψ = bornProb φ → f ψ = f φ) :
    haarMean d f = expectation d f := by
  apply avg_congr
  intro σ
  let es := edges σ
  let g (U : GateTable es) := f (state es U)
  have hc : Continuous g := hf.comp (continuous_pi (continuous_state es))
  have hi : Integrable g (circuitHaar (Fin es.length)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : ∀ W U, SamePhase W U → g W = g U := fun _ _ h => hp _ _ (born_phase es h)
  have h := (SpecialUnitary.transfer hi hg 1).2
  simp only [one_mul] at h
  exact (reindex_tape (length_edges σ) g).trans h.symm

end
end Paper.OperationalUniform
