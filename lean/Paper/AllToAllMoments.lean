import Paper.AllToAllTwirl
import Paper.CircuitDisintegration

/-! Expected Pauli squares on the actual quantum circuit. The expectation for a
fixed chronological edge list is an integral over independent Haar gates. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer MeasureTheory
open Paper.HaarMeasure Paper.Circuit Paper.CircuitDisintegration
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Independent gates in chronological occurrence order. -/
abbrev GateTable (es : List (V × V)) := Fin es.length → Gate EdgeSpace

/-- Apply the list of physical gates to the all-zero basis state. -/
def state (es : List (V × V)) (U : GateTable es) : State V :=
  applyGateList (zipGates es U) (ketZero V)

theorem state_norm (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (U : GateTable es) :
    normSqState (state es U) = 1 := by
  unfold state
  rw [applyGateList_normSq,ketZero_normSq]
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact hp _ (List.get_mem es k)

theorem continuous_state (es : List (V × V)) (x : Config V) :
    Continuous (fun U : GateTable es => state es U x) := by
  suffices ∀ ks : List (Fin es.length), ∀ x : Config V,
      Continuous (fun U : GateTable es => applyGateList
        (ks.map fun k => ((es.get k).1,(es.get k).2,U k)) (ketZero V) x) from
    this (List.finRange _) x
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro x; exact continuous_const
  | append_singleton ks k ih =>
    intro x
    simp only [List.map_append,List.map_singleton,applyGateList,List.foldl_append,
      List.foldl_cons,List.foldl_nil,Prod.mk.eta]
    exact continuous_applyGate _ (continuous_apply k) ih x

theorem continuous_born (es : List (V × V)) (x : V → Bool) :
    Continuous (fun U : GateTable es => bornProb (state es U) x) :=
  (continuous_state _ _).norm.pow 2

/-- Auxiliary register of dimension one for the general two-copy contraction. -/
def pure (ψ : State V) (x : Config V) (_a : Unit) := ψ x

def pauliSquare (ψ : State V) (p : Word V) : ℝ :=
  (form (reduced (pure ψ) (fun _ => 1)) p).re ^ 2

theorem pauliSquare_zero (p : Word V) :
    pauliSquare (ketZero V) p = productOn univ zeroSite p := by
  have hdiag (a : PLabel) : pauli a 0 0 = (zeroSite a : ℂ) := by
    fin_cases a <;> norm_num [pauli,zeroSite,show (1:PLabel) ≠ 3 by decide,
      show (⟨2,by decide⟩:PLabel) ≠ 3 by decide,
      show (⟨3,by decide⟩:PLabel) = 3 by decide]
    rfl
  have he : form (reduced (pure (ketZero V)) (fun _ => 1)) p =
      (productOn univ zeroSite p : ℂ) := by
    unfold form
    rw [sum_eq_single (fun _ => (0:Qubit))]
    · rw [sum_eq_single (fun _ => (0:Qubit))]
      · simp only [reduced,Matrix.of_apply,Fintype.sum_unique,pure,ketZero,if_true,
          star_one,Complex.ofReal_one,one_mul,stringEntry,hdiag,productOn,Complex.ofReal_prod]
      · intro y _ hy
        simp [reduced,pure,ketZero,hy]
      · exact fun h => (h (mem_univ _)).elim
    · intro x _ hx
      simp [reduced,pure,ketZero,hx]
    · exact fun h => (h (mem_univ _)).elim
  rw [pauliSquare,he,Complex.ofReal_re,productOn,← prod_pow]
  exact prod_congr rfl fun i _ => by unfold zeroSite; split <;> norm_num

private theorem z_entry (A : Finset V) (x y : Config V) :
    stringEntry (wordZ A) x y =
      if x = y then ((∏ v ∈ A, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := by
  by_cases hxy : x = y
  · subst y
    rw [if_pos rfl]
    have hd (v : V) (q : Qubit) : pauli (wordZ A v) q q =
        if v ∈ A then ((if q = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 1 := by
      by_cases hv : v ∈ A <;> fin_cases q <;> simp [wordZ,hv,pauli]
    simp only [stringEntry,hd]
    rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one,Complex.ofReal_prod]
  rw [if_neg hxy]
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hxy
  have h (i j : Qubit) (hne : i ≠ j) : pauli (wordZ A v) i j = 0 := by
    by_cases ha : v ∈ A <;> fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | simp [wordZ,ha,pauli]
  exact prod_eq_zero (mem_univ v) (h _ _ hv)

theorem pauliSquare_wordZ (ψ : State V) (A : Finset V) :
    pauliSquare ψ (wordZ A) = walsh (bornProb ψ) A ^ 2 := by
  have h : form (reduced (pure ψ) (fun _ => 1)) (wordZ A) = innerState ψ (applyZ A ψ) := by
    unfold form innerState
    apply sum_congr rfl
    intro x _
    simp only [z_entry,mul_ite,mul_zero,Fintype.sum_ite_eq,reduced,Matrix.of_apply,
      Fintype.sum_unique,pure,Complex.ofReal_one,mul_one,applyZ]
    ring
  rw [pauliSquare,h,walsh_bornProb_eq_expectZ]


/-- Reverse the order of the Heisenberg equations to obtain the chronological
fold on the vector of Pauli second moments. -/
theorem transport_list (es : List (V × V)) (F : ℕ → Word V → ℝ)
    (h : ∀ k, (hk : k < es.length) →
      F k = pauliUpdate (F (k+1)) (es.get ⟨es.length-1-k, by omega⟩)) :
    F 0 = pauliRun es (F es.length) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hb : F es.length = pauliUpdate (F (es.length+1)) e := by
      simpa only [List.length_cons,Nat.add_sub_cancel,Nat.sub_self,List.get_eq_getElem,
        List.getElem_cons_zero] using h es.length (by simp)
    have ht (k) (hk : k < es.length) :
        F k = pauliUpdate (F (k+1)) (es.get ⟨es.length-1-k, by omega⟩) := by
      have he := h k (by simp; omega)
      have hf : (e::es).length-1-k = (es.length-1-k)+1 := by simp; omega
      simpa only [List.get_eq_getElem,hf,List.getElem_cons_succ] using he
    rw [ih ht,hb]
    rfl

/-- Exact second moment at a Pauli word for any proper gate list. -/
theorem haar_pauli_square (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (p : Word V) :
    (∫ U : GateTable es, pauliSquare (state es U) p ∂circuitHaar (Fin es.length)) =
      pauliRun es (productOn univ zeroSite) p := by
  let μ := Measure.dirac ()
  let ψ := fun _ : Unit => pure (ketZero V)
  let z := fun _ : Unit => (1:ℝ)
  let F := heisAvg μ ψ z es
  have hn (i : Unit) : ∑ x, ∑ a, ‖ψ i x a‖^2 = 1 := by
    simp only [Fintype.sum_unique,ψ,pure]
    exact ketZero_normSq V
  have h (k) (hk : k < es.length) :
      F k = pauliUpdate (F (k+1)) (es.get ⟨es.length-1-k, by omega⟩) := by
    have ht := heisAvg_haarPass μ ψ hn (fun _ _ => measurable_const) z
      (by intro a; simp [z]) es hp k hk
    exact funext (haar_transport ht)
  have hend : F es.length = productOn univ zeroSite := by
    funext q
    unfold F
    rw [heisAvg_end]
    change (∫ _i : Unit, pauliSquare (ketZero V) q ∂μ) = _
    simp [pauliSquare_zero]
  have hstart : F 0 p = ∫ U : GateTable es, pauliSquare (state es U) p
      ∂circuitHaar (Fin es.length) := by
    change (∫ _i : Unit, (∫ U : GateTable es, pauliSquare (state es U) p
      ∂circuitHaar (Fin es.length)) ∂μ) = _
    simp
  rw [← hstart, transport_list es F h, hend]

end
end Paper.AllToAll
