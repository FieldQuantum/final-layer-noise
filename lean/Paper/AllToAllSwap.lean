import FinalLayer.SwapFlow
import Paper.AllToAllLaw

/-! Evolution of the squared Pauli expectations in the swap basis. The
chronological list of edges is the same list that will be applied to state
vectors. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer
noncomputable section

section Serial
variable {V : Type} [DecidableEq V] [Fintype V]

def pauliUpdate (f : Word V → ℝ) (e : V × V) (p : Word V) : ℝ :=
  ∑ q, layerKernel {e} p q * f q

def pauliRun (es : List (V × V)) (f : Word V → ℝ) : Word V → ℝ :=
  es.foldl pauliUpdate f

def swapUpdate (a : Finset V → ℝ) (e : V × V) (T : Finset V) : ℝ :=
  ∑ S, a S * labelWeight e S T

def swapRun (es : List (V × V)) (a : Finset V → ℝ) : Finset V → ℝ :=
  es.foldl swapUpdate a

def coeffs (es : List (V × V)) : Finset V → ℝ := swapRun es (seed univ)

def expand (a : Finset V → ℝ) (p : Word V) : ℝ := ∑ H, a H * swapCoeff H p

def total (a : Finset V → ℝ) : ℝ := ∑ H, a H

theorem coeffs_append (es fs : List (V × V)) :
    coeffs (es ++ fs) = swapRun fs (coeffs es) := List.foldl_append

theorem swapUpdate_test (a : Finset V → ℝ) (e : V × V) (f : Finset V → ℝ) :
    ∑ T, swapUpdate a e T * f T = ∑ S, a S * moveSwap e f S := by
  simp only [swapUpdate, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,label_test]

theorem pauliUpdate_local (f : Word V → ℝ) {e : V × V} (he : e.1 ≠ e.2) (p : Word V) :
    pauliUpdate f e p = ∑ a, pairKernel (readPair p e) a * f (writePair p e a) :=
  lift_pair_kernel _ _ he _

theorem pauliUpdate_identity (f : Word V → ℝ) {e : V × V} (he : e.1 ≠ e.2) :
    pauliUpdate f e 0 = f 0 := by
  rw [pauliUpdate_local f he]
  have h0 : writePair (0 : Word V) e 0 = 0 := by
    funext i
    simp [writePair]
  simp [readPair,pairKernel,ite_mul,h0]

theorem pauliRun_identity (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2)
    (f : Word V → ℝ) : pauliRun es f 0 = f 0 := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    change pauliRun es (pauliUpdate f e) 0 = _
    rw [ih (fun i hi => hp i (List.mem_cons_of_mem _ hi)),pauliUpdate_identity f (hp e (by simp))]

theorem update_expand (a : Finset V → ℝ) {e : V × V} (he : e.1 ≠ e.2) :
    pauliUpdate (expand a) e = expand (swapUpdate a e) := by
  funext q
  unfold pauliUpdate expand
  rw [swapUpdate_test a e (fun H => swapCoeff H q)]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  rw [← intertwine H e he q, mul_sum]
  exact sum_congr rfl fun p _ => by rw [layer_symm]; ring

theorem run_expand (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) (a : Finset V → ℝ) :
    pauliRun es (expand a) = expand (swapRun es a) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    change pauliRun es (pauliUpdate _ e) = expand (swapRun es (swapUpdate a e))
    rw [update_expand a (hp e (by simp))]
    exact ih (fun i hi => hp i (List.mem_cons_of_mem _ hi)) _

theorem coeffs_expand (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) :
    pauliRun es (relaxed univ) = expand (coeffs es) := by
  rw [show relaxed (univ : Finset V) = expand (seed univ) from funext (relaxed_expansion _)]
  exact run_expand es hp _

/-- The identity Pauli is fixed by every gate. It gives the trace constraint. -/
theorem coeffs_trace (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2) :
    (∑ H, coeffs es H * (1/2 : ℝ)^H.card) = 1 := by
  have h := pauliRun_identity es hp (relaxed univ)
  rw [coeffs_expand es hp] at h
  simpa [expand, swapCoeff, relaxed, relaxedSite] using h

theorem seed_univ (H : Finset V) :
    seed univ H = (2/3 : ℝ) ^ Fintype.card V := by simp [seed_value]

theorem total_initial (V : Type) [DecidableEq V] [Fintype V] :
    total (coeffs ([] : List (V × V))) = (4/3 : ℝ)^Fintype.card V := by
  change (∑ H : Finset V, seed univ H) = _
  simp only [seed_univ, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num


theorem coeffs_nonneg (es : List (V × V)) (H : Finset V) : 0 ≤ coeffs es H := by
  induction es using List.reverseRecOn generalizing H with
  | nil =>
    change 0 ≤ seed univ H
    rw [seed_univ]
    positivity
  | append_singleton es e ih =>
    rw [coeffs_append]
    change 0 ≤ ∑ S, coeffs es S * labelWeight e S H
    refine sum_nonneg fun S _ => mul_nonneg (ih S) ?_
    simp only [labelWeight,moveSwap]
    split_ifs <;> norm_num

theorem sum_compl (f : Finset V → ℝ) : (∑ S, f Sᶜ) = ∑ S, f S := by
  have hc : Function.Involutive (fun S : Finset V => Sᶜ) := fun _ => compl_compl _
  exact Fintype.sum_bijective _ hc.bijective _ _ fun _ => rfl

theorem label_compl (e : V × V) (S T : Finset V) :
    labelWeight e Sᶜ Tᶜ = labelWeight e S T := by
  have h₁ : clearEdge e Sᶜ = (fillEdge e S)ᶜ := by
    ext i
    simp only [clearEdge,fillEdge,mem_erase,mem_compl,mem_insert]
    tauto
  have h₂ : fillEdge e Sᶜ = (clearEdge e S)ᶜ := by
    ext i
    simp only [clearEdge,fillEdge,mem_erase,mem_compl,mem_insert]
    tauto
  have hc {A B : Finset V} : Aᶜ = Bᶜ ↔ A = B := by
    constructor
    · intro h
      simpa using congrArg (fun U : Finset V => Uᶜ) h
    · rintro rfl
      rfl
  simp only [labelWeight,moveSwap,h₁,h₂,hc,mem_compl,not_iff_not]
  rw [add_comm]

theorem coeffs_compl (es : List (V × V)) (H : Finset V) :
    coeffs es Hᶜ = coeffs es H := by
  induction es using List.reverseRecOn generalizing H with
  | nil =>
    change seed univ Hᶜ = seed univ H
    rw [seed_univ,seed_univ]
  | append_singleton es e ih =>
    rw [coeffs_append]
    change (∑ S, coeffs es S * labelWeight e S Hᶜ) = ∑ S, coeffs es S * labelWeight e S H
    rw [← sum_compl (fun S => coeffs es S * labelWeight e S Hᶜ)]
    simp_rw [ih,label_compl]

end Serial


section Parallel
variable {V : Type} [LinearOrder V]
variable {W : Finset V} {e : V × V} {es : List (V × V)}

theorem perfect_tail (h : Perfect W (e :: es).toFinset) (hd : (e :: es).Nodup) :
    Perfect (rest W e.1 e.2) es.toFinset := by
  have ha : e ∉ es.toFinset := by simpa using (List.nodup_cons.mp hd).1
  rw [List.toFinset_cons] at h
  have ht := h.remove (mem_insert_self e es.toFinset)
  rwa [erase_insert ha] at ht

theorem multiplier_agree {M : Finset (V × V)} (h : Perfect W M) (A B : Finset V)
    (hab : ∀ x ∈ W, x ∈ A ↔ x ∈ B) : multiplier A M = multiplier B M := by
  apply prod_congr rfl
  intro f hf
  obtain ⟨_,hx,hy⟩ := h.proper _ hf
  simp only [edgeFactor,hab f.1 hx,hab f.2 hy]

theorem move_multiplier {M : Finset (V × V)}
    (h : Perfect (rest W e.1 e.2) M) (he : e ∉ M) (H : Finset V) :
    moveSwap e (fun S => multiplier S M) H = multiplier H (insert e M) := by
  have h₁ : multiplier (clearEdge e H) M = multiplier H M := by
    apply multiplier_agree h
    intro x hx
    obtain ⟨_,hx,hy⟩ := mem_rest.mp hx
    simp [clearEdge,hx,hy]
  have h₂ : multiplier (fillEdge e H) M = multiplier H M := by
    apply multiplier_agree h
    intro x hx
    obtain ⟨_,hx,hy⟩ := mem_rest.mp hx
    simp [fillEdge,hx,hy]
  rw [show multiplier H (insert e M) = edgeFactor H e * multiplier H M from prod_insert he]
  simp only [moveSwap,h₁,h₂,edgeFactor]
  split <;> ring

variable [Fintype V]

/-- A disjoint matching multiplies the total descendant mass by exactly 4/5
per bichromatic edge, even if the serialization is changed. -/
theorem mass_matching (h : Perfect W es.toFinset) (hd : es.Nodup) (a : Finset V → ℝ) :
    total (swapRun es a) = ∑ H, a H * multiplier H es.toFinset := by
  induction es generalizing W a with
  | nil => simp [swapRun,total,multiplier]
  | cons e es ih =>
    have htail := perfect_tail h hd
    have ha : e ∉ es.toFinset := by simpa using (List.nodup_cons.mp hd).1
    change total (swapRun es (swapUpdate a e)) = _
    rw [ih htail (List.nodup_cons.mp hd).2, swapUpdate_test a e
      (fun H => multiplier H es.toFinset), List.toFinset_cons]
    exact sum_congr rfl fun H _ => by rw [move_multiplier htail ha]

theorem mass_one_layer (es : List (V × V)) (M : Layer V) :
    total (coeffs (es ++ M.val.toList)) = ∑ H, coeffs es H * multiplier H M.val := by
  rw [coeffs_append]
  have hp : Perfect univ M.val.toList.toFinset := by
    rw [toList_toFinset]; exact layer_perfect M
  rw [mass_matching hp (nodup_toList _),toList_toFinset]

end Parallel
end
end Paper.AllToAll
