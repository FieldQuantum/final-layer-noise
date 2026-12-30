import Paper.ReviewSlideFamily

/-!
# Local Pauli words and the exact product of independent twirl kernels
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section


namespace Words
variable {V : Type} {r : ℕ} (tag : V → Fin r)

abbrev Part (i : Fin r) := {p : Word V // ∀ x, tag x ≠ i → p x = 0}

def splitWord (p : Word V) (i : Fin r) : Part tag i :=
  ⟨fun x => if tag x = i then p x else 0,fun _ h => if_neg h⟩

def joinWord (p : ∀ i, Part tag i) : Word V := fun x => (p (tag x)).val x

theorem join_split (p : Word V) : joinWord tag (splitWord tag p) = p := by
  ext x
  simp [joinWord,splitWord]

theorem split_join (p : ∀ i, Part tag i) : splitWord tag (joinWord tag p) = p := by
  funext i
  apply Subtype.ext
  funext x
  by_cases h : tag x = i
  · subst i
    simp [splitWord,joinWord]
  simp [splitWord,h,(p i).property x h]

def equivalence : Word V ≃ (∀ i, Part tag i) :=
  ⟨splitWord tag,joinWord tag,join_split tag,split_join tag⟩

variable [DecidableEq V]

def kernel (e : V × V) (i : Fin r) (p q : Part tag i) : ℝ :=
  if i = tag e.1 then layerKernel {e} p.val q.val else if p = q then 1 else 0

omit [DecidableEq V] in
theorem split_kernel (e : V × V) (he : tag e.1 = tag e.2) (p q : Word V) :
    layerKernel {e} p q =
      ∏ i, kernel tag e i (splitWord tag p i) (splitWord tag q i) := by
  by_cases h : ∀ x, idleWire {e} x → p x = q x
  · have hp (i : Fin r) (x : V) (hx : idleWire {e} x) :
        (splitWord tag p i).val x = (splitWord tag q i).val x := by
      simp only [splitWord,h x hx]
    have heq (i : Fin r) (hi : i ≠ tag e.1) : splitWord tag p i = splitWord tag q i := by
      apply Subtype.ext
      funext x
      by_cases htag : tag x = i
      · have hx : idleWire {e} x := by
          intro b hb
          rw [mem_singleton.mp hb]
          exact ⟨fun h => hi (htag.symm.trans (congrArg tag h)),
            fun h => hi ((htag.symm.trans (congrArg tag h)).trans he.symm)⟩
        exact hp i x hx
      simp [splitWord,htag]
    rw [prod_eq_single_of_mem (tag e.1) (mem_univ _)]
    · rw [kernel,if_pos rfl,layerKernel,if_pos h,layerKernel,if_pos (hp _),prod_singleton,
        prod_singleton]
      simp [readPair,splitWord,he]
    intro i _ hi
    simp [kernel,hi,heq i hi]
  push_neg at h
  obtain ⟨x,hx,hneq⟩ := h
  have h' : ¬∀ y, idleWire {e} y → p y = q y := fun k => hneq (k x hx)
  have hneq' : (splitWord tag p (tag x)).val x ≠ (splitWord tag q (tag x)).val x := by
    simpa [splitWord] using hneq
  rw [layerKernel,if_neg h']
  symm
  refine prod_eq_zero (mem_univ (tag x)) ?_
  unfold kernel
  split_ifs with hi hs
  · rw [layerKernel,if_neg (fun k => hneq' (k x hx))]
  · exact (hneq' (congrArg (fun a => a.val x) hs)).elim
  rfl

variable [Fintype V]

def coeff (c : ∀ i, Part tag i → ℝ) (e : ℕ → V × V) : ℕ → ∀ i, Part tag i → ℝ
  | 0 => c
  | t+1 => fun i q => ∑ p, coeff c e t i p * kernel tag (e t) i p q

theorem split_evolve (C : Word V → ℝ) (c : ∀ i, Part tag i → ℝ)
    (hc : ∀ p, C p = ∏ i, c i (splitWord tag p i))
    (e : ℕ → V × V) (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2) (q : Word V) :
    evolve (fun j => {e j}) C t q = ∏ i, coeff tag c e t i (splitWord tag q i) := by
  induction t generalizing q with
  | zero => exact hc q
  | succ t ih =>
    simp only [evolve,coeff]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (equivalence tag) _ _ ?_
    intro p
    rw [ih (fun j hj => inside j (by omega)),split_kernel tag (e t) (inside t (by omega)) p q,
      ←prod_mul_distrib]
    rfl

theorem allowed (U : Finset V) (p : Word V) :
    relaxed U p = ∏ i, relaxed U (splitWord tag p i).val := by
  unfold relaxed
  rw [prod_comm]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_eq_single_of_mem (tag x) (mem_univ _)]
  · simp [splitWord]
  exact fun i _ hi => by simp [splitWord,hi.symm,relaxedSite]

omit [DecidableEq V] in
theorem support (p : Word V) (i : Fin r) :
    wordSupport (splitWord tag p i).val = (sectionOf tag (wordSupport p) i).val := by
  ext x
  by_cases h : tag x = i <;> simp [wordSupport,splitWord,sectionOf,h]

theorem split_swap (S : Finset V) (q : Word V) :
    swapCoeff S q = ∏ i, swapCoeff (sectionOf tag S i).val (splitWord tag q i).val := by
  have h : (∀ x, q x ≠ 0 → x ∈ S) ↔ (∀ i, ∀ x, (splitWord tag q i).val x ≠ 0 →
      x ∈ (sectionOf tag S i).val) := by
    constructor
    · intro h i x hx
      by_cases hi : tag x = i
      · exact mem_filter.mpr ⟨h x (by simpa [splitWord,hi] using hx),hi⟩
      simp [splitWord,hi] at hx
    intro h x hx
    exact (mem_filter.mp (h (tag x) x (by simpa [splitWord] using hx))).1
  unfold swapCoeff
  rw [Fintype.prod_ite_zero]
  split_ifs <;> try tauto
  rw [prod_pow_eq_pow_sum]
  simp only [sectionOf]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

end Words

end
end Paper.ReviewSlide
