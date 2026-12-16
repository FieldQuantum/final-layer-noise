import FinalLayer.PauliPaths

/-! A single localized gate, followed by iteration on a finite register.
The gate list is in Heisenberg order. A matching may be serialized. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


open scoped Kronecker

variable {V : Type} [DecidableEq V]

def writePair (p : Word V) (e : V × V) (a : PairLabel) : Word V :=
  fun x => if x = e.1 then a.1 else if x = e.2 then a.2 else p x

theorem read_write (p : Word V) (e : V × V) (he : e.1 ≠ e.2) (a : PairLabel) :
    readPair (writePair p e a) e = a := by
  simp [readPair,writePair,he.symm]

theorem outside_fixed (p : Word V) (e : V × V) (a : PairLabel) :
    ∀ x, idleWire {e} x → p x = writePair p e a x := by
  intro x h
  obtain ⟨hx,hy⟩ := h e (mem_singleton_self e)
  simp [writePair,hx,hy]

theorem write_read (p q : Word V) (e : V × V)
    (h : ∀ x, idleWire {e} x → p x = q x) :
    writePair p e (readPair q e) = q := by
  funext x
  by_cases hx : x = e.1
  · simp [writePair,readPair,hx]
  by_cases hy : x = e.2
  · simp [writePair,readPair,hx,hy,show e.2 ≠ e.1 by rwa [hy] at hx]
  rw [writePair,if_neg hx,if_neg hy]
  exact h x (by simp [idleWire,hx,hy])

variable [Fintype V]

theorem lift_pair_kernel (p : Word V) (e : V × V) (he : e.1 ≠ e.2)
    (f : Word V → ℝ) :
    (∑ q, layerKernel {e} p q * f q) =
      ∑ a, pairKernel (readPair p e) a * f (writePair p e a) := by
  classical
  let T := univ.filter (fun q : Word V => ∀ x, idleWire {e} x → p x = q x)
  have hT : (∑ q, layerKernel {e} p q * f q) =
      ∑ q ∈ T, layerKernel {e} p q * f q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have hq' : ¬∀ x, idleWire {e} x → p x = q x := fun h => hn (mem_filter.mpr ⟨hq,h⟩)
    rw [layerKernel,if_neg hq',zero_mul]
  rw [hT]
  symm
  refine sum_bij (fun a _ => writePair p e a)
    (fun a _ => mem_filter.mpr ⟨mem_univ _,outside_fixed p e a⟩) ?_ ?_ ?_
  · intro a _ b _ hab
    apply_fun (fun q => readPair q e) at hab
    simpa only [read_write p e he] using hab
  · intro q hq
    exact ⟨readPair q e,mem_univ _,write_read p q e (mem_filter.mp hq).2⟩
  · intro a _
    rw [layerKernel,if_pos (outside_fixed p e a),prod_singleton,read_write p e he]

/-- All other registers and all other random variables are contracted
into a real additive test. Both equalities use that same test. -/
inductive HaarPass (E : Matching V) (f g : Word V → ℝ) : Prop
  | gate [MeasurableSpace (Gate EdgeSpace)] [MeasurableMul₂ (Gate EdgeSpace)]
      (μ : Measure (Gate EdgeSpace)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
      (e : V × V) (he : e.1 ≠ e.2) (single : E = {e})
      (F : Word V → MatrixTest EdgeSpace)
      (hi : ∀ p a, Integrable (probe (F p) (pauli2 a)) μ)
      (before : ∀ p, f p = ∫ U, probe (F p) (pauli2 (readPair p e)) U ∂μ)
      (after : ∀ p a, F p (pauli2 a ⊗ₖ pauli2 a) = g (writePair p e a)) :
      HaarPass E f g

theorem haar_transport {E : Matching V} {f g : Word V → ℝ} (h : HaarPass E f g)
    (p : Word V) : f p = ∑ q, layerKernel E p q * g q := by
  cases h with
  | gate μ e he hs F hi before after =>
    rw [hs,lift_pair_kernel p e he,before,kernel_haar (F p) (hi p)]
    exact sum_congr rfl (fun a _ => by rw [after])

theorem sweep_transport (E : ℕ → Matching V) (t : ℕ) (c : Word V → ℝ)
    (f : ℕ → Word V → ℝ) (pass : ∀ i < t, HaarPass (E i) (f i) (f (i+1))) :
    (∑ p, c p * f 0 p) = ∑ q, evolve E c t q * f t q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ih (fun i hi => pass i (by omega))]
    simp_rw [haar_transport (pass t (by omega)),Finset.mul_sum,evolve,Finset.sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]

end
end FinalLayer
