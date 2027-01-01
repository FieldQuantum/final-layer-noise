import Paper.DepthProofMoment
import Paper.DepthProofAuxiliary

/-!
# Product-input Haar evolution at every contour slice

Each register is the actual set of active sites. Future fresh wires can
be prepared early because the preceding edge list acts trivially on
them. The positive scalar law is represented by an averaged density
matrix of two copies of the same input and the same gate realization.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset MeasureTheory Paper.SwapScheduleConcrete Paper.AllToAll
open Paper.ShellCut Paper.Circuit
open scoped Classical
noncomputable section

namespace Moment

variable {V : Labels}

def project (e : ↥V × ↥V) : Edge := (e.1.val,e.2.val)

def sites (H : Finset ↥V) : Labels := H.image Subtype.val

theorem sites_subset (H : Finset ↥V) : sites H ⊆ V := by
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact p.property

theorem localize (es : List Edge) (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∃ ks : List (↥V × ↥V), ks.map project = es ∧ ∀ e ∈ ks, e.1 ≠ e.2 := by
  induction es with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons e es ih =>
    obtain ⟨hx,hy,hn⟩ := he e List.mem_cons_self
    obtain ⟨ks,hk,hp⟩ := ih (fun i hi => he i (List.mem_cons_of_mem _ hi))
    refine ⟨(⟨e.1,hx⟩,⟨e.2,hy⟩)::ks,by rw [List.map_cons,hk]; rfl,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact fun h => hn (congrArg Subtype.val h)
    exact hp i hi

theorem project_step (e : ↥V × ↥V) (f : TestFn) (S : Finset ↥V) :
    moveSwap e (fun H => f (sites H)) S = gateStep (project e) f (sites S) := by
  have h (x : ↥V) : x.val ∈ sites S ↔ x ∈ S := by simp [sites,Subtype.val_injective.eq_iff]
  have hw : sites (clearEdge e S) = white (project e) (sites S) := by
    simp only [sites,clearEdge,white,project,Finset.image_erase Subtype.val_injective]
  have hb : sites (fillEdge e S) = black (project e) (sites S) := by
    simp [sites,fillEdge,black,project]
  simp only [moveSwap,gateStep,hw,hb,project,h]

theorem project_eval (ks : List (↥V × ↥V)) (a : Finset ↥V → ℝ) (f : TestFn) :
    ∑ H, swapRun ks a H * f (sites H) =
      ∑ H, a H * evalList (ks.map project) f (sites H) := by
  induction ks generalizing a with
  | nil => rfl
  | cons e ks ih =>
    change (∑ H, swapRun ks (swapUpdate a e) H * f (sites H)) = _
    rw [ih,swapUpdate_test a e (fun H => evalList _ f (sites H))]
    simp only [List.map_cons,evalList,project_step]

theorem project_initial (f : TestFn) :
    ∑ H : Finset ↥V, seed univ H * f (sites H) = grow V.toList f ∅ := by
  rw [grow_toList_eq_sum]
  refine sum_bij' (fun H _ => sites H) (fun S _ => wires V S)
    (fun H _ => mem_powerset.mpr (sites_subset H)) (fun _ _ => mem_univ _)
    (fun H _ => wires_image V H) (fun _ hS => image_wires (mem_powerset.mp hS)) ?_
  intro H _
  rw [seed_univ,Fintype.card_coe]

theorem project_law (ks : List (↥V × ↥V)) (f : TestFn) :
    ∑ H, coeffs ks H * f (sites H) =
      grow V.toList (evalList (ks.map project) f) ∅ := by
  rw [coeffs,project_eval,project_initial]

theorem coefficients_eq {a : Labels → ℝ} (ks : List (↥V × ↥V))
    (h : ∀ f, grow V.toList (evalList (ks.map project) f) ∅ =
      ∑ S ∈ V.powerset, a S * f S) (H : Finset ↥V) : coeffs ks H = a (sites H) := by
  have hinj : Function.Injective (sites (V := V)) := fun A B he => by
    rw [← wires_image V A,← wires_image V B]
    exact congrArg (wires V) he
  have he := (project_law ks (atom (sites H))).trans (h _)
  simpa [atom,mul_ite,hinj.eq_iff,mem_powerset.mpr (sites_subset H)] using he

def withUnit (u : TwoStrings ↥V) : Double V := ((u.1,()),(u.2,()))

theorem basis_entry (H : Finset ↥V) (u v : TwoStrings ↥V) :
    basis V (sites H) (withUnit u) (withUnit v) = partialSwap H u v := by
  rw [basis,sites,wires_image,ShellCut.F_apply]
  simp [partialSwap,withUnit,jointExchange,exchangeSites,Prod.ext_iff]


/-- The independent wire rotations and the chronological Haar gate list
produce precisely the normalized matrix expansion in the contour proof. -/
theorem physical {a : Labels → ℝ} (ks : List (↥V × ↥V))
    (hp : ∀ e ∈ ks, e.1 ≠ e.2)
    (h : ∀ f, grow V.toList (evalList (ks.map project) f) ∅ =
      ∑ S ∈ V.powerset, a S * f S) (u v : TwoStrings ↥V) :
    (∫ ξ, tensorEntry (density (Auxiliary.evolve ks ξ)) u v ∂Auxiliary.law ks) =
      omega V a (withUnit u) (withUnit v) := by
  rw [Auxiliary.product_density ks hp,Fintype.card_coe,one_div,inv_pow,omega,
    Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  congr 1
  refine sum_bij' (fun H _ => sites H) (fun S _ => wires V S)
    (fun H _ => mem_powerset.mpr (sites_subset H)) (fun _ _ => mem_univ _)
    (fun H _ => wires_image V H) (fun _ hS => image_wires (mem_powerset.mp hS)) ?_
  intro H _
  rw [Matrix.smul_apply,smul_eq_mul,basis_entry,coefficients_eq ks h]

/-- Realization of the coefficient law by the stated independent
product inputs and by the two copies of the same evolved pure state. -/
def HaarMoment (V : Labels) (es : List Edge) (a : Labels → ℝ) : Prop :=
  ∃ ks : List (↥V × ↥V), ks.map project = es ∧ (∀ e ∈ ks, e.1 ≠ e.2) ∧
    ∀ u v : TwoStrings ↥V,
      (∫ ξ, tensorEntry (density (Auxiliary.evolve ks ξ)) u v ∂Auxiliary.law ks) =
        omega V a (withUnit u) (withUnit v)

theorem realize {es : List Edge} {a : Labels → ℝ}
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (h : ∀ f, grow V.toList (evalList es f) ∅ = ∑ S ∈ V.powerset, a S * f S) :
    HaarMoment V es a := by
  obtain ⟨ks,hk,hp⟩ := localize es he
  exact ⟨ks,hk,hp,physical ks hp (by rw [hk]; exact h)⟩

end Moment

open Moment

variable {σ : ℕ → Fin 4} {W : ℕ → Labels} {L : Layers} {n i : ℕ}

theorem Front.haar_purity (h : Front σ W L n) (hi : i ≤ n+1) :
    let V := W i
    ∃ a : Labels → ℝ, (∀ S ∈ V.powerset, 0 ≤ a S) ∧
      HaarMoment V (through L (i+1)) a ∧
      ∀ Y ⊆ V, (omega V a * basis V Y).trace =
        ((∑ S ∈ V.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card : ℝ) : ℂ) ∧
        (omega V a * basis V Y).trace.re ≤ 1 := by
  obtain ⟨a,ha,hf,hY⟩ := h.operator_purity hi
  exact ⟨a,ha,realize (h.proper hi) hf,hY⟩

theorem Front.haar_split (h : Front σ W L n) {U : Labels} (hU : U ⊆ W (n+1)) :
    let V := W (n+1)
    let Z := ∑ S ∈ V.powerset, flowList V (through L (n+2)).reverse (seedPts V U) S
    ∃ a : Labels → ℝ, (∀ S ∈ V.powerset, 0 ≤ a S) ∧
      HaarMoment V (through L (n+2)) a ∧
      (omega V a * O (wires V U)).trace = (Z:ℂ) ∧ Z ≤ ∑ S ∈ V.powerset, a S := by
  obtain ⟨a,ha,hf,hZ⟩ := h.operator_split hU
  exact ⟨a,ha,realize (h.proper le_rfl) hf,hZ⟩

end
end Paper.DepthProof
