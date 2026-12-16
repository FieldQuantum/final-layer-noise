import FinalLayer.Transfer

/-! Starting with no sites, add twirled pure qubits and apply two-site
gates in an arbitrary order. The coefficient cap is an invariant derived
from the dual action, with no purity premise. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


inductive Generated : Labels → SwapLaw → Prop
  | start : Generated ∅ (fun f => f ∅)
  | add {V μ} (h : Generated V μ) (x : Point) (hx : x ∉ V) :
      Generated (insert x V) (fun f => μ (newSite x f))
  | move {V μ} (h : Generated V μ) (e : Edge) (h₁ : e.1 ∈ V) (h₂ : e.2 ∈ V)
      (hne : e.1 ≠ e.2) : Generated V (fun f => μ (gateStep e f))

def represented (V : Labels) (μ : SwapLaw) :=
  ∃ a : Labels → ℝ, (∀ S ∈ V.powerset, 0 ≤ a S) ∧
    ∀ f, μ f = ∑ S ∈ V.powerset, a S * f S

def atom (Y : Labels) : TestFn := fun S => if S = Y then 1 else 0

theorem test_basis {W S : Labels} (hs : S ⊆ W) (f : TestFn) :
    ∑ Y ∈ W.powerset, atom Y S * f Y = f S := by
  simp [atom,ite_mul,hs]

variable {V W : Labels} {μ : SwapLaw}

theorem rep_next (h : represented V μ) (T : TestFn → TestFn)
    (pos : ∀ S Y, 0 ≤ T (atom Y) S)
    (expand : ∀ S ⊆ V, ∀ f, (∑ Y ∈ W.powerset, T (atom Y) S * f Y) = T f S) :
    represented W (fun f => μ (T f)) := by
  obtain ⟨a,hp,ha⟩ := h
  refine ⟨fun Y => ∑ S ∈ V.powerset, a S * T (atom Y) S,
    fun Y _ => sum_nonneg (fun S hs => mul_nonneg (hp _ hs) (pos _ _)),?_⟩
  intro f
  dsimp only
  rw [ha]
  simp only [Finset.sum_mul,mul_assoc]
  rw [sum_comm (s := W.powerset)]
  apply sum_congr rfl
  intro S hs
  rw [← Finset.mul_sum,expand S (mem_powerset.mp hs)]

theorem generated_rep (h : Generated V μ) : represented V μ := by
  induction h with
  | start => exact ⟨fun _ => 1,fun _ _ => by norm_num,fun f => by simp⟩
  | @add V μ _ x hx ih =>
    apply rep_next ih (newSite x)
    · intro S Y
      unfold newSite atom
      split_ifs <;> norm_num
    intro S hS f
    simp only [newSite,mul_assoc,add_mul,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [test_basis (hS.trans (subset_insert x V)), test_basis (insert_subset_insert x hS)]
  | @move V μ _ e h₁ h₂ hne ih =>
    apply rep_next ih (gateStep e)
    · intro S Y
      unfold gateStep atom
      split_ifs <;> norm_num
    intro S hS f
    have hw : white e S ⊆ V := (erase_subset _ _).trans ((erase_subset _ _).trans hS)
    have hb : black e S ⊆ V := insert_subset h₁ (insert_subset h₂ hS)
    by_cases he : e.1 ∈ S ↔ e.2 ∈ S
    · simp only [gateStep,if_pos he,test_basis hS]
    simp only [gateStep,if_neg he,mul_assoc,add_mul,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [test_basis hw,test_basis hb]

theorem gen_congr (h : Generated V μ) {f g : TestFn} (hh : ∀ S ⊆ V, f S = g S) :
    μ f = μ g := by
  obtain ⟨_,_,ha⟩ := generated_rep h
  rw [ha,ha]
  exact sum_congr rfl fun S hs => by rw [hh S (mem_powerset.mp hs)]

theorem gen_two (h : Generated V μ) (f g : TestFn) (c : ℝ) :
    μ (fun S => c * (f S + g S)) = c * (μ f + μ g) := by
  obtain ⟨_,_,ha⟩ := generated_rep h
  rw [ha,ha,ha,← sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem gen_trace (h : Generated V μ) (Y : Labels) : μ (overlap V Y) ≤ 1 := by
  induction h generalizing Y with
  | start => simp [overlap]
  | @add V μ h x hx ih =>
    exact le_trans (gen_congr h (g := overlap V Y) (fun S hs => new_overlap V S Y x hx hs)).le (ih Y)
  | @move V μ h e h₁ h₂ hne ih =>
    change μ (gateStep e (overlap V Y)) ≤ 1
    by_cases he : e.1 ∈ Y ↔ e.2 ∈ Y
    · apply le_trans _ (ih Y)
      apply le_of_eq
      apply gen_congr h
      intro S _
      rw [dual_gate V S Y e h₁ h₂ hne,gateStep,if_pos he,overlap_symm]
    have hh : gateStep e (overlap V Y) =
        fun S => 2/5 * (overlap V (white e Y) S + overlap V (black e Y) S) := by
      funext S
      rw [dual_gate V S Y e h₁ h₂ hne,gateStep,if_neg he,
        overlap_symm V (white e Y) S,overlap_symm V (black e Y) S]
    rw [hh,gen_two h]
    linarith [ih (white e Y),ih (black e Y)]

theorem generated_purity (h : Generated V μ) :
    ∃ a : Labels → ℝ, (∀ S ∈ V.powerset, 0 ≤ a S) ∧
    (∀ f, μ f = ∑ S ∈ V.powerset, a S * f S) ∧
    ∀ Y ∈ V.powerset,
      (∑ S ∈ V.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1 := by
  obtain ⟨a,hp,ha⟩ := generated_rep h
  refine ⟨a,hp,ha,?_⟩
  intro Y hy
  apply le_trans _ (gen_trace h Y)
  rw [ha]
  exact le_of_eq (sum_congr rfl fun S hs =>
    by rw [overlap_dist V S Y (mem_powerset.mp hs) (mem_powerset.mp hy)])

end
end FinalLayer
