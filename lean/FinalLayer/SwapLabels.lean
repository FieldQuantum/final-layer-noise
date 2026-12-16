import FinalLayer.Boundary

/-! On a finite graph, a swap coloring is determined by its discordant
edges and its values on one vertex per component. This controls the
exponential sum in S19 without enumerating the colorings separately. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

abbrev Edge := Point × Point

def badEdges (E : Finset Edge) (S : Finset Point) :=
  E.filter fun e => ¬(e.1 ∈ S ↔ e.2 ∈ S)

def spans (V : Finset Point) (E : Finset Edge) (roots : Finset Point) :=
  (∀ x ∈ V, ∀ y ∈ V, x ≠ y → side x y → (x,y) ∈ E ∨ (y,x) ∈ E) ∧
  ∀ x ∈ V, ∃ r ∈ roots, linked side V x r

variable {V : Finset Point} {E : Finset Edge} {roots : Finset Point}

theorem discord_injective (h : spans V E roots) :
    Set.InjOn (fun S => (badEdges E S, S ∩ roots)) (↑V.powerset : Set (Finset Point)) := by
  intro A hA B hB he
  have hd : badEdges E A = badEdges E B := congrArg Prod.fst he
  have hr : A ∩ roots = B ∩ roots := congrArg Prod.snd he
  have hp : ∀ x y, (x,y) ∈ E → ((x ∈ A ↔ y ∈ A) ↔ (x ∈ B ↔ y ∈ B)) := by
    intro x y hx
    have hs : (x,y) ∈ badEdges E A ↔ (x,y) ∈ badEdges E B := by rw [hd]
    simp [badEdges,hx] at hs
    tauto
  have hc : ConstantOnEdges side V (fun z => z ∈ A ↔ z ∈ B) := by
    intro x hx y hy he'
    by_cases hxy : x = y
    · subst hxy; rfl
    rcases h.1 x hx y hy hxy he' with h₁ | h₂
    · have := hp x y h₁
      tauto
    · have := hp y x h₂
      tauto
  ext x
  by_cases hx : x ∈ V
  · obtain ⟨r,hr',hl⟩ := h.2 _ hx
    apply (hl _ hc).mpr
    have he' : r ∈ A ∩ roots ↔ r ∈ B ∩ roots := by rw [hr]
    simpa [hr'] using he'
  exact iff_of_false (fun h₀ => hx (mem_powerset.mp hA h₀))
    (fun h₀ => hx (mem_powerset.mp hB h₀))

theorem coloring_partition (h : spans V E roots) (t : ℝ) :
    (∑ S ∈ V.powerset, exp (-t*(badEdges E S).card)) ≤
      exp (roots.card + (E.card:ℝ) * exp (-t)) := by
  let encode := fun S => (badEdges E S, S ∩ roots)
  let f := fun p : Finset Edge × Finset Point => exp (-t*p.1.card)
  have hs : V.powerset.image encode ⊆ E.powerset ×ˢ roots.powerset := by
    intro p hp
    obtain ⟨S,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr inter_subset_right⟩
  have hbound := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => (exp_pos _).le)
  rw [sum_image (discord_injective h),sum_product] at hbound
  apply hbound.trans
  have he : ∀ C : Finset Edge, (∑ R ∈ roots.powerset, f (C,R)) =
      (2:ℝ)^roots.card * ∏ _e ∈ C, exp (-t) := by
    intro C
    simp [f,← exp_nat_mul,mul_comm]
  simp_rw [he]
  rw [← mul_sum,← prod_one_add,prod_const,exp_add]
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₁ : (2:ℝ)^roots.card ≤ exp (roots.card:ℝ) := by
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h₂ roots.card
  have hh : 1 + exp (-t) ≤ exp (exp (-t)) := by
    rw [add_comm]; exact add_one_le_exp _
  rw [exp_nat_mul]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity)

end
end FinalLayer
