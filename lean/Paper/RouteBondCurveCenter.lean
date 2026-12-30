import Paper.RouteBondCurveCell

/-!
# The half edge inside a bounded face

The open part of each radius lies inside the corresponding square. If
the square is split, its coordinates are also strictly less than a half
step away from the outside corner, up to the final midpoint.
-/

set_option autoImplicit false

namespace Paper.RouteBond.Curve
open Finset unitInterval
open FinalLayer hiding Edge
open Paper.RouteDual (Edge Face cut_info cut_inc divided corner)
open Paper.RouteCycle (Inc)

noncomputable section

variable {n : ℕ} {V : Finset Point} {e : Edge} {p x : Point} {tag : Option Point}

private theorem intervals (h : corner p x) :
    ((p.1:ℝ) ≤ x.1 ∧ (x.1:ℝ) ≤ p.1+1) ∧ ((p.2:ℝ) ≤ x.2 ∧ (x.2:ℝ) ≤ p.2+1) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,
    ⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩⟩

private theorem mid_bounds (h₁ : corner p e.1) (h₂ : corner p e.2) :
    ((p.1:ℝ) ≤ (mid e).1 ∧ (mid e).1 ≤ p.1+1) ∧
    ((p.2:ℝ) ≤ (mid e).2 ∧ (mid e).2 ≤ p.2+1) := by
  have ha := intervals h₁
  have hb := intervals h₂
  exact ⟨blend_bounds (s := 1/2) (by norm_num) (by norm_num) ha.1 hb.1,
    blend_bounds (s := 1/2) (by norm_num) (by norm_num) ha.2 hb.2⟩

private theorem center_bounds (h : corner p x) (h' : tag = none ∨ tag = some x) :
    Interior p (center (some (p,tag))) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := intervals h
  rcases h' with rfl | rfl <;>
    simp only [Interior,center] <;> constructor <;> constructor <;> linarith

private theorem center_near (h : corner p x) : Near x (center (some (p,some x))) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := intervals h
  simp only [Near,center]
  constructor <;> constructor <;> linarith

private theorem mid_near (he : touch e.1 e.2) :
    ((e.2.1:ℝ) - 1/2 ≤ (mid e).1 ∧ (mid e).1 ≤ e.2.1+1/2) ∧
    ((e.2.2:ℝ) - 1/2 ≤ (mid e).2 ∧ (mid e).2 ≤ e.2.2+1/2) := by
  have h₁ : (e.1.1:ℝ) ≤ e.2.1+1 := by exact_mod_cast he.1
  have h₂ : (e.2.1:ℝ) ≤ e.1.1+1 := by exact_mod_cast he.2.1
  have h₃ : (e.1.2:ℝ) ≤ e.2.2+1 := by exact_mod_cast he.2.2.1
  have h₄ : (e.2.2:ℝ) ≤ e.1.2+1 := by exact_mod_cast he.2.2.2
  simp only [mid,segment,coordSegment]
  constructor <;> constructor <;> linarith

theorem radius_inside (hv : V ⊆ grid n) (he : e ∈ cut n V)
    (hi : Inc (RouteDual.ends n V) e (some (p,tag))) (t : I) (ht : t.val < 1) :
    Interior p (line (center (some (p,tag))) (mid e) t) := by
  obtain ⟨⟨_,h₁,h₂⟩,h⟩ := (cut_inc hv he p tag).mp hi
  have ha := center_bounds h₂ (tag := tag) (by rw [← h]; split <;> simp)
  have hb := mid_bounds h₁ h₂
  exact ⟨blend_inner t.2.1 ht ha.1 hb.1,blend_inner t.2.1 ht ha.2 hb.2⟩

theorem radius_clear (hv : V ⊆ grid n) (he : e ∈ cut n V)
    (hi : Inc (RouteDual.ends n V) e (some (p,tag))) (t : I) (ht : t.val < 1) :
    ¬ OnGrid n V (line (center (some (p,tag))) (mid e) t) := by
  have hz := radius_inside hv he hi t ht
  by_cases hd : divided V p
  · obtain ⟨⟨_,_,h₂⟩,h⟩ := (cut_inc hv he p tag).mp hi
    rw [if_pos hd] at h
    subst tag
    obtain ⟨_,_,_,hs,_,hn⟩ := cut_info hv he
    have ha := center_near h₂
    have hb := mid_near hs.1
    exact corner_clear hz h₂ hn
      ⟨blend_inner t.2.1 ht ha.1 hb.1,blend_inner t.2.1 ht ha.2 hb.2⟩
  exact square_clear hz hd

end
end Paper.RouteBond.Curve
