import Paper.ReviewSlideGrid

/-!
# The first change of an initially unequal edge

A twirl sends the two endpoint labels to a common value. Combined with
the sweep conditions, this permits only one changed site per unequal
update, so the multiplicity is four even at the edge of a growing set.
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


variable {E : Finset Edge} {g : ℕ} {e : ℕ → Edge} {S : ℕ → Labels}

def Copies (g : ℕ) (e : ℕ → Edge) (S : ℕ → Labels) :=
  ∀ t < g, (e t).1 ∈ S (t+1) ↔ (e t).2 ∈ S (t+1)

def changed (e : ℕ → Edge) (S : ℕ → Labels) (t : ℕ) :=
  if (e t).1 ∈ S t ↔ (e t).1 ∈ S (t+1) then (e t).2 else (e t).1

theorem changed_eq (h : Sweep E g e S) (hc : Copies g e S) {t : ℕ} (ht : t < g)
    {x : Point} (hx : ¬(x ∈ S t ↔ x ∈ S (t+1))) :
    t ∈ active g e S ∧ x = changed e S t := by
  obtain ⟨ha,he⟩ := h.updates t ht x hx
  refine ⟨ha,?_⟩
  have hne := (mem_filter.mp ha).2
  have hcopy := hc t ht
  rcases he with rfl|rfl
  · exact (if_neg hx).symm
  · unfold changed
    rw [if_pos (by tauto)]

def alters (S : ℕ → Labels) (p : Edge) (t : ℕ) :=
  (¬(p.1 ∈ S t ↔ p.1 ∈ S (t+1))) ∨ (¬(p.2 ∈ S t ↔ p.2 ∈ S (t+1)))

theorem first_change (h : Sweep E g e S) (hc : Copies g e S)
    {p : Edge} (hp : p ∈ badEdges E (S 0)) :
    ∃ s ∈ active g e S, p ∈ incident E (changed e S s) ∧ alters S p s ∧
      (∀ r < s, ¬alters S p r) ∧ (∀ t < g, e t = p → s ≤ t) := by
  obtain ⟨hp,hne⟩ := mem_filter.mp hp
  have he (t : ℕ) (ht : t < g) (he : e t = p) : ∃ s ≤ t, alters S p s := by
    by_contra! hn
    have hs (r : ℕ) (hr : r ≤ t+1) : (p.1 ∈ S r ↔ p.1 ∈ S 0) ∧ (p.2 ∈ S r ↔ p.2 ∈ S 0) := by
      induction r with
      | zero => exact ⟨Iff.rfl,Iff.rfl⟩
      | succ r ih =>
        have h₁ := ih (by omega)
        have h₂ := hn r (by omega)
        simp only [alters,not_or,not_not] at h₂
        exact ⟨h₂.1.symm.trans h₁.1,h₂.2.symm.trans h₁.2⟩
    have hcp := hc t ht
    rw [he] at hcp
    exact hne ((hs _ le_rfl).1.symm.trans (hcp.trans (hs _ le_rfl).2))
  obtain ⟨t,ht,het⟩ := h.visits p hp
  have hA : ∃ s, alters S p s := by
    obtain ⟨s,_,hs⟩ := he t ht het
    exact ⟨s,hs⟩
  let s := Nat.find hA
  have hst (t : ℕ) (ht : t < g) (he' : e t = p) : s ≤ t := by
    obtain ⟨r,hr,ha⟩ := he t ht he'
    exact (Nat.find_min' hA ha).trans hr
  have hs : s < g := (hst _ ht het).trans_lt ht
  have ha : alters S p s := Nat.find_spec hA
  refine ⟨s,?_,?_,ha,fun _ hr => Nat.find_min hA hr,hst⟩
  · exact ha.elim (fun h' => (changed_eq h hc hs h').1) (fun h' => (changed_eq h hc hs h').1)
  · exact mem_filter.mpr ⟨hp,ha.imp (fun h' => (changed_eq h hc hs h').2)
      (fun h' => (changed_eq h hc hs h').2)⟩

theorem four_charges (h : Sweep E g e S) (hc : Copies g e S) :
    (badEdges E (S 0)).card ≤ 4*(active g e S).card := by
  let H := fun t => incident E (changed e S t)
  have hs : badEdges E (S 0) ⊆ (active g e S).biUnion H := by
    intro p hp
    obtain ⟨s,hs,hp,_⟩ := first_change h hc hp
    exact mem_biUnion.mpr ⟨s,hs,hp⟩
  have hb : ∀ t ∈ active g e S, (H t).card ≤ 4 := fun _ _ => h.degree _
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum hb).trans_eq (by simp [mul_comm])))

theorem four_penalty (h : Sweep E g e S) (hc : Copies g e S) :
    (4/5:ℝ)^(active g e S).card ≤
      exp (-(log (5/4)/4)*(badEdges E (S 0)).card) := by
  have he : (4/5:ℝ) = exp (-log (5/4)) := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  have hh : ((badEdges E (S 0)).card:ℝ) ≤ 4*((active g e S).card:ℝ) :=
    by exact_mod_cast four_charges h hc
  rw [he,←exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ)≤5/4))]

end
end Paper.ReviewSlide
