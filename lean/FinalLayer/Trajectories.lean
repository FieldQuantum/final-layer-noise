import FinalLayer.Generated

/-! A deterministic upper bound for the sum over all branches. At each
step take the larger continuation value, charging 4/5 for an unlike pair.
This works with arbitrary finite test functions, also for new sites. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


def propagate (e : ℕ → Edge) : ℕ → TestFn → TestFn
  | 0, f => f
  | g+1, f => propagate e g (gateStep (e g) f)

def grow : List Point → TestFn → TestFn
  | [], f => f
  | x :: xs, f => newSite x (grow xs f)

def follows (g : ℕ) (e : ℕ → Edge) (S : ℕ → Labels) :=
  ∀ t < g, ∀ x, ¬(x ∈ S t ↔ x ∈ S (t+1)) →
    ¬((e t).1 ∈ S t ↔ (e t).2 ∈ S t) ∧ (x = (e t).1 ∨ x = (e t).2)

theorem gate_max (e : Edge) (f : TestFn) (S : Labels) :
    ∃ T, (∀ x, ¬(x ∈ S ↔ x ∈ T) →
      ¬(e.1 ∈ S ↔ e.2 ∈ S) ∧ (x = e.1 ∨ x = e.2)) ∧
      gateStep e f S ≤ (if e.1 ∈ S ↔ e.2 ∈ S then 1 else 4/5) * f T := by
  unfold gateStep
  by_cases h : e.1 ∈ S ↔ e.2 ∈ S
  · exact ⟨S,fun x hx => (hx Iff.rfl).elim,by simp [h]⟩
  rw [if_neg h,if_neg h]
  rcases le_total (f (white e S)) (f (black e S)) with hl|hl
  · refine ⟨black e S,?_,by linarith⟩
    intro x hx
    refine ⟨h,?_⟩
    by_contra! hn
    exact hx (by simp [black,hn.1,hn.2])
  refine ⟨white e S,?_,by linarith⟩
  intro x hx
  refine ⟨h,?_⟩
  by_contra! hn
  exact hx (by simp [white,hn.1,hn.2])

theorem active_extend (e : ℕ → Edge) (g : ℕ) (S : ℕ → Labels) (T : Labels) :
    (4/5:ℝ)^(active (g+1) e (Function.update S (g+1) T)).card =
      (4/5:ℝ)^(active g e S).card *
        (if (e g).1 ∈ S g ↔ (e g).2 ∈ S g then 1 else 4/5) := by
  have hh : active (g+1) e (Function.update S (g+1) T) = active (g+1) e S := by
    apply filter_congr
    intro t ht
    rw [Function.update_of_ne (mem_range.mp ht).ne]
  have hn : g ∉ active g e S := by simp [active]
  rw [hh,active,range_add_one,filter_insert]
  by_cases he : (e g).1 ∈ S g ↔ (e g).2 ∈ S g
  · simp only [he,not_true_eq_false,↓reduceIte,mul_one,active]
  unfold active at hn ⊢
  rw [if_pos he,if_neg he,card_insert_of_not_mem hn,pow_succ]

theorem trajectory (e : ℕ → Edge) (g : ℕ) (A : Labels) (f : TestFn) :
    ∃ S, S 0 = A ∧ follows g e S ∧
      propagate e g f A ≤ (4/5:ℝ)^(active g e S).card * f (S g) := by
  induction g generalizing f with
  | zero => exact ⟨fun _ => A,rfl,by simp [follows],by simp [propagate,active]⟩
  | succ g ih =>
    obtain ⟨S,h₀,hf,hh⟩ := ih (gateStep (e g) f)
    obtain ⟨T,ht,hle⟩ := gate_max (e g) f (S g)
    refine ⟨Function.update S (g+1) T,by simp [h₀],?_,?_⟩
    · intro t h x
      rw [Function.update_of_ne h.ne]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hlt
      · rw [Function.update_self]
        exact ht x
      rw [Function.update_of_ne (Nat.succ_lt_succ hlt).ne]
      exact hf t hlt x
    rw [propagate,active_extend,Function.update_self,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem grow_max (xs : List Point) (A : Labels) (f : TestFn) :
    ∃ T, (∀ x ∉ xs, x ∈ T ↔ x ∈ A) ∧
      grow xs f A ≤ (4/3:ℝ)^xs.length * f T := by
  induction xs generalizing A with
  | nil => exact ⟨A,fun _ _ => Iff.rfl,by simp [grow]⟩
  | cons x xs ih =>
    rw [grow,newSite,List.length_cons,pow_succ]
    rcases le_total (grow xs f A) (grow xs f (insert x A)) with hl|hl
    · obtain ⟨T,ht,hh⟩ := ih (insert x A)
      refine ⟨T,?_,by linarith⟩
      intro y hy
      simp only [List.mem_cons,not_or] at hy
      rw [ht y hy.2,mem_insert,or_iff_right hy.1]
    obtain ⟨T,ht,hh⟩ := ih A
    exact ⟨T,fun y hy => ht y (fun h => hy (List.mem_cons_of_mem _ h)),by linarith⟩

end
end FinalLayer
