import FinalLayer.Joint

/-! Extraction of separated neighborhoods and control of the boundary
fraction in a nested sequence of clipped rectangles. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

def residue (m : ℕ) (x : Point) : Point := (x.1 % m, x.2 % m)

def separated (m : ℕ) (S : Finset Point) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    x.1+m ≤ y.1 ∨ y.1+m ≤ x.1 ∨ x.2+m ≤ y.2 ∨ y.2+m ≤ x.2

theorem choose_residue (W : Finset Point) (m : ℕ) (hm : 0 < m) :
    ∃ T ⊆ W, separated m T ∧ W.card ≤ m^2*T.card := by
  let F := fun c => W.filter fun x => residue m x = c
  have hne : (grid m).Nonempty := ⟨(0,0),grid_mem.mpr ⟨hm,hm⟩⟩
  obtain ⟨c,_,hc⟩ := exists_max_image (grid m) (fun c => (F c).card) hne
  have he : (∑ t ∈ grid m, (F t).card) = W.card := by
    have hh := sum_fiberwise_of_maps_to (s := W) (t := grid m) (g := residue m)
      (fun x _ => grid_mem.mpr ⟨Nat.mod_lt _ hm,Nat.mod_lt _ hm⟩) (fun _ => (1:ℕ))
    simpa [F] using hh
  have h₀ : ∀ i j : ℕ, i % m = j % m → i = j ∨ i+m ≤ j ∨ j+m ≤ i := by
    intro i j e
    have hi := Nat.mod_add_div i m
    have hj := Nat.mod_add_div j m
    rcases lt_trichotomy (i/m) (j/m) with h | h | h
    · have h' := Nat.mul_le_mul_left m (show i/m+1 ≤ j/m from h)
      rw [Nat.mul_add,Nat.mul_one] at h'
      omega
    · rw [h] at hi
      omega
    · have h' := Nat.mul_le_mul_left m (show j/m+1 ≤ i/m from h)
      rw [Nat.mul_add,Nat.mul_one] at h'
      omega
  refine ⟨F c, filter_subset _ _, ?_,?_⟩
  · intro x hx y hy hxy
    have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h₁ := h₀ x.1 y.1 (congrArg Prod.fst h)
    have h₂ := h₀ x.2 y.2 (congrArg Prod.snd h)
    by_contra! hn
    exact hxy (Prod.ext (by omega) (by omega))
  · have hv := sum_le_sum hc
    change (∑ t ∈ grid m, (F t).card) ≤ ∑ _t ∈ grid m, (F c).card at hv
    rw [he,sum_const,smul_eq_mul] at hv
    simpa only [grid,card_product,card_range,sq] using hv

theorem shell_estimate {n : ℕ} (hn : 0 < n) (k b : ℕ → ℝ)
    (hp : ∀ j ≤ n, 1 ≤ k j)
    (hb : ∀ j < n, b j ≤ k (j+1) - k j) :
    ∃ j < n, b j / k (j+1) ≤ log (k n) / n := by
  have he : ∀ j ∈ range n, b j / k (j+1) ≤ log (k (j+1)) - log (k j) := by
    intro j hj
    have h := mem_range.mp hj
    have h₁ : 0 < k j := zero_lt_one.trans_le (hp j h.le)
    have h₂ : 0 < k (j+1) := zero_lt_one.trans_le (hp (j+1) h)
    have hl := log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [log_div h₁.ne' h₂.ne'] at hl
    have hu := div_le_div_of_nonneg_right (hb j h) h₂.le
    rw [sub_div,div_self h₂.ne'] at hu
    linarith
  have hs := sum_le_sum he
  rw [sum_range_sub (fun i => log (k i))] at hs
  have hsum : (∑ i ∈ range n, b i / k (i+1)) ≤ ∑ _i ∈ range n, log (k n)/(n:ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    exact hs.trans (sub_le_self _ (log_nonneg (hp 0 (by omega))))
  obtain ⟨j,hj,hu⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') hsum
  exact ⟨j,mem_range.mp hj,hu⟩

/-- Combine the one-copy estimates on each separated subfamily.
The subset T may include rectangles assigned to both copies. -/
theorem assign_two_copies {Ω I X : Type*} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] [DecidableEq X] {ν : Measure Ω} {m : Ω → Finset I → ℝ}
    {i j : I} {F : Finset I → Finset X} {t : Finset X × Finset X}
    {L : ℕ} {loss : ℝ} (W A : Finset Point)
    (h : ∀ T ⊆ W, separated 5 T →
      SliceBounds ν m i j F t (L*(W.card:ℝ) - loss*(T ∩ A).card)
        (L*(W.card:ℝ) - loss*(T \ A).card)) :
    Assigned ν m i j F t W.card L loss := by
  obtain ⟨T,ht,hs,hc⟩ := choose_residue W 5 (by norm_num)
  refine ⟨(T ∩ A).card,(T \ A).card,?_,h T ht hs⟩
  rw [add_comm, card_sdiff_add_card_inter]
  exact hc

end
end FinalLayer
