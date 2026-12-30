import Paper.RouteEstimatesMasks

/-!
# SM S10. Two sampling designs for the same last-row mean

At depth six a fresh mask is drawn for each ideal record. At depth
eight each of the records is evaluated on each of a collection of
masks. Both estimators target the displayed expectation. Sharing either
records or masks does not make the resulting array entries independent.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.ObservableMean Paper.Empirical
noncomputable section

variable {r c : ℕ} {q : Masks r c → ℝ} {P : Law r c} {M B k : ℕ}

theorem start_index (a : ℕ) (i : Cell r c) : a*c ≤ index i ↔ a ≤ i.1.val := by
  unfold index
  constructor
  · intro h
    by_contra h'
    have hc := Nat.mul_le_mul_right c (show i.1.val+1 ≤ a by omega)
    rw [Nat.succ_mul] at hc
    omega
  · exact fun h => (Nat.mul_le_mul_right c h).trans (Nat.le_add_right _ _)

/-- The window comprises precisely the retained indices from the start
of row max(0,r-1-w) up to, but excluding, the current target index. -/
theorem recent_flat (hr : 0 < r) (S : Masks r c) (w : ℕ) (j : Fin c) (i : Cell r c) :
    i ∈ recent S w (last hr j) ↔
      i ∉ S ∧ (r-1-w)*c ≤ index i ∧ index i < (r-1)*c+j.val := by
  rw [start_index,Nat.sub_le_iff_le_add]
  simp only [recent,before,retained,mem_filter,mem_sdiff,mem_univ,true_and,
    index,last,Function.Embedding.coeFn_mk]
  tauto

theorem fresh (sq : ∑ S, q S = 1) (sp : ∑ x, P x = 1) (w : ℕ) (hm : 0 < M) :
    mean (iid (joint q (fun _ => P)))
      (fun a : Fin M → Masks r c × (Cell r c → Bool) =>
        empirical (fun t => rowChange P t.1 w t.2) a) =
      (∑ i ∈ bottom r c, mean q (fun S => delta P S w i)) / c := by
  rw [empirical_mean (joint_sum sq (fun _ => sp)) _ hm,
    joint_mean q (fun _ => P) (fun S => rowChange P S w),mask_average]

def crossed (P : Law r c) (w : ℕ) (b : Fin B → Masks r c)
    (a : Fin M → Cell r c → Bool) :=
  empirical (fun x => empirical (fun S => rowChange P S w x) b) a

theorem shared (sq : ∑ S, q S = 1) (sp : ∑ x, P x = 1) (w : ℕ)
    (hm : 0 < M) (hb : 0 < B) :
    mean (joint (iid q) (fun _ => iid P))
      (fun t : (Fin B → Masks r c) × (Fin M → Cell r c → Bool) => crossed P w t.1 t.2) =
      (∑ i ∈ bottom r c, mean q (fun S => delta P S w i)) / c := by
  have he (b : Fin B → Masks r c) :
      mean (iid P) (crossed (M := M) P w b) =
        empirical (fun S => mean P (rowChange P S w)) b := by
    unfold crossed
    rw [empirical_mean sp _ hm]
    exact mean_of_sum P (fun x j => rowChange P (b j) w x) univ B
  rw [joint_mean (iid q) (fun _ => iid P) (crossed (B := B) (M := M) P w)]
  simp_rw [he]
  rw [empirical_mean sq _ hb,mask_average]

theorem fresh_fixed (hk : k ≤ r*c) (sp : ∑ x, P x = 1) (w : ℕ) (hm : 0 < M) :
    mean (iid (joint (fixed k) (fun _ => P)))
      (fun a : Fin M → Masks r c × (Cell r c → Bool) =>
        empirical (fun t => rowChange P t.1 w t.2) a) =
      (1/(c:ℝ)) * ∑ i ∈ bottom r c, (∑ S ∈ (univ : Masks r c).powersetCard k,
        delta P S w i) / (r*c).choose k := by
  rw [fresh (fixed_sum hk) sp w hm,one_div,inv_mul_eq_div]
  simp_rw [fixed_mean]

theorem shared_fixed (hk : k ≤ r*c) (sp : ∑ x, P x = 1) (w : ℕ)
    (hm : 0 < M) (hb : 0 < B) :
    mean (joint (iid (fixed k)) (fun _ => iid P))
      (fun t : (Fin B → Masks r c) × (Fin M → Cell r c → Bool) => crossed P w t.1 t.2) =
      (1/(c:ℝ)) * ∑ i ∈ bottom r c, (∑ S ∈ (univ : Masks r c).powersetCard k,
        delta P S w i) / (r*c).choose k := by
  rw [shared (fixed_sum hk) sp w hm hb,one_div,inv_mul_eq_div]
  simp_rw [fixed_mean]

end
end Paper.RouteEstimates.Rectangle
