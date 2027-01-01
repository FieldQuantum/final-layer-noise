import Paper.RouteEstimatesDelta

/-!
# SM S10. The denominator is the full width of the rectangle

A record contributes a sum over retained last-row targets divided by
the number of all columns. Empty rows contribute zero, and every record
uses the same divisor. The display follows by interchanging finite sums.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Patch
noncomputable section

variable {r c : ℕ}

def rowChange (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (x : Cell r c → Bool) : ℝ :=
  (∑ i ∈ bottom r c, changeAt P S w i x) / c

def rowMean (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) : ℝ :=
  (∑ i ∈ bottom r c, delta P S w i) / c

theorem row_indexed (hr : 0 < r) (P : Law r c) (S : Finset (Cell r c))
    (w : ℕ) (x : Cell r c → Bool) :
    rowChange P S w x =
      (∑ j ∈ univ.filter (fun j => last hr j ∉ S),
        |Sampler.condBitOn P (before S (last hr j)) (last hr j) x true -
         Sampler.condBitOn P (recent S w (last hr j)) (last hr j) x true|) / c := by
  rw [rowChange,bottom_map hr,sum_map,sum_filter]
  simp only [changeAt,history,retained,mem_sdiff,mem_univ,true_and]

theorem row_retained (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) :
    rowMean P S w = (∑ i ∈ bottom r c \ S, delta P S w i) / c := by
  rw [rowMean]
  exact congrArg (fun t : ℝ => t / c) (sum_subset sdiff_subset
    (fun i hi hm => missing P S w (by
      by_contra hs
      exact hm (mem_sdiff.mpr ⟨hi,hs⟩)))).symm

theorem all_lost (P : Law r c) {S : Finset (Cell r c)} (h : bottom r c ⊆ S) (w : ℕ) :
    rowMean P S w = 0 := by
  rw [row_retained,sdiff_eq_empty_iff_subset.mpr h,sum_empty,zero_div]

theorem row_placed (hr : 0 < r) (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) :
    rowMean P S w = lastRow (fun j : Fin c => embed (last hr j))
      (embedded embed P) ((retained S).map embed) w := by
  rw [rowMean,bottom_map hr,sum_map,lastRow]
  simp_rw [delta_placed]

theorem mean_of_sum {X I : Type} [Fintype X] (q : X → ℝ) (f : X → I → ℝ)
    (s : Finset I) (c : ℕ) :
    mean q (fun x => (∑ i ∈ s, f x i) / c) =
      (∑ i ∈ s, mean q (fun x => f x i)) / c := by
  simp only [mean,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]

theorem ideal_row (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) :
    mean P (rowChange P S w) = rowMean P S w := by
  unfold rowChange rowMean
  rw [mean_of_sum P (fun x i => changeAt P S w i x)]
  simp_rw [ideal_record]

theorem row_range (hr : 0 < r) (hc : 0 < c) {P : Law r c} (hp : ∀ x, 0 ≤ P x)
    (sp : ∑ x, P x = 1) (S : Finset (Cell r c)) (w : ℕ) :
    rowMean P S w ∈ Set.Icc (0:ℝ) 1 := by
  unfold rowMean
  refine ⟨div_nonneg (sum_nonneg fun i _ => (delta_range hp sp S w i).1)
      (by positivity),(div_le_iff₀ (by positivity : (0:ℝ) < c)).mpr ?_⟩
  calc
    _ ≤ ∑ _ ∈ bottom r c, (1:ℝ) := sum_le_sum fun i _ => (delta_range hp sp S w i).2
    _ = _ := by simp [bottom_card hr]

theorem mask_average (P : Law r c) (q : Finset (Cell r c) → ℝ) (w : ℕ) :
    mean q (fun S => mean P (rowChange P S w)) =
      (∑ i ∈ bottom r c, mean q (fun S => delta P S w i)) / c := by
  simp_rw [ideal_row]
  exact mean_of_sum q (fun S i => delta P S w i) _ _

theorem finite_display {U : Type} [Fintype U] (p : U → ℝ) (P : U → Law r c)
    (q : U → Finset (Cell r c) → ℝ) (w : ℕ) :
    mean p (fun u => mean (q u) (fun S => mean (P u) (rowChange (P u) S w))) =
      (1/(c:ℝ)) * ∑ i ∈ bottom r c, mean p (fun u => mean (q u) (fun S => delta (P u) S w i)) := by
  simp_rw [mask_average]
  rw [one_div,inv_mul_eq_div]
  exact mean_of_sum p (fun u i => mean (q u) (fun S => delta (P u) S w i)) _ _

end
end Paper.RouteEstimates.Rectangle
