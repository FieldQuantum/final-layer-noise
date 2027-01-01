import Paper.GroupOrder

/-!
# The two halves of the basic row sweep

Block heights may differ. The inequalities use the physical, one-based
target row t = i.1.val + 1. Early targets admit whole unread future rows.
For late targets every site of the counted past rows is strictly older
than the window.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder
noncomputable section

variable {L N D w : ℕ}

private theorem below (i x : Site L) (h : i.1.val < x.1.val) : x ∉ pastOf i := by
  intro hx
  simp only [pastOf,mem_filter,mem_univ,true_and,rowMajor,Equiv.coe_fn_symm_mk,Fin.lt_def] at hx
  have ha := Nat.mul_le_mul_right L (show i.1.val+1 ≤ x.1.val from h)
  rw [Nat.add_mul,one_mul] at ha
  have := i.2.isLt
  omega

private theorem above (i x : Site L) (h : x.1.val + w < i.1.val) : x ∈ oldOf w i := by
  refine mem_sdiff.mpr ⟨?_,fun hx => (not_le_of_gt h) (mem_filter.mp hx).2⟩
  simp only [pastOf,mem_filter,mem_univ,true_and,rowMajor,Equiv.coe_fn_symm_mk,Fin.lt_def]
  have ha := Nat.mul_le_mul_right L (show x.1.val+1 ≤ i.1.val by omega)
  rw [Nat.add_mul,one_mul] at ha
  have := x.2.isLt
  omega

/-- SM 1716. Every column in every counted row remains entirely unread. -/
theorem early (P : Partition L N D) (i : Site L) (hl : 16*D ≤ L)
    (ht : 2*(i.1.val+1) ≤ L) :
    let R := Ico ((blockOf P i).1 + 1) N
    L ≤ 4*D*R.card ∧ ∀ j ∈ R, ∀ col : ℕ,
      Disjoint (blockSites P (j,col)) (insert i (pastOf i)) := by
  intro R
  have hk := (grid_mem.mp (blockOf_in_grid P i)).1
  have hi := site_row_interval P i
  constructor
  · have h₁ := rowStart_gap P (show (blockOf P i).1 ≤ N from hk.le)
    rw [rowStart_end, show N - (blockOf P i).1 = (N-((blockOf P i).1+1))+1 by omega,
      Nat.mul_add,Nat.mul_one] at h₁
    unfold R
    rw [Nat.card_Ico,Nat.mul_assoc]
    omega
  · intro j hj col
    refine disjoint_left.mpr fun x hx hx' => ?_
    have he : (blockOf P x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
    have hb := (site_row_interval P x).1
    rw [he] at hb
    have hh := hi.2.trans_le ((rowStart_mono (mem_Ico.mp hj).1).trans hb)
    rcases mem_insert.mp hx' with rfl | h
    · exact (lt_irrefl _ hh)
    · exact below i x hh h

/-- SM 1718. The full rows above the band window already supply the
required number above the physical window of an individual target. -/
theorem late (P : Partition L N D) (i : Site L) (hl : 16*D ≤ L)
    (ht : L < 2*(i.1.val+1)) (hw : 4*w ≤ L) :
    let R := pastRows P w (blockOf P i).1
    L ≤ 8*D*R.card ∧ ∀ j ∈ R, j < N ∧ ∀ col : ℕ,
      blockSites P (j,col) ⊆ oldOf w i := by
  intro R
  have hk := (grid_mem.mp (blockOf_in_grid P i)).1
  have hi := site_row_interval P i
  constructor
  · have h₁ := rowStart_gap P (show (blockOf P i).1 ≤ (blockOf P i).1 + 1 by omega)
    rw [Nat.add_sub_cancel_left,Nat.mul_one] at h₁
    have h₂ := past_cover P w (blockOf P i).1
    unfold R
    rw [Nat.mul_assoc]
    omega
  · intro j hj
    obtain ⟨hjk,hj'⟩ := mem_filter.mp hj
    refine ⟨(mem_range.mp hjk).trans hk,?_⟩
    intro col x hx
    have he : (blockOf P x).1 = j := congrArg Prod.fst (mem_filter.mp hx).2
    have hb := (site_row_interval P x).2
    rw [he] at hb
    exact above i x (by omega)

end
end Paper.NewBand
