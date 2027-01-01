import Paper.ContourSplitWinding
import Mathlib.Data.Int.Interval

/-!
# Signed area as the sum over all lattice cells

A finite box containing the vertices contains the support of the winding
function. The integral of each band is a rectangle with signed height and
width. Summation gives the translated signed area used by the walk count.
-/

set_option autoImplicit false

namespace Paper.ContourSplit.Winding

open Finset

noncomputable section

variable {n x y i j z : ℤ} {a b : Vertex} {l : List Vertex}

def box (n : ℤ) : Finset Vertex := Icc (-n) n ×ˢ Icc (-n) n

theorem box_exists (l : List Vertex) : ∃ n, ∀ a ∈ l, a ∈ box n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨n,hn⟩ := ih
    let k := max n (max |a.1| |a.2|)
    refine ⟨k,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · have := neg_le_abs b.1
      have := le_abs_self b.1
      have := neg_le_abs b.2
      have := le_abs_self b.2
      simp only [box,mem_product,mem_Icc,k]
      omega
    · have h := hn b hb
      simp only [box,mem_product,mem_Icc,k] at h ⊢
      omega

theorem mark_eq_outside (hx : x ∈ Icc (-n) n) (hy : y ∈ Icc (-n) n)
    (hi : i ∉ Icc (-n) n) : mark x i = mark y i := by
  apply mark_agree
  simp only [mem_Icc] at hx hy hi
  omega

theorem band_outside (hz : z ∈ Icc (-n) n) (ha : a ∈ box n) (hb : b ∈ box n)
    (hout : (i,j) ∉ box n) : band z i j a b = 0 := by
  have ha' := mem_product.mp ha
  have hb' := mem_product.mp hb
  unfold band
  by_cases hi : i ∈ Icc (-n) n
  · have hj : j ∉ Icc (-n) n := fun h => hout (mem_product.mpr ⟨hi,h⟩)
    rw [mark_eq_outside ha'.2 hz hj,sub_self,mul_zero]
  · rw [mark_eq_outside ha'.1 hb'.1 hi,sub_self,zero_mul]

theorem bands_outside (hz : z ∈ Icc (-n) n) (hl : ∀ a ∈ l, a ∈ box n)
    (hout : (i,j) ∉ box n) : lineSum l (band z i j) = 0 := by
  induction l with
  | nil => simp [lineSum,pairs]
  | cons a t ih =>
    cases t with
    | nil => simp [lineSum,pairs]
    | cons b t =>
      obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
      rw [lineSum_step,band_outside hz ha (List.forall_mem_cons.mp hl).1 hout,
        ih hl,add_zero]

theorem wind_outside (hl : ∀ a ∈ l, a ∈ box n) (hout : (i,j) ∉ box n) :
    wind l i j = 0 := by
  cases l with
  | nil => simp [wind,lineSum,pairs]
  | cons a t =>
    exact bands_outside (mem_product.mp (hl a List.mem_cons_self)).2 hl hout

theorem sum_mark (hx : x ∈ Icc (-n) n) :
    ∑ i ∈ Icc (-n) n, mark x i = n + 1 - x := by
  have h := mem_Icc.mp hx
  have he : (Icc (-n) n).filter (x ≤ ·) = Icc x n := by
    ext i
    simp only [mem_filter,mem_Icc]
    omega
  unfold mark
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  rw [Int.card_Icc]
  omega

theorem sum_band (hz : z ∈ Icc (-n) n) (ha : a ∈ box n) (hb : b ∈ box n) :
    ∑ p ∈ box n, band z p.1 p.2 a b = -(a.2 - z) * (b.1 - a.1) := by
  obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
  have hb₁ := (mem_product.mp hb).1
  rw [box,sum_product]
  simp only [band,← mul_sum,sum_sub_distrib,sum_mark ha₂,sum_mark hz]
  rw [← sum_mul,sum_sub_distrib,sum_mark ha₁,sum_mark hb₁]
  ring

theorem sum_bands (hz : z ∈ Icc (-n) n) (hl : ∀ a ∈ l, a ∈ box n) :
    ∑ p ∈ box n, lineSum l (band z p.1 p.2) =
      lineSum l (fun a b => -(a.2 - z) * (b.1 - a.1)) := by
  induction l with
  | nil => simp [lineSum,pairs]
  | cons a t ih =>
    cases t with
    | nil => simp [lineSum,pairs]
    | cons b t =>
      obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
      simp only [lineSum_step,sum_add_distrib]
      rw [sum_band hz ha (List.forall_mem_cons.mp hl).1,ih hl]

theorem mass (hl : ∀ a ∈ l, a ∈ box n) :
    ∑ p ∈ box n, wind l p.1 p.2 = area l := by
  cases l with
  | nil => simp [wind,lineSum,pairs,area]
  | cons a t =>
    exact sum_bands (mem_product.mp (hl a List.mem_cons_self)).2 hl

end

end Paper.ContourSplit.Winding
