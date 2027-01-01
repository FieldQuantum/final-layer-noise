import Paper.DepthCountInterpolation
import Paper.DepthCountArcData

/-!
# The arc maximum, the length cutoff, and rational pressure enclosures

The lookup tables are equal to the integer walk recurrence. The first
ten ordinary arc lengths vanish for every parameter and every parity.
The rational enclosure uses separate upward rounding for each finite
term, while the geometric tails are evaluated without rounding.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Kernel Kernel.Cert Pack

def arcLookup (P : Mode) (c i : ℕ) : ℕ :=
  (((arcData P)[codes.idxOf c]?).getD [])[i]?.getD 0

def maxLookup (c i : ℕ) : ℕ :=
  max (max (arcLookup ⟨false,false⟩ c i) (arcLookup ⟨false,true⟩ c i))
    (max (arcLookup ⟨true,false⟩ c i) (arcLookup ⟨true,true⟩ c i))

private theorem lookup_map (f : ℕ → ℕ → ℕ) {c i : ℕ} (hc : c ∈ codes) (hi : i < 56) :
    ((((codes.map fun t => (List.range 56).map fun j => f t j)[codes.idxOf c]?).getD
      [])[i]?).getD 0 = f c i := by
  rw [List.getElem?_map,List.getElem?_idxOf hc]
  change ((List.range 56).map (fun j => f c j))[i]?.getD 0 = _
  rw [List.getElem?_map,List.getElem?_range hi]
  rfl

theorem arcLookup_eq (P : Mode) {c i : ℕ} (hc : Scheduled c) (hi : i < 56) :
    arcLookup P c i = arcCount P c (i+1) := by
  have h : c ∈ codes := hc
  rw [arcLookup,← arcVectors_eq,arcVectors]
  exact (lookup_map (fun t j => arcAt P (j+1) t) h hi).trans
    (arcAt_eq P (i+1) c (by omega) (by omega))

theorem maxLookup_eq {c i : ℕ} (hc : Scheduled c) (hi : i < 56) :
    maxLookup c i = maxArcCount c (i+1) := by
  simp only [maxLookup,maxArcCount,arcLookup_eq _ hc hi]

private theorem maxLookup_zero {c : ℕ} (hc : Scheduled c) :
    ∀ i : Fin 10, maxLookup c i.val = 0 := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem maxArcCount_short {c m : ℕ} (hc : Scheduled c) (hm : m < 11) :
    maxArcCount c m = 0 := by
  cases m with
  | zero =>
    have h (P : Mode) : arcCount P c 0 = 0 := by
      have he : arcSet P c 0 = ∅ := by
        ext w
        simp [paths]
        intro hw
        simp [hw,normalLast]
      rw [arcCount,he,Finset.card_empty]
    simp [maxArcCount,h]
  | succ i =>
    rw [← maxLookup_eq hc (by omega : i < 56)]
    exact maxLookup_zero hc ⟨i,by omega⟩

def arcCoeff (c m : ℕ) := grid * expNum c ^ m / unit ^ m + 1

def arcAggregate (c : ℕ) :=
  accum (fun i => arcCoeff c (i+1) * maxLookup c i) 56

theorem arc_sum (c : ℕ) (hc : Scheduled c) :
    ∑ i ∈ Finset.range 56, arcCoeff c (i+1) * maxArcCount c (i+1) = arcAggregate c := by
  rw [arcAggregate,accum_eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [maxLookup_eq hc (Finset.mem_range.mp hi)]

def wRat (c : ℕ) : ℚ := (expNum c:ℚ) / unit
def rRat (c : ℕ) : ℚ := 214/100 * wRat c

def loopRat (c : ℕ) : ℚ := (aggregate c:ℚ) / grid + rRat c ^ 106 / (53 * (1 - rRat c ^ 2))

def arcRat (c : ℕ) : ℚ := (arcAggregate c:ℚ) / grid + rRat c ^ 57 / (2 * (1 - rRat c))

def turnRat (c : ℕ) : ℚ := rRat c / (1 - rRat c)^2 + rRat c / (1 - rRat c)

def totalRat (c : ℕ) : ℚ :=
  693147180559945309418 / 10^21 + (487872000:ℚ)^2 * loopRat c +
  4*487872000*arcRat c + 4*turnRat c

theorem rates_rat (c : ℕ) (hc : Scheduled c) :
    -1 ≤ (c:ℚ)/1000 ∧ 0 < wRat c ∧ 1/wRat c < expLower ((c:ℚ)/1000) ∧
    rRat c < 1 ∧ arcRat c + 4*turnRat c/1320 < 310741/1000000 ∧
    totalRat c ≤ Paper.DepthNumbers.pressure ((c:ℚ)/1000) := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Paper.DepthCount.Walk
