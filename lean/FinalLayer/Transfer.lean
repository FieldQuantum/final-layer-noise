import FinalLayer.Forward
import FinalLayer.GateUpdate

/-! The local swap kernel computed by the Haar twirl, and the trace
test which is dual to it. A swap configuration is its set of black sites. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


abbrev TestFn := Labels → ℝ
abbrev SwapLaw := TestFn → ℝ

def black (e : Edge) (S : Labels) := insert e.1 (insert e.2 S)
def white (e : Edge) (S : Labels) := (S.erase e.1).erase e.2

def gateStep (e : Edge) (f : TestFn) (S : Labels) : ℝ :=
  if e.1 ∈ S ↔ e.2 ∈ S then f S else 2/5 * (f (white e S) + f (black e S))

def newSite (x : Point) (f : TestFn) (S : Labels) : ℝ := 2/3 * (f S + f (insert x S))

def matchFactor (S Y : Labels) (x : Point) : ℝ :=
  if x ∈ S ↔ x ∈ Y then 1 else 1/2

def overlap (V Y S : Labels) : ℝ := ∏ x ∈ V, matchFactor S Y x

theorem haar_step [MeasurableSpace (Gate EdgeSpace)] [MeasurableMul₂ (Gate EdgeSpace)]
    {μ : Measure (Gate EdgeSpace)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F : MatrixTest EdgeSpace) (hi : ∀ p, Integrable (probe F (pauli2 p)) μ)
    (e : Edge) (S : Labels) (f : TestFn)
    (hw : f (white e S) = F 1) (hb : f (black e S) = F (copySwap EdgeSpace))
    (he : ¬(e.1 ∈ S ↔ e.2 ∈ S)) :
    gateStep e f S = ∫ U, F (rotateCopies U (wireSwap (decide (e.1 ∈ S)))) ∂μ := by
  rw [gateStep,if_neg he,hw,hb,haar_swap_update F hi]

theorem haar_new [MeasurableSpace (Gate Qubit)] [MeasurableMul₂ (Gate Qubit)]
    {μ : Measure (Gate Qubit)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (F : MatrixTest Qubit) (hi : ∀ p, Integrable (probe F (pauli p)) μ)
    (x : Point) (S : Labels) (f : TestFn)
    (hw : f S = F 1) (hb : f (insert x S) = F (copySwap Qubit)) :
    newSite x f S = F 1 + (∫ U, probe F (pauli 3) U ∂μ) := by
  rw [newSite,hw,hb,haar_qubit F hi _ (by decide)]
  ring

theorem overlap_symm (V S Y : Labels) : overlap V Y S = overlap V S Y := by
  apply prod_congr rfl
  intro x _
  simp only [matchFactor,iff_comm]

theorem overlap_insert (V S Y : Labels) (x : Point) (hx : x ∉ V) :
    overlap (insert x V) Y S = matchFactor S Y x * overlap V Y S := by
  exact prod_insert hx

theorem overlap_skip (V S Y : Labels) (x : Point) (hx : x ∉ V) :
    overlap V Y (insert x S) = overlap V Y S := by
  apply prod_congr rfl
  intro y hy
  simp only [matchFactor,mem_insert,show y ≠ x from ne_of_mem_of_not_mem hy hx,false_or]

theorem new_overlap (V S Y : Labels) (x : Point) (hx : x ∉ V) (hs : S ⊆ V) :
    newSite x (overlap (insert x V) Y) S = overlap V Y S := by
  have hn : x ∉ S := fun h => hx (hs h)
  rw [newSite,overlap_insert V S Y x hx,overlap_insert V _ Y x hx,overlap_skip V S Y x hx]
  by_cases hy : x ∈ Y <;> simp [matchFactor,hy,hn] <;> ring

theorem overlap_slice (V S Y : Labels) (e : Edge) (h₁ : e.1 ∈ V) (h₂ : e.2 ∈ V)
    (hne : e.1 ≠ e.2) :
    overlap V Y S =
      matchFactor S Y e.1 * (matchFactor S Y e.2 * overlap (white e V) Y S) := by
  have he := mem_erase.mpr ⟨hne.symm,h₂⟩
  unfold overlap white
  rw [← Finset.mul_prod_erase _ _ h₁,← Finset.mul_prod_erase _ _ he]

theorem white_ignore (V S Y : Labels) (e : Edge) :
    overlap (white e V) Y (white e S) = overlap (white e V) Y S := by
  apply prod_congr rfl
  intro x hx
  obtain ⟨h₂,hx⟩ := mem_erase.mp hx
  obtain ⟨h₁,_⟩ := mem_erase.mp hx
  simp [matchFactor,white,h₁,h₂]

theorem black_ignore (V S Y : Labels) (e : Edge) :
    overlap (white e V) Y (black e S) = overlap (white e V) Y S := by
  apply prod_congr rfl
  intro x hx
  obtain ⟨h₂,hx⟩ := mem_erase.mp hx
  obtain ⟨h₁,_⟩ := mem_erase.mp hx
  simp [matchFactor,black,h₁,h₂]

set_option maxHeartbeats 800000 in
theorem dual_gate (V S Y : Labels) (e : Edge) (h₁ : e.1 ∈ V) (h₂ : e.2 ∈ V)
    (hne : e.1 ≠ e.2) :
    gateStep e (overlap V Y) S = gateStep e (overlap V S) Y := by
  simp only [gateStep,overlap_slice V _ _ e h₁ h₂ hne,white_ignore,black_ignore,
    overlap_symm (white e V) Y S]
  by_cases hA : e.1 ∈ S <;> by_cases hB : e.2 ∈ S <;>
    by_cases hC : e.1 ∈ Y <;> by_cases hD : e.2 ∈ Y <;>
    simp [matchFactor,hA,hB,hC,hD,white,black,hne,hne.symm] <;> ring

theorem overlap_dist (V S Y : Labels) (hS : S ⊆ V) (hY : Y ⊆ V) :
    overlap V Y S = (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card := by
  let D := (S \ Y) ∪ (Y \ S)
  have hd : D ⊆ V := union_subset (sdiff_subset.trans hS) (sdiff_subset.trans hY)
  have hh (x : Point) : x ∈ D ↔ ¬(x ∈ S ↔ x ∈ Y) := by
    simp only [D,mem_union,mem_sdiff]
    tauto
  have hz : (∏ x ∈ D, matchFactor S Y x) = overlap V Y S := by
    apply prod_subset hd
    intro x _ hn
    rw [matchFactor,if_pos (not_not.mp (mt (hh x).mpr hn))]
  rw [← hz]
  exact (prod_congr rfl (fun x hx => if_neg ((hh x).mp hx))).trans (Finset.prod_const _)

end
end FinalLayer
