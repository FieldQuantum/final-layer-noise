import Paper.RouteLogBitsUniform
import Paper.ReviewTensorMask
import Paper.ReviewTensorChoices
import Paper.ArticleWindow

/-!
# The shared mask coupling on the actual bit program

In the depolarizing branch the first array chooses the mask. Agreement
preserves the final output simultaneously for every second array, which
supplies one retained draw or one fair replacement at each site.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
open Finset MeasureTheory Paper.Circuit Paper.CycleCircuit Paper.ReviewTensor
open Paper.OracleInput (Dyad bits)
open Paper.LabelWords (empirical)
open Paper.CyclePrecision (Raw Available Supplied wire build ticketsFor)
open Paper.ReadoutSeeds (mask complete queries)
open Paper.ArticleWindow (filled retained)

variable {σ : ℕ → Fin 4} {L d A m w : ℕ} {U : Gates σ L d}
  {z : Raw σ L d} {a : Dyad} {γ ε : ℝ}

theorem flags_digits (t b : ℕ) {u : Site L → ℝ} (hu : ∀ i, u i ∈ Set.Ico (0:ℝ) 1) :
    flags ((t:ℝ)/2^b) u = mask t (words (Site L) b (digits b u)) := by
  ext i
  simp only [flags,mask,mem_filter,mem_univ,true_and]
  rw [← cell_floor (prefix_cell b hu i),
    Nat.floor_lt (mul_nonneg (hu i).1 (by positivity)),lt_div_iff₀ (by positivity)]

/-- The adaptive retained sweep uses one block per retained site.
An empty retained set has exactly one possible input. -/
theorem retained_bits (hz : Available U A m z) (T : Finset (Site L)) (hw : w ≤ L) :
    let b := bits (L*L) m
    Fintype.card (Blocks (↥T) b) = 2^(T.card*b) ∧
    empirical (fun r : Blocks (↥T) b => (retained A m w z T (words _ b r)).1) =
      (OracleInput.rule (build (wire A m z)) b).law T w := by
  intro b
  refine ⟨by rw [blocks_card,Fintype.card_coe],?_⟩
  have h := ArticleWindow.before_eq hz hw T
  rw [CyclePrecision.stage_eq] at h
  exact (block_law (b := b) (fun s => (retained A m w z T s).1)).trans h

/-- In addition to both marginal laws, the same event of mass at most
ε/16 covers a mask mismatch or failure of agreement on any later tape. -/
theorem mask_run (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hg : γ ∈ Set.Icc (0:ℝ) 1) (h : Supplied U γ A m z a) (hw : w ≤ L) :
    let b := bits (L*L) m
    let μ := independent (Site L)
    let t := ticketsFor L A m a
    let C := fun r : Blocks (Site L) b => mask t (words _ b r)
    let H := fun S r => complete (queries (build (wire A m z))) w (2^b/2) S (words _ b r)
    let K := fun r s => (filled A m w z a (pack L b (r,s))).1
    law μ (flags γ) = FinalLayer.maskWeight γ ∧
    law μ (fun u => C (digits b u)) = empirical C ∧
    empirical (fun r : Tape L b => K r.1 r.2) = ArticleWindow.after A m w z a ∧
    μ.real {u | flags γ u ≠ C (digits b u) ∨
      ∃ s, H (flags γ u) s ≠ K (digits b u) s} ≤ ε/16 := by
  intro b μ t C H K
  have ht : t ≤ 2^b := OracleInput.clip_le _ _
  have hk (r s) : K r s = H (C r) s :=
    CycleColumns.bitFromInput_eq h.answers hw ht (Nat.div_le_self _ _) (pack L b (r,s))
  obtain ⟨hLaw,hE⟩ := shared_run (flags γ) (flags ((t:ℝ)/2^b)) C H K
    (fun _ hu => flags_digits t b hu) hk
  refine ⟨flags_law hg,hLaw,fair_law (fun r => (filled A m w z a r).1),?_⟩
  rw [hE]
  have hf : (t:ℝ)/2^b ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,OracleInput.fraction_le ht⟩
  have hn := Nat.mul_pos hL hL
  have hd : |γ - (t:ℝ)/2^b| ≤ ε/(16*↑(L*L)) := by
    unfold t
    rw [h.ticket_eq]
    exact (OracleInput.clip_error hg.1 hg.2 h.noise.quantized).trans (grid_error hn he hm)
  obtain ⟨_,hs,heq⟩ := mask_coupling (V := Site L) hg hf
  refine (hs.trans_eq heq).trans ?_
  rw [show Fintype.card (Site L) = L*L by simp [Site]]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  field_simp
  ring

end Paper.RouteLogBits
