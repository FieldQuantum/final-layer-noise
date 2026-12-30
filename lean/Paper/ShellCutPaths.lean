import Paper.ShellCutDefs
import FinalLayer.LayerInput

/-!
# One support for all crossings

We retain a tuple of swap labels only if each piece has an allowed
output support witnessing every non-idle descendant simultaneously.
The sum over histories pays once for a piece even when many different
allowed supports or Pauli trajectories witness it.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer MeasureTheory
open scoped Classical
noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W] {d r : ℕ}

/-- Positive final Pauli weight gives one initial word for which all
initial nonidentity sites have a descendant in the final support. -/
theorem origin (E : ℕ → Matching W) {c : Word W → ℝ}
    (t : ℕ) (q : Word W) (hq : 0 < evolve E c t q) :
    ∃ p, 0 < c p ∧ ∀ x, p x ≠ 0 → ∃ y ∈ cone E {x} t, q y ≠ 0 := by
  induction t generalizing q with
  | zero =>
    exact ⟨q,hq,fun x hx => ⟨x,rfl,hx⟩⟩
  | succ t ih =>
    rw [evolve] at hq
    have hprev : ∃ p, 0 < evolve E c t p * layerKernel (E t) p q := by
      by_contra! hn
      exact not_le_of_gt hq (sum_nonpos fun p _ => hn p)
    obtain ⟨p,hp⟩ := hprev
    have hk := layer_positive (E t) p q
    have hl : 0 < layerKernel (E t) p q := lt_of_le_of_ne hk fun he => by
      rw [← he,mul_zero] at hp
      exact lt_irrefl _ hp
    obtain ⟨p₀,hp₀,hpath⟩ := ih p (pos_of_mul_pos_left hp hk)
    refine ⟨p₀,hp₀,fun x hx => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hpath x hx
    obtain ⟨z,hz,hz'⟩ := successor_site hl y hy'
    exact ⟨z,⟨y,hy,hz⟩,hz'⟩

def pieces (d : ℕ) (tag : W → Fin r) (φ : W → Point) (J : Fin r → Labels)
    (allow : Fin r → Labels → Prop) (i : Fin r) : Finset (Piece tag i) :=
  univ.filter fun H => Good d (J i) (allow i) (H.val.image φ)

/-- It suffices to know that the non-idle part of each allowed support
is present in the initial Pauli family. -/
def Witness (tag : W → Fin r) (φ : W → Point) (J : Fin r → Labels)
    (allow : Fin r → Labels → Prop) (family : Finset (Finset W)) : Prop :=
  ∀ S ∈ family, ∀ i, ∃ X, allow i X ∧
    ∀ x ∈ X \ J i, ∃ v ∈ S, tag v = i ∧ φ v = x

private theorem good_intro {H : Fin r → Type} [∀ i, Fintype (H i)]
    (allowed : ∀ i, Finset (H i)) (h : ∀ i, H i) (hh : ∀ i, h i ∈ allowed i) :
    h ∈ goodChoices allowed := mem_filter.mpr ⟨mem_univ _,hh⟩

theorem good_of_support (tag : W → Fin r) (φ : W → Point) (J : Fin r → Labels)
    (allow : Fin r → Labels → Prop) (U : Finset W) (marks : Fin r → Set (Set W))
    (family : Finset (Finset W)) (hw : Witness tag φ J allow family)
    (E : ℕ → Matching W) (t : ℕ)
    (inside : ∀ j < t, ∀ a ∈ E j, tag a.1 = tag a.2)
    (speed : ∀ x y : W, y ∈ cone E {x} t → ∀ b,
      Nat.dist (coord b (φ x)) (coord b (φ y)) ≤ d / 2 + 1)
    (q : Word W) (hq : 0 < evolve E (selected U marks family) t q)
    (h : ∀ i, Piece tag i) (hs : 0 < swapCoeff (assemble tag h) q) :
    h ∈ goodChoices (pieces d tag φ J allow) := by
  obtain ⟨p,hp,hpath⟩ := origin E t q hq
  have hf : wordSupport p ∈ family := by
    unfold selected at hp
    split at hp
    · rename_i hmem
      exact hmem.1
    · exact (lt_irrefl _ hp).elim
  have hsub : ∀ x, q x ≠ 0 → x ∈ assemble tag h := by
    unfold swapCoeff at hs
    split at hs
    · assumption
    · exact (lt_irrefl _ hs).elim
  refine good_intro _ _ fun i => mem_filter.mpr ⟨mem_univ _,?_⟩
  obtain ⟨X,hX,hv⟩ := hw _ hf i
  refine ⟨X,hX,fun x hx => ?_⟩
  obtain ⟨v,hv',ht,rfl⟩ := hv x hx
  obtain ⟨y,hy,hy'⟩ := hpath v (mem_filter.mp hv').2
  have htag := cone_tag tag E t inside i {v}
    (fun w h => (congrArg tag (Set.mem_singleton_iff.mp h)).trans ht) y hy
  have hs' : y ∈ (sectionOf tag (assemble tag h) i).val :=
    mem_filter.mpr ⟨hsub y hy', htag⟩
  rw [section_assemble] at hs'
  exact ⟨φ y,mem_image.mpr ⟨y,hs',rfl⟩,speed _ _ hy⟩

/-- The conditional input may be entangled across all retained regions
and the auxiliary register. -/
theorem projected_square {B Ξ D : Type} [Fintype B] [Fintype D]
    [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ : Ξ → Config W → B → ℂ) (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
    (z : D → B → ℝ) (hz : ∀ a b, |z a b| ≤ 1)
    (hi : ∀ a p, Integrable (measuredSquare ψ (z a) p) μ₀)
    (tag : W → Fin r) (φ : W → Point) (J : Fin r → Labels)
    (allow : Fin r → Labels → Prop) (U : Finset W) (marks : Fin r → Set (Set W))
    (family : D → Finset (Finset W)) (hw : ∀ a, Witness tag φ J allow (family a))
    (e : ℕ → W × W) (t : ℕ)
    (proper : ∀ j < t, (e j).1 ≠ (e j).2)
    (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (speed : ∀ x y : W, y ∈ cone (fun j => {e j}) {x} t → ∀ b,
      Nat.dist (coord b (φ x)) (coord b (φ y)) ≤ d / 2 + 1)
    (f : D → ℕ → Word W → ℝ)
    (passes : ∀ a j, j < t → HaarPass {e j} (f a j) (f a (j + 1)))
    (endValue : ∀ a p, f a t p = ∫ u, measuredSquare ψ (z a) p u ∂μ₀)
    (count : (Fintype.card D : ℝ) ≤ ∏ i, (2 : ℝ) ^ (J i).card) :
    (∑ a, ∑ p, selected U marks (family a) p * f a 0 p) ≤
      ∏ i, ((2 : ℝ) ^ (J i).card *
        ∑ H ∈ pieces d tag φ J allow i, localWeight tag U e t i H) := by
  let E := fun j => ({e j} : Matching W)
  let c := fun a => selected U marks (family a)
  let w := localWeight tag U e t
  let allowed := pieces d tag φ J allow
  have edges : ∀ j < t, (e j).1 ≠ (e j).2 ∧ E j = {e j} :=
    fun j hj => ⟨proper j hj,rfl⟩
  have internal : ∀ j < t, ∀ a ∈ E j, tag a.1 = tag a.2 := by
    intro j hj a ha
    rw [mem_singleton.mp ha]
    exact inside j hj
  have expand := separated_expansion tag U e E t edges inside
  have hsum (a : D) : (∑ p, selected U marks (family a) p * f a 0 p) ≤
      ∑ h ∈ goodChoices allowed, ∏ i, w i (h i) := by
    rw [sweep_transport E t (selected U marks (family a)) (f a) (passes a)]
    simp_rw [endValue]
    refine marked_comparison (evolve E (c a) t)
      (fun p => ∫ u, measuredSquare ψ (z a) p u ∂μ₀)
      (fun h => ∏ i, w i (h i)) (fun h => swapCoeff (assemble tag h)) (goodChoices allowed)
      (evolve_nonneg E (fun p => (selected_bound U marks (family a) p).1) t)
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun _ => prod_nonneg fun i _ => local_nonneg tag U e t i _)
      ?_ ?_ (good_of_support tag φ J allow U marks _ (hw a) E t internal speed)
      (fun h _ => integrated_swap ψ hn (z a) (hz a) (hi a) (assemble tag h))
    · intro h q
      dsimp only [swapCoeff]
      split <;> positivity
    · intro q
      exact (evolve_mono E (fun p => (selected_bound U marks (family a) p).2)
        t q).trans (expand q).le
  have htot := sum_le_sum (s := univ) (fun a _ => hsum a)
  rw [sum_const, card_univ, nsmul_eq_mul, choices_product] at htot
  rw [prod_mul_distrib]
  exact htot.trans (mul_le_mul_of_nonneg_right count (prod_nonneg fun i _ =>
    sum_nonneg fun _ _ => local_nonneg tag U e t i _))

end
end Paper.ShellCut
