import Paper.ShellCutConditional

/-!
# The restricted coefficient inequality in S11

For a fixed idle pattern, retain every swap label containing the support
of a positive restricted Pauli coefficient. This restriction is made
before evaluating on a joint cut state. The set can be enlarged to
the geometrically admissible labels without counting choices of words.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer MeasureTheory
open scoped Classical
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {r d : ℕ}

/-- The set R for one idle pattern, using the input-side coefficients. -/
def retainedLabels (c : Word W → ℝ) : Finset (Finset W) :=
  univ.filter fun H => ∃ p, 0 < c p ∧ wordSupport p ⊆ H

theorem mem_retainedLabels (c : Word W → ℝ) (H : Finset W) :
    H ∈ retainedLabels c ↔ ∃ p, 0 < c p ∧ wordSupport p ⊆ H := by
  simp [retainedLabels]

theorem coeff_indicator (H : Finset W) (q : Word W) :
    swapCoeff H q = if wordSupport q ⊆ H then (1/2:ℝ)^H.card else 0 := by
  have h : wordSupport q ⊆ H ↔ ∀ x, q x ≠ 0 → x ∈ H := by
    exact ⟨fun hs x hx => hs (mem_filter.mpr ⟨mem_univ x,hx⟩),
      fun hs x hx => hs x (mem_filter.mp hx).2⟩
  simp only [swapCoeff,h]

theorem flow_nonneg (U : Finset W) (e : ℕ → W × W) (t : ℕ) (H : Finset W) :
    0 ≤ swapFlow U e t H := by
  induction t generalizing H with
  | zero =>
    rw [swapFlow, seed_value]
    split <;> positivity
  | succ t ih =>
    rw [swapFlow]
    refine sum_nonneg fun S _ => mul_nonneg (ih S) ?_
    simp only [labelWeight,moveSwap]
    split_ifs <;> norm_num

/-- When the restricted coefficient is positive, its enlarged
coefficient loses no terms under restriction to R. -/
theorem positive_full_mass {c : Word W → ℝ} {q : Word W} (hq : 0 < c q)
    (w : Finset W → ℝ) :
    ∑ H ∈ retainedLabels c, w H * swapCoeff H q = ∑ H, w H * swapCoeff H q := by
  refine sum_subset (subset_univ _) fun H _ hH => ?_
  have h : ¬wordSupport q ⊆ H := fun hs => hH ((mem_retainedLabels _ _).mpr ⟨q,hq,hs⟩)
  rw [coeff_indicator,if_neg h,mul_zero]

theorem restricted_bound (U : Finset W) (e : ℕ → W × W) (t : ℕ)
    (he : ∀ j < t, (e j).1 ≠ (e j).2) {c : Word W → ℝ}
    (hc : ∀ p, c p ≤ relaxed U p) (q : Word W) :
    let b := evolve (fun j => {e j}) c t
    b q ≤ ∑ H ∈ retainedLabels b, swapFlow U e t H * swapCoeff H q := by
  intro b
  rcases le_or_gt (b q) 0 with hq|hq
  · refine hq.trans (sum_nonneg fun H _ => mul_nonneg (flow_nonneg _ _ _ _) ?_)
    unfold swapCoeff
    split <;> positivity
  rw [positive_full_mass hq]
  exact (evolve_mono _ hc t q).trans_eq
    (flow_basis U _ e t (fun j hj => ⟨he j hj,rfl⟩) q)

/-- The displayed pointwise bound, before any trace pairing. -/
theorem coefficient_bound (U : Finset W) (e : ℕ → W × W) (t : ℕ)
    (he : ∀ j < t, (e j).1 ≠ (e j).2) (marks : Fin r → Set (Set W))
    (family : Finset (Finset W)) (q : Word W) :
    let c := evolve (fun j => {e j}) (selected U marks family) t
    0 ≤ c q ∧ c q ≤ ∑ H ∈ retainedLabels c,
      if wordSupport q ⊆ H then (1/2:ℝ)^H.card * swapFlow U e t H else 0 := by
  intro c
  refine ⟨evolve_nonneg _ (fun p => (selected_bound U marks family p).1) _ _,?_⟩
  refine (restricted_bound U e t he (fun p => (selected_bound U marks family p).2) q).trans_eq ?_
  refine sum_congr rfl fun H _ => ?_
  rw [coeff_indicator]
  split <;> simp only [mul_zero,mul_comm]

/-- Every retained label comes from a single initial Pauli word. The
same word supplies a descendant for every occupied output site. -/
theorem retained_origin (E : ℕ → Matching W) (t : ℕ) (U : Finset W)
    (marks : Fin r → Set (Set W)) (family : Finset (Finset W)) (H : Finset W)
    (hH : H ∈ retainedLabels (evolve E (selected U marks family) t)) :
    ∃ p q, wordSupport p ∈ family ∧ 0 < selected U marks family p ∧
      0 < evolve E (selected U marks family) t q ∧ wordSupport q ⊆ H ∧
      ∀ x ∈ wordSupport p, ∃ y ∈ cone E {x} t, y ∈ H := by
  obtain ⟨q,hq,hsub⟩ := (mem_retainedLabels _ _).mp hH
  obtain ⟨p,hp,hpath⟩ := origin E t q hq
  have hf : wordSupport p ∈ family := by
    unfold selected at hp
    split at hp
    · exact And.left ‹wordSupport p ∈ family ∧ _›
    · exact (lt_irrefl _ hp).elim
  refine ⟨p,q,hf,hp,hq,hsub,?_⟩
  intro x hx
  obtain ⟨y,hy,hq'⟩ := hpath x (mem_filter.mp hx).2
  exact ⟨y,hy,hsub (mem_filter.mpr ⟨mem_univ _,hq'⟩)⟩

theorem retained_good (tag : W → Fin r) (φ : W → Point) (J : Fin r → Labels)
    (allow : Fin r → Labels → Prop) (U : Finset W) (marks : Fin r → Set (Set W))
    (family : Finset (Finset W)) (hw : Witness tag φ J allow family)
    (E : ℕ → Matching W) (t : ℕ)
    (inside : ∀ j < t, ∀ a ∈ E j, tag a.1 = tag a.2)
    (speed : ∀ x y : W, y ∈ cone E {x} t → ∀ b,
      Nat.dist (coord b (φ x)) (coord b (φ y)) ≤ d / 2 + 1)
    (H : Finset W) (hH : H ∈ retainedLabels (evolve E (selected U marks family) t)) :
    sectionOf tag H ∈ goodChoices (pieces d tag φ J allow) := by
  obtain ⟨q,hq,hsub⟩ := (mem_retainedLabels _ _).mp hH
  apply good_of_support tag φ J allow U marks family hw E t inside speed q hq
  rw [assemble_sections,coeff_indicator,if_pos hsub]
  positivity

/-- Restricting to R is at least as strong as keeping all the
individually admissible local labels. -/
theorem retained_mass (tag : W → Fin r) (U : Finset W) (e : ℕ → W × W)
    (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (c : Word W → ℝ) (allowed : ∀ i, Finset (Piece tag i))
    (ha : ∀ H ∈ retainedLabels c, sectionOf tag H ∈ goodChoices allowed) :
    (∑ H ∈ retainedLabels c, swapFlow U e t H) ≤
      ∏ i, ∑ S ∈ allowed i, localWeight tag U e t i S := by
  have hs := independent_flow tag U e t inside
    (fun H => if H ∈ retainedLabels c then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  rw [hs,← choices_product]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ =>
    prod_nonneg fun i _ => local_nonneg tag U e t i (h i))
  intro h hh
  have hmem := ha _ (mem_filter.mp hh).2
  have he : sectionOf tag (assemble tag h) = h :=
    section_assemble tag h
  rwa [he] at hmem

/-- The R-restricted mass bounds the expectation for any normalized
joint input, including a purifying register. -/
theorem retained_input {B Ξ : Type} [Fintype B] [MeasurableSpace Ξ]
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀] (ψ : Ξ → Config W → B → ℂ)
    (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1) (z : B → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (hi : ∀ q, Integrable (measuredSquare ψ z q) μ₀)
    (U : Finset W) (e : ℕ → W × W) (t : ℕ) (he : ∀ j < t, (e j).1 ≠ (e j).2)
    {c : Word W → ℝ} (hc : ∀ p, c p ≤ relaxed U p) :
    let b := evolve (fun j => {e j}) c t
    (∑ q, b q * (∫ u, measuredSquare ψ z q u ∂μ₀)) ≤
      ∑ H ∈ retainedLabels b, swapFlow U e t H := by
  intro b
  have hb (q : Word W) := restricted_bound U e t he hc q
  refine (sum_le_sum (s := univ) fun q _ => mul_le_mul_of_nonneg_right (hb q)
    (integral_nonneg fun _ => sq_nonneg _)).trans ?_
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun H _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (flow_nonneg U e t H) (integrated_swap ψ hn z hz hi H)

namespace Cut
open Paper.Circuit Paper.CircuitDisintegration Paper.CycleCircuit Paper.LocalGeometry

variable {σ : ℕ → Fin 4} {L : ℕ} (C : Cut σ L d) (M : Finset (Site L))
  (keep : Finset ↥(C.allowed ∩ M) → Prop) (h : Nonempty C.Wire)

/-- The idle pattern fixes the support family. The extra mark filter is
empty since every stop and hit constraint is already part of keep. -/
def inputCoeff (a : C.Pattern M) : Word C.Wire → ℝ :=
  evolve (fun j => {C.edge h j})
    (selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a))
    C.activeList.length

theorem inputCoeff_bound (a : C.Pattern M) (q : Word C.Wire) :
    let c := C.inputCoeff M keep h a
    0 ≤ c q ∧ c q ≤ ∑ H ∈ retainedLabels c,
      if wordSupport q ⊆ H then
        (1/2:ℝ)^H.card * swapFlow C.relaxedSites (C.edge h) C.activeList.length H else 0 :=
  coefficient_bound _ _ _ (C.edge_proper h) (fun _ : Fin 0 => ∅) _ q

/-- R is kept exact in the first moment bound. No admissible input
word and no retained swap history is counted with a witness multiplicity. -/
theorem retained_first_moment :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep))) ^ 2 ≤
      ∑ a : C.Pattern M, ∑ H ∈ retainedLabels (C.inputCoeff M keep h a),
        swapFlow C.relaxedSites (C.edge h) C.activeList.length H := by
  obtain ⟨Ξ, _, μ₀, _, ψ, hn, hm, hb⟩ := C.conditional_twirl M keep 0
  refine hb.trans (sum_le_sum fun a _ => ?_)
  let E := fun j => ({C.edge h j} : Matching C.Wire)
  let c := selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a)
  let f := heisAvg μ₀ ψ (C.sign M a) C.activeList
  have hp : ∀ j, j < C.activeList.length → HaarPass (E j) (f j) (f (j+1)) := by
    intro j hj
    rw [show E j = {C.edge h j} by rfl,edge,dif_pos hj]
    exact heisAvg_haarPass μ₀ ψ hn hm _ (C.sign_bound M a) C.activeList C.active_proper j hj
  rw [sweep_transport E C.activeList.length c f hp]
  have hend (p) : f C.activeList.length p = ∫ u, measuredSquare ψ (C.sign M a) p u ∂μ₀ :=
    heisAvg_end μ₀ ψ _ _ _
  simp_rw [hend]
  exact retained_input μ₀ ψ hn (C.sign M a) (C.sign_bound M a)
    (measuredSquare_integrable μ₀ ψ hn hm _ (C.sign_bound M a))
    C.relaxedSites (C.edge h) _ (C.edge_proper h)
    (fun p => (selected_bound _ _ _ p).2)


theorem inputCoeff_eq (a : C.Pattern M) (r : ℕ) :
    C.inputCoeff M keep h a =
      evolve (fun j => {C.edge h j})
        (selected C.relaxedSites (fun _ : Fin r => ∅) (C.family M keep a))
        C.activeList.length := by
  have hs : selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a) =
      selected C.relaxedSites (fun _ : Fin r => ∅) (C.family M keep a) := by
    funext p
    simp [selected,hitsAll]
  rw [inputCoeff,hs]

/-- The exact restricted mass for a given pattern is bounded by the
product over boxes. Cross-box correlations in the family are allowed. -/
theorem pattern_mass (a : C.Pattern M) (tag : C.Wire → Fin r)
    (J : Fin r → Labels) (allow : Fin r → Labels → Prop)
    (hw : Witness tag C.point J allow (C.family M keep a))
    (inside : ∀ j < C.activeList.length, tag (C.edge h j).1 = tag (C.edge h j).2)
    (speed : ∀ x y : C.Wire, y ∈ cone (fun j => {C.edge h j}) {x} C.activeList.length → ∀ b,
      Nat.dist (coord b (C.point x)) (coord b (C.point y)) ≤ d / 2 + 1) :
    (∑ H ∈ retainedLabels (C.inputCoeff M keep h a),
      swapFlow C.relaxedSites (C.edge h) C.activeList.length H) ≤
      ∏ i, ∑ S ∈ pieces d tag C.point J allow i,
        localWeight tag C.relaxedSites (C.edge h) C.activeList.length i S := by
  rw [C.inputCoeff_eq M keep h a r]
  refine retained_mass tag _ _ _ inside _ _ ?_
  apply retained_good tag C.point J allow _ _ _ hw _ _ _ speed
  intro j hj b hb
  rw [mem_singleton.mp hb]
  exact inside j hj

end Cut

end
end Paper.ShellCut
