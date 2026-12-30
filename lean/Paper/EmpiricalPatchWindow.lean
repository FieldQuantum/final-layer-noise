import Paper.EmpiricalPatchMasks

/-!
# SM S9. Patch-wise windows in physical row order

An injection locates each patch wire on a square grid, allowing gaps,
irregular patches and rectangular layouts. We prove the patch product of
conditionals equals the concrete grid sampler with the other sites unused.
All probabilities may be obtained directly from the smaller patch state.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.MainTheorems
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}

def place (e : X ↪ Site L) (x : X → Bool) : Site L → Bool :=
  Function.extend e x (fun _ => false)

omit [DecidableEq X] [Fintype X] in
theorem place_apply (e : X ↪ Site L) (x : X → Bool) (i : X) : place e x (e i) = x i :=
  e.injective.extend_apply x _ i

def embedded (e : X ↪ Site L) (P : (X → Bool) → ℝ) (y : Site L → Bool) : ℝ :=
  ∑ x, if place e x = y then P x else 0

theorem embedded_nonneg (e : X ↪ Site L) {P : (X → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ P x) (y : Site L → Bool) : 0 ≤ embedded e P y :=
  sum_nonneg fun _ _ => by split; exact hp _; exact le_rfl

theorem embedded_sum (e : X ↪ Site L) {P : (X → Bool) → ℝ}
    (hs : ∑ x, P x = 1) : ∑ y, embedded e P y = 1 := by
  unfold embedded
  rw [sum_comm]
  simp [hs]

theorem embedded_event (e : X ↪ Site L) (P : (X → Bool) → ℝ)
    (G : (Site L → Bool) → Prop) [DecidablePred G] :
    (∑ y ∈ univ.filter G, embedded e P y) = ∑ x ∈ univ.filter (fun x => G (place e x)), P x := by
  unfold embedded
  rw [sum_comm]
  simp [sum_filter]

omit [Fintype X] [DecidableEq X] in
theorem agree_embed (e : X ↪ Site L) (A : Finset X) (y : Site L → Bool) (x : X → Bool) :
    agreeOn (A.map e) y (place e x) ↔ agreeOn A (y ∘ e) x := by
  simp [agreeOn,place_apply]

theorem conditional_embed (e : X ↪ Site L) (P : (X → Bool) → ℝ) (A : Finset X)
    (i : X) (y : Site L → Bool) (b : Bool) :
    condBitOn (embedded e P) (A.map e) (e i) y b = condBitOn P A i (y ∘ e) b := by
  simp only [condBitOn,condFalseOn,marginalOn,embedded_event,agree_embed,place_apply]

def sites (e : X ↪ Site L) (T : Finset X) : ↥T ≃ ↥(T.map e) :=
  Equiv.ofBijective (fun i => ⟨e i,mem_map_of_mem e i.property⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · rintro ⟨j,hj⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact ⟨⟨i,hi⟩,rfl⟩)

def relabel (e : X ↪ Site L) (T : Finset X) : (↥T → Bool) ≃ (↥(T.map e) → Bool) :=
  Equiv.arrowCongr (sites e T) (Equiv.refl Bool)

omit [Fintype X] in
theorem pad_relabel (e : X ↪ Site L) (T : Finset X) (z : ↥T → Bool) :
    pad (T.map e) (relabel e T z) ∘ e = pad T z := by
  funext i
  by_cases hi : i ∈ T
  · rw [Function.comp_apply,pad,dif_pos (mem_map_of_mem e hi),pad,dif_pos hi]
    change z ((sites e T).symm (sites e T ⟨i,hi⟩)) = _
    rw [Equiv.symm_apply_apply]
  · simp [pad,hi]

def window (e : X ↪ Site L) (T : Finset X) (w : ℕ) (i : X) :=
  T.filter fun j => e j ∈ windowOf w (e i)

omit [DecidableEq X] [Fintype X] in
theorem window_iff (e : X ↪ Site L) (T : Finset X) (w : ℕ) (i j : X) :
    j ∈ window e T w i ↔ j ∈ T ∧
      (rowMajor L).symm (e j) < (rowMajor L).symm (e i) ∧ (e i).1.val ≤ (e j).1.val+w := by
  simp [window,windowOf,pastOf]

omit [DecidableEq X] [Fintype X] in
theorem window_map (e : X ↪ Site L) (T : Finset X) (w : ℕ) (i : X) :
    (window e T w i).map e = retainedWindow (T.map e) w (e i) := by
  ext a
  simp only [window,retainedWindow,mem_inter,mem_map,mem_filter]
  constructor
  · rintro ⟨j,⟨hj,h⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,h⟩
  · rintro ⟨⟨j,hj,rfl⟩,h⟩
    exact ⟨j,⟨hj,h⟩,rfl⟩

def proposal (P : (X → Bool) → ℝ) (e : X ↪ Site L) (T : Finset X) (w : ℕ)
    (z : ↥T → Bool) : ℝ :=
  ∏ i ∈ T, condBitOn P (window e T w i) i (pad T z) (pad T z i)

theorem proposal_eq (P : (X → Bool) → ℝ) (e : X ↪ Site L) (T : Finset X) (w : ℕ)
    (z : ↥T → Bool) :
    proposal P e T w z = rowSampler (embedded e P) (T.map e) w (relabel e T z) := by
  rw [rowSampler, prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [← window_map, conditional_embed,pad_relabel]
  exact congrArg _ (congrFun (pad_relabel e T z).symm i)

theorem proposal_nonneg {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (e : X ↪ Site L)
    (T : Finset X) (w : ℕ) (z : ↥T → Bool) : 0 ≤ proposal P e T w z := by
  rw [proposal_eq]
  exact rowSampler_nonneg (embedded_nonneg e hp) _ _ _

theorem proposal_sum {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (w : ℕ) : ∑ z, proposal P e T w z = 1 := by
  simp_rw [proposal_eq]
  rw [Equiv.sum_comp (relabel e T)]
  exact rowSampler_sum_one (embedded_nonneg e hp) (embedded_sum e hs) _ _


theorem embedded_marginal (P : (X → Bool) → ℝ) (e : X ↪ Site L) (T : Finset X)
    (z : ↥T → Bool) :
    marginalDist (embedded e P) (T.map e) (relabel e T z) = marginalDist P T z := by
  simp only [marginalDist,marginalOn,embedded_event,agree_embed,pad_relabel]

/-- A patch whose retained sites span at most w row gaps has its full
history for every query. Sites in the same row still use only its prefix. -/
theorem no_omission {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (w : ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, (e i).1.val ≤ (e j).1.val+w) :
    proposal P e T w = marginalDist P T := by
  funext z
  rw [proposal_eq,← embedded_marginal P e T z,
    ← hybridDist_full (embedded_nonneg e hp) (embedded_sum e hs) _ w]
  refine prod_congr rfl fun a ha => ?_
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  have hw : retainedWindow (T.map e) w (e i) = T.map e ∩ pastOf (e i) := by
    ext b
    simp only [retainedWindow,windowOf,mem_inter,mem_filter]
    constructor
    · exact fun hb => ⟨hb.1,hb.2.1⟩
    · rintro ⟨hb,hp'⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨mem_map_of_mem e hj,hp',h i hi j hj⟩
  rw [if_pos ((rowMajor L).symm (e i)).2,hw]

end
end Paper.Empirical.Patch
