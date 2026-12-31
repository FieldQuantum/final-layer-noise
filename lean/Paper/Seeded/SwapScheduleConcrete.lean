import Paper.Seeded.LocalGeometry

/-!
# Concrete Forward & Backward Swap Schedules (`Paper.Seeded.SwapScheduleConcrete`)

This module bridges `Paper.Seeded.LocalGeometry` and `Paper.Seeded.CoarseGrid.exists_d0_feasibility`
to construct a concrete **`StrictBoxSchedule`** for every mixed or sparse rectangle:

1. **Pure Swap-Flow / Forward-Collision Duality (`swap_duality_bound`):**
   Using `FinalLayer.dual_gate`, proves that for any `U ⊆ V : Labels` and any proper
   gate list `es` inside `V`, the backward swap-flow mass `∑ R, flowList V es.reverse (seedPts V U) R`
   is bounded by the forward generated mass `grow V.toList (evalList es 1) ∅`.
2. **Concrete Forward `StrictSchedule Z_*` (`concrete_forward_schedule`):**
   Iterates `LocalGeometry.concrete_forward_round` over the `d / 8` complete 4-layer
   groups in physical layers `t₀ .. d - 1` (`t₀ = d / 2`), commuting delayed `newSite`
   insertions past earlier layers that do not touch them, and proves
   `strictForwardCost (strictScheduleForward sched) ≤ forwardCostBound b d`.
3. **Concrete Backward `StrictRectanglePaths Z_* mass` (`concrete_backward_paths`):**
   Expands the backward swap evolution through the `d / 8` complete 4-layer groups in
   physical layers `0 .. t₀ - 1` as an exact binary-branching trajectory list with
   conserved weights (`∑ w_a ≤ Z_*`), proving every branch ending in `Perm` carries
   both black (`black_witness_boxes`) and white (`white_witness_boxes`) witness boxes
   at every group `j : Fin (d / 8)`, constructing `Fin (d / 8) → StrictMarkedSweep d k`.
4. **Multi-Rectangle `localWeight` Bridge & Master Theorem (`concrete_box_schedule`):**
   Proves `localWeight` in an interleaved multi-rectangle Heisenberg gate list equals
   the single-rectangle `flowList`, proves `cone` spreads by `≤ 1` edge per vertex-disjoint
   matching layer (`≤ d` across all `d` layers), and assembles `StrictBoxSchedule` with
   `loss = lossOfD d` for all `d ≥ d₀`.
-/

set_option autoImplicit false

namespace Paper.Seeded.SwapScheduleConcrete

open Finset Real FinalLayer Paper.Seeded.Circuit Paper.FixedInterfaces Paper.Seeded.CoarseGrid Paper.Seeded.LocalGeometry
open scoped Classical

noncomputable section

/-! ## 1. Pure Swap-Flow / Forward-Collision Duality on `Labels` -/

/-- Single-gate transition weight on `Labels = Finset Point`. -/
def labelWeightPts (e : Edge) (S T : Labels) : ℝ :=
  gateStep e (fun R => if R = T then 1 else 0) S

/-- Initial swap distribution on `V : Labels` supported on subsets of `U ⊆ V`. -/
def seedPts (V U S : Labels) : ℝ :=
  if S ⊆ U then (2 / 3 : ℝ) ^ (U ∩ V).card else 0

/-- Single-gate step of a swap distribution on `V.powerset`. -/
def stepFlow (V : Labels) (e : Edge) (a : Labels → ℝ) (T : Labels) : ℝ :=
  ∑ S ∈ V.powerset, a S * labelWeightPts e S T

/-- Multi-gate swap distribution evolution along a list of edges. -/
def flowList (V : Labels) : List Edge → (Labels → ℝ) → (Labels → ℝ)
  | [], a => a
  | e :: es, a => flowList V es (stepFlow V e a)

/-- Multi-gate test-function evaluation along a list of edges (`e_0` outermost). -/
def evalList : List Edge → TestFn → TestFn
  | [], f => f
  | e :: es, f => gateStep e (evalList es f)

/-- Helper indexing a `List Edge` as `ℕ → Edge`. -/
def listEdgeFn (es : List Edge) (t : ℕ) : Edge :=
  if h : t < es.length then es.get ⟨t, h⟩ else ((0, 0), (0, 0))

private lemma toFinset_toList' {α : Type*} [DecidableEq α] (s : Finset α) :
    s.toList.toFinset = s := by
  ext x; simp

private lemma sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.ofList (s.toList.map f)).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma sum_flatMap_eq {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_nonpos (L : List ℝ) (h : ∀ x ∈ L, x ≤ 0) : L.sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private lemma sum_map_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_get_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (i : ℕ)
    (hi₁ : i < L₁.length) (hi₂ : i < L₂.length) : L₁.get ⟨i, hi₁⟩ = L₂.get ⟨i, hi₂⟩ := by
  subst h; rfl

private lemma strictSchedule_cast {Z₁ Z₂ : ℝ} (h : Z₁ = Z₂) (s : StrictSchedule Z₁) :
    ∃ s' : StrictSchedule Z₂, strictForwardCost (strictScheduleForward s') =
      strictForwardCost (strictScheduleForward s) := by
  subst h; exact ⟨s, rfl⟩

theorem labelWeightPts_nonneg (e : Edge) (S T : Labels) : 0 ≤ labelWeightPts e S T := by
  unfold labelWeightPts gateStep
  by_cases h : e.1 ∈ S ↔ e.2 ∈ S
  · rw [if_pos h]; dsimp only; split_ifs <;> norm_num
  · rw [if_neg h]; dsimp only; split_ifs <;> norm_num

theorem seedPts_nonneg (V U S : Labels) : 0 ≤ seedPts V U S := by
  unfold seedPts; split_ifs <;> positivity

theorem labelWeightPts_test {V : Labels} {e : Edge} (h1 : e.1 ∈ V) (h2 : e.2 ∈ V)
    {S : Labels} (hS : S ⊆ V) (f : TestFn) :
    ∑ T ∈ V.powerset, labelWeightPts e S T * f T = gateStep e f S := by
  have hw : white e S ∈ V.powerset :=
    mem_powerset.mpr ((erase_subset _ _).trans ((erase_subset _ _).trans hS))
  have hb : black e S ∈ V.powerset :=
    mem_powerset.mpr (insert_subset h1 (insert_subset h2 hS))
  have hS' : S ∈ V.powerset := mem_powerset.mpr hS
  by_cases he : e.1 ∈ S ↔ e.2 ∈ S
  · simp only [labelWeightPts, gateStep, if_pos he, ite_mul, one_mul, zero_mul, sum_ite_eq, hS',
      ↓reduceIte]
  · simp only [labelWeightPts, gateStep, if_neg he, mul_assoc, add_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, hw, hb, ↓reduceIte]

theorem stepFlow_nonneg {V : Labels} (e : Edge) {a : Labels → ℝ}
    (ha : ∀ S ∈ V.powerset, 0 ≤ a S) (T : Labels) : 0 ≤ stepFlow V e a T :=
  sum_nonneg fun S hS => mul_nonneg (ha S hS) (labelWeightPts_nonneg e S T)

theorem flowList_nonneg {V : Labels} (es : List Edge) {a : Labels → ℝ}
    (ha : ∀ S ∈ V.powerset, 0 ≤ a S) : ∀ T ∈ V.powerset, 0 ≤ flowList V es a T := by
  induction es generalizing a with
  | nil => exact ha
  | cons e es ih => exact ih (fun S _ => stepFlow_nonneg e ha S)

theorem flowList_append (V : Labels) (es₁ es₂ : List Edge) (a : Labels → ℝ) :
    flowList V (es₁ ++ es₂) a = flowList V es₂ (flowList V es₁ a) := by
  induction es₁ generalizing a with
  | nil => rfl
  | cons e es₁ ih => exact ih (stepFlow V e a)

theorem evalList_append (es₁ es₂ : List Edge) (f : TestFn) :
    evalList (es₁ ++ es₂) f = evalList es₁ (evalList es₂ f) := by
  induction es₁ with
  | nil => rfl
  | cons e es₁ ih =>
    funext S; simp only [List.cons_append, evalList, ih]

theorem gateStep_mono {e : Edge} {f g : TestFn} (h : ∀ S, f S ≤ g S) (S : Labels) :
    gateStep e f S ≤ gateStep e g S := by
  unfold gateStep
  split_ifs
  · exact h S
  · linarith [h (white e S), h (black e S)]

theorem evalList_mono (es : List Edge) {f g : TestFn} (h : ∀ S, f S ≤ g S) (S : Labels) :
    evalList es f S ≤ evalList es g S := by
  induction es generalizing S with
  | nil => exact h S
  | cons e es ih => exact gateStep_mono ih S

theorem gateStep_le_one {e : Edge} {f : TestFn} (h : ∀ S, f S ≤ 1) (S : Labels) :
    gateStep e f S ≤ 1 := by
  unfold gateStep
  split_ifs
  · exact h S
  · linarith [h (white e S), h (black e S)]

theorem evalList_le_one (es : List Edge) {f : TestFn} (h : ∀ S, f S ≤ 1) (S : Labels) :
    evalList es f S ≤ 1 := by
  induction es generalizing S with
  | nil => exact h S
  | cons e es ih => exact gateStep_le_one ih S

theorem propagate_eq_evalList (es : List Edge) (f : TestFn) :
    propagate (listEdgeFn es) es.length f = evalList es f := by
  suffices ∀ (k : ℕ) (hk : k ≤ es.length) (g : TestFn),
      propagate (listEdgeFn es) k g = evalList (es.take k) g by
    simpa only [List.take_length] using this es.length le_rfl f
  intro k
  induction k with
  | zero => intro _ g; rfl
  | succ k ih =>
    intro hk g
    rw [propagate, ih (Nat.le_of_succ_le hk)]
    have htake : es.take (k + 1) = es.take k ++ [es.get ⟨k, hk⟩] := by
      rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some]; rfl
    rw [htake, evalList_append]
    simp only [evalList, listEdgeFn, show k < es.length by omega, ↓reduceDIte]

theorem stepFlow_adjoint {V : Labels} {e : Edge} (h1 : e.1 ∈ V) (h2 : e.2 ∈ V)
    (a f : Labels → ℝ) :
    ∑ T ∈ V.powerset, stepFlow V e a T * f T = ∑ S ∈ V.powerset, a S * gateStep e f S := by
  simp only [stepFlow, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← Finset.mul_sum, labelWeightPts_test h1 h2 (mem_powerset.mp hS)]

theorem flowList_adjoint {V : Labels} (es : List Edge)
    (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) (a f : Labels → ℝ) :
    ∑ T ∈ V.powerset, flowList V es a T * f T = ∑ S ∈ V.powerset, a S * evalList es f S := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [flowList, ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))]
    have he := hes e List.mem_cons_self
    rw [stepFlow_adjoint he.1 he.2]
    rfl

theorem flowList_mass_le {V : Labels} (es : List Edge)
    (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) {a : Labels → ℝ}
    (ha : ∀ S ∈ V.powerset, 0 ≤ a S) :
    ∑ T ∈ V.powerset, flowList V es a T ≤ ∑ S ∈ V.powerset, a S := by
  have h1 : ∑ T ∈ V.powerset, flowList V es a T =
      ∑ T ∈ V.powerset, flowList V es a T * (1 : ℝ) := by simp
  rw [h1, flowList_adjoint es hes]
  refine sum_le_sum fun S hS => ?_
  have hle : evalList es (fun _ => 1) S ≤ 1 := evalList_le_one es (fun _ => le_rfl) S
  nlinarith [ha S hS]

/-- **Exact Algebraic Duality for `flowList` vs `flowList es.reverse` via `FinalLayer.dual_gate`!** -/
theorem flowList_duality {V : Labels} (es : List Edge)
    (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) (a b : Labels → ℝ) :
    ∑ S ∈ V.powerset, flowList V es a S * (∑ Y ∈ V.powerset, b Y * overlap V Y S) =
    ∑ Y ∈ V.powerset, flowList V es.reverse b Y * (∑ S ∈ V.powerset, a S * overlap V Y S) := by
  induction es generalizing a b with
  | nil =>
    simp only [flowList, List.reverse_nil, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun Y _ => sum_congr rfl fun S _ => by ring
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have hes' : ∀ e' ∈ es, e'.1 ∈ V ∧ e'.2 ∈ V ∧ e'.1 ≠ e'.2 :=
      fun e' he' => hes e' (List.mem_cons_of_mem e he')
    rw [flowList, ih hes' (stepFlow V e a) b]
    rw [List.reverse_cons, flowList_append, flowList, flowList]
    have hstep : ∀ Y ∈ V.powerset,
        ∑ S ∈ V.powerset, stepFlow V e a S * overlap V Y S =
        ∑ S ∈ V.powerset, a S * gateStep e (overlap V S) Y := fun Y _ => by
      rw [stepFlow_adjoint he.1 he.2.1]
      exact sum_congr rfl fun S _ => by rw [dual_gate V S Y e he.1 he.2.1 he.2.2]
    rw [Finset.sum_congr rfl fun Y hY => by rw [hstep Y hY]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep2 : ∀ S ∈ V.powerset,
        ∑ Y ∈ V.powerset, flowList V es.reverse b Y * (a S * gateStep e (overlap V S) Y) =
        a S * ∑ Y ∈ V.powerset, stepFlow V e (flowList V es.reverse b) Y * overlap V Y S := fun S _ => by
      have hpull : ∑ Y ∈ V.powerset, flowList V es.reverse b Y * (a S * gateStep e (overlap V S) Y) =
          a S * ∑ Y ∈ V.powerset, flowList V es.reverse b Y * gateStep e (overlap V S) Y := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [hpull, ← stepFlow_adjoint he.1 he.2.1]
      congr 1; exact sum_congr rfl fun Y _ => by rw [overlap_symm]
    rw [Finset.sum_congr rfl hstep2]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun Y _ => sum_congr rfl fun S _ => by ring

theorem grow_mono (xs : List Point) {f g : TestFn} (h : ∀ S, f S ≤ g S) (S : Labels) :
    grow xs f S ≤ grow xs g S := by
  induction xs generalizing S with
  | nil => exact h S
  | cons x xs ih =>
    simp only [grow, newSite]
    linarith [ih S, ih (insert x S)]

theorem grow_append (xs ys : List Point) (f : TestFn) (S : Labels) :
    grow (xs ++ ys) f S = grow xs (grow ys f) S := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, grow, newSite, ih]

theorem grow_nodup_eq_sum (xs : List Point) (hnd : xs.Nodup) (f : TestFn) (S₀ : Labels)
    (hdisj : Disjoint xs.toFinset S₀) :
    grow xs f S₀ = (2 / 3 : ℝ) ^ xs.length * ∑ A ∈ xs.toFinset.powerset, f (S₀ ∪ A) := by
  induction xs generalizing S₀ with
  | nil => simp [grow]
  | cons x xs ih =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_S0 : x ∉ S₀ := by
      intro hmem
      exact Finset.disjoint_left.mp hdisj (by simp) hmem
    have hdisj1 : Disjoint xs.toFinset S₀ :=
      Disjoint.mono_left (fun y hy => by simp [List.mem_toFinset.mp hy]) hdisj
    have hdisj2 : Disjoint xs.toFinset (insert x S₀) :=
      Finset.disjoint_insert_right.mpr ⟨by simp [hx_not_xs], hdisj1⟩
    rw [grow, newSite, ih hnd_xs S₀ hdisj1, ih hnd_xs (insert x S₀) hdisj2]
    rw [List.length_cons, pow_succ', ← mul_add, mul_assoc]
    congr 1
    have hdisj_pow : Disjoint xs.toFinset.powerset (xs.toFinset.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro A hA hAim
      rcases mem_image.mp hAim with ⟨B, _, rfl⟩
      exact hx_not_xs (List.mem_toFinset.mp (mem_powerset.mp hA (mem_insert_self x B)))
    have hinj_ins : Set.InjOn (insert x) (↑xs.toFinset.powerset : Set Labels) := by
      intro A hA B hB hAB
      have hxA : x ∉ A := fun h => hx_not_xs (List.mem_toFinset.mp (mem_powerset.mp hA h))
      have hxB : x ∉ B := fun h => hx_not_xs (List.mem_toFinset.mp (mem_powerset.mp hB h))
      ext y
      have hy := Finset.ext_iff.mp hAB y
      simp only [mem_insert] at hy
      by_cases hyx : y = x
      · subst hyx; exact iff_of_false hxA hxB
      · simpa [hyx] using hy
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union hdisj_pow]
    congr 2
    rw [Finset.sum_image hinj_ins]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1; ext y; simp [mem_insert, mem_union]

theorem grow_toList_eq_sum (V : Labels) (f : TestFn) :
    grow V.toList f ∅ = ∑ S ∈ V.powerset, (2 / 3 : ℝ) ^ V.card * f S := by
  have h := grow_nodup_eq_sum V.toList V.nodup_toList f ∅ (by simp)
  rw [Finset.length_toList, toFinset_toList', Finset.mul_sum] at h
  simpa only [Finset.empty_union] using h

theorem grow_nodup_congr {xs₁ xs₂ : List Point} (h1 : xs₁.Nodup) (h2 : xs₂.Nodup)
    (heq : xs₁.toFinset = xs₂.toFinset) (f : TestFn) (S₀ : Labels)
    (hdisj : Disjoint xs₁.toFinset S₀) :
    grow xs₁ f S₀ = grow xs₂ f S₀ := by
  rw [grow_nodup_eq_sum xs₁ h1 f S₀ hdisj, grow_nodup_eq_sum xs₂ h2 f S₀ (heq ▸ hdisj)]
  have hlen : xs₁.length = xs₂.length := by
    rw [← List.toFinset_card_of_nodup h1, ← List.toFinset_card_of_nodup h2, heq]
  rw [hlen, heq]

/-- Key normalization: `∑ S ∈ V.powerset, (2/3)^|V| * overlap V Y S = 1` for every `Y`! -/
theorem sum_seed_overlap_eq_one (V Y : Labels) :
    ∑ S ∈ V.powerset, (2 / 3 : ℝ) ^ V.card * overlap V Y S = 1 := by
  induction V using Finset.induction_on with
  | empty => simp [overlap]
  | @insert x V hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · rw [card_insert_of_not_mem hx]
      have hcomb : ∀ S ∈ V.powerset,
          (2 / 3 : ℝ) ^ (V.card + 1) * overlap (insert x V) Y S +
          (2 / 3 : ℝ) ^ (V.card + 1) * overlap (insert x V) Y (insert x S) =
          (2 / 3 : ℝ) ^ V.card * overlap V Y S := fun S hS => by
        have hxS : x ∉ S := fun h => hx (mem_powerset.mp hS h)
        rw [overlap_insert V S Y x hx, overlap_insert V (insert x S) Y x hx,
          overlap_skip V S Y x hx, pow_succ]
        by_cases hY : x ∈ Y <;> simp only [matchFactor, hY, hxS, mem_insert_self, true_iff,
          false_iff, not_false_eq_true, not_true_eq_false, ↓reduceIte] <;> ring
      rw [← Finset.sum_add_distrib, sum_congr rfl hcomb, ih]
    · intro A hA B hB hAB
      have hxA : x ∉ A := fun h => hx (mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h => hx (mem_powerset.mp hB h)
      ext y
      have hy := Finset.ext_iff.mp hAB y
      simp only [mem_insert] at hy
      by_cases hyx : y = x
      · subst hyx; exact iff_of_false hxA hxB
      · simpa [hyx] using hy
    · rw [Finset.disjoint_left]
      intro A hA hAim
      rcases mem_image.mp hAim with ⟨B, _, rfl⟩
      exact hx (mem_powerset.mp hA (mem_insert_self x B))

/-- Upper bound `∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S ≤ 1` for `U ⊆ V`! -/
theorem sum_seedPts_overlap_le_one {V U : Labels} (hU : U ⊆ V) (S : Labels) :
    ∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S ≤ 1 := by
  have hUV : U ∩ V = U := Finset.inter_eq_left.mpr hU
  have hsub : ∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S =
      ∑ Y ∈ U.powerset, (2 / 3 : ℝ) ^ U.card * overlap V Y S := by
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr hU)]
    · refine sum_congr rfl fun Y hY => ?_
      rw [seedPts, if_pos (mem_powerset.mp hY), hUV]
    · intro Y _ hnot
      have hnotU : ¬ Y ⊆ U := fun h => hnot (mem_powerset.mpr h)
      rw [seedPts, if_neg hnotU, zero_mul]
  rw [hsub, ← sum_seed_overlap_eq_one U S]
  refine sum_le_sum fun Y _ => ?_
  have hsplit : overlap V Y S = overlap U Y S * overlap (V \ U) Y S := by
    unfold overlap
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hU]
  rw [hsplit, ← mul_assoc]
  have hle1 : overlap (V \ U) Y S ≤ 1 := by
    unfold overlap
    exact Finset.prod_le_one (fun x _ => by unfold matchFactor; split_ifs <;> norm_num)
      (fun x _ => by unfold matchFactor; split_ifs <;> norm_num)
  have hnn : 0 ≤ (2 / 3 : ℝ) ^ U.card * overlap U Y S :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun x _ => by unfold matchFactor; split_ifs <;> norm_num)
  exact (mul_le_of_le_one_right hnn hle1).trans_eq (by rw [overlap_symm U Y S])

/-- **Master Algebraic Duality Bound (SM lines 217–231):**
The backward swap-flow mass `Z_*` after `es.reverse` starting from `seedPts V U` (`U ⊆ V`)
is bounded above by the forward generated mass `grow V.toList (evalList es 1) ∅`! -/
theorem swap_duality_bound {V U : Labels} (hU : U ⊆ V) (es : List Edge)
    (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∑ R ∈ V.powerset, flowList V es.reverse (seedPts V U) R ≤
      grow V.toList (evalList es (fun _ => 1)) ∅ := by
  have hdual := flowList_duality es hes (fun _ => (2 / 3 : ℝ) ^ V.card) (seedPts V U)
  have hrhs : ∑ Y ∈ V.powerset, flowList V es.reverse (seedPts V U) Y *
      (∑ S ∈ V.powerset, (2 / 3 : ℝ) ^ V.card * overlap V Y S) =
      ∑ Y ∈ V.powerset, flowList V es.reverse (seedPts V U) Y := by
    refine sum_congr rfl fun Y _ => ?_
    rw [sum_seed_overlap_eq_one V Y, mul_one]
  rw [hrhs] at hdual
  rw [← hdual, grow_toList_eq_sum, ← flowList_adjoint es (fun e he => ⟨(hes e he).1, (hes e he).2.1⟩)]
  refine sum_le_sum fun S hS => ?_
  have hnn : 0 ≤ flowList V es (fun _ => (2 / 3 : ℝ) ^ V.card) S :=
    flowList_nonneg es (fun _ _ => by positivity) S hS
  have hle : ∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S ≤ 1 :=
    sum_seedPts_overlap_le_one hU S
  nlinarith

/-! ## 2. Commuting Delayed `newSite` Insertions & Concrete Forward `StrictSchedule Z_*` -/

theorem newSite_comm_gateStep {x : Point} {e : Edge} (hx1 : x ≠ e.1) (hx2 : x ≠ e.2)
    (f : TestFn) (S : Labels) :
    newSite x (gateStep e f) S = gateStep e (newSite x f) S := by
  unfold newSite gateStep
  have hiff : (e.1 ∈ insert x S ↔ e.2 ∈ insert x S) ↔ (e.1 ∈ S ↔ e.2 ∈ S) := by
    simp [mem_insert, hx1.symm, hx2.symm]
  have hw : white e (insert x S) = insert x (white e S) := by
    ext y; simp only [white, mem_erase, mem_insert]
    constructor
    · rintro ⟨h2, h1, rfl | hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1, hy⟩
    · rintro (rfl | ⟨h2, h1, hy⟩)
      · exact ⟨hx2, hx1, Or.inl rfl⟩
      · exact ⟨h2, h1, Or.inr hy⟩
  have hb : black e (insert x S) = insert x (black e S) := by
    ext y; simp [black, mem_insert]; tauto
  by_cases he : e.1 ∈ S ↔ e.2 ∈ S
  · simp [he, hiff.mpr he]
  · simp only [if_neg he, if_neg (mt hiff.mp he), hw, hb]; ring

theorem grow_comm_gateStep {xs : List Point} {e : Edge}
    (hdisj : ∀ x ∈ xs, x ≠ e.1 ∧ x ≠ e.2) (f : TestFn) (S : Labels) :
    grow xs (gateStep e f) S = gateStep e (grow xs f) S := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih =>
    have hx := hdisj x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≠ e.1 ∧ y ≠ e.2 := fun y hy => hdisj y (List.mem_cons_of_mem x hy)
    simp only [grow]
    have h1 : grow xs (gateStep e f) = gateStep e (grow xs f) := funext fun T => ih hxs T
    rw [h1, newSite_comm_gateStep hx.1 hx.2]

theorem grow_comm_evalList {xs : List Point} {es : List Edge}
    (hdisj : ∀ x ∈ xs, ∀ e ∈ es, x ≠ e.1 ∧ x ≠ e.2) (f : TestFn) (S : Labels) :
    grow xs (evalList es f) S = evalList es (grow xs f) S := by
  induction es generalizing S with
  | nil => rfl
  | cons e es ih =>
    have he : ∀ x ∈ xs, x ≠ e.1 ∧ x ≠ e.2 := fun x hx => hdisj x hx e List.mem_cons_self
    have hes : ∀ x ∈ xs, ∀ e' ∈ es, x ≠ e'.1 ∧ x ≠ e'.2 :=
      fun x hx e' he' => hdisj x hx e' (List.mem_cons_of_mem e he')
    simp only [evalList]
    rw [grow_comm_gateStep he]
    have hfun : grow xs (evalList es f) = evalList es (grow xs f) := funext fun T => ih hes T
    rw [hfun]

theorem generated_grow {V : Labels} {μ : SwapLaw} (h : Generated V μ) (xs : List Point)
    (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ V) :
    Generated (V ∪ xs.toFinset) (fun f => μ (grow xs f)) := by
  induction xs generalizing V μ with
  | nil => simpa [grow] using h
  | cons x xs ih =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_V : x ∉ V := hdisj x List.mem_cons_self
    have hadd : Generated (insert x V) (fun f => μ (newSite x f)) := Generated.add h x hx_not_V
    have hxs_not : ∀ y ∈ xs, y ∉ insert x V := fun y hy hyin => by
      rcases mem_insert.mp hyin with rfl | hyV
      · exact hx_not_xs hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hyV
    have hres := ih hadd hnd_xs hxs_not
    have hset : insert x V ∪ xs.toFinset = V ∪ (x :: xs).toFinset := by
      ext y; simp [mem_union, mem_insert]
    rw [hset] at hres
    exact hres

theorem generated_evalList {V : Labels} {μ : SwapLaw} (h : Generated V μ) (es : List Edge)
    (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    Generated V (fun f => μ (evalList es f)) := by
  induction es generalizing μ with
  | nil => exact h
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have hmove : Generated V (fun f => μ (gateStep e f)) :=
      Generated.move h e he.1 he.2.1 he.2.2
    exact ih hmove (fun e' he' => hes e' (List.mem_cons_of_mem e he'))

/-- Gates of `G` in a single physical layer `ℓ`, mapped to `Edge = Point × Point`. -/
def layerEdgesPts {L : ℕ} (V P_star : Finset (Site L)) (d ℓ : ℕ) : List Edge :=
  (matchingEdges L ⟨ℓ % 4, Nat.mod_lt _ (by decide)⟩).filterMap fun e =>
    if inTerminalG V P_star d ℓ e then some (siteToPoint e.1, siteToPoint e.2) else none

/-- Gates of `G` across physical layers `a, a + 1, ..., a + len - 1` in forward order. -/
def forwardLayersPts {L : ℕ} (V P_star : Finset (Site L)) (d a len : ℕ) : List Edge :=
  (List.range len).flatMap fun j => layerEdgesPts V P_star d (a + j)

theorem layerEdgesPts_in_growRegion {L : ℕ} {V P_star : Finset (Site L)} {d ℓ s : ℕ}
    (hle : ℓ + 1 ≤ s) {e : Edge} (he : e ∈ layerEdgesPts V P_star d ℓ) :
    e.1 ∈ (growRegion V P_star d s).image siteToPoint ∧
    e.2 ∈ (growRegion V P_star d s).image siteToPoint ∧
    e.1 ≠ e.2 := by
  rcases List.mem_filterMap.mp he with ⟨e_phys, hm, hsome⟩
  split_ifs at hsome with hG
  injection hsome with hEq
  subst hEq
  have hdt : d - s ≤ d - (ℓ + 1) := by omega
  have hprop := matchingEdges_proper hm
  refine ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hG.1, farFrom_mono hG.2.2.1 hdt⟩),
          mem_image_of_mem _ (mem_filter.mpr ⟨hG.2.1, farFrom_mono hG.2.2.2 hdt⟩),
          fun heq => hprop.1 (siteToPoint_injective L heq)⟩

theorem forwardLayersPts_add {L : ℕ} (V P_star : Finset (Site L)) (d a m n : ℕ) :
    forwardLayersPts V P_star d a (m + n) =
      forwardLayersPts V P_star d a m ++ forwardLayersPts V P_star d (a + m) n := by
  unfold forwardLayersPts
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1; apply List.flatMap_congr; intro j _; rw [Nat.add_assoc]

/-- **Concrete Forward `StrictSchedule Z_*` (SM Sec. II.C, lines 211–252):**
Constructs an explicit `StrictSchedule Z_*` on `V = boxSites L x0 x1 y0 y1` with
`d / 8` complete 4-layer groups in physical layers `t₀ .. d - 1` (`t₀ = d / 2`)
and proves `strictForwardCost (strictScheduleForward sched) ≤ forwardCostBound b d`! -/
theorem concrete_forward_schedule {L x0 x1 y0 y1 d b : ℕ}
    (hd : 16 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hsize : (boxSites L x0 x1 y0 y1).card ≤ (120 * d * K_of_d d) ^ 2)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (hscale : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d)
    (U_pts : Labels) (hU : U_pts ⊆ (boxSites L x0 x1 y0 y1).image siteToPoint) :
    let V := boxSites L x0 x1 y0 y1
    let V_pts := V.image siteToPoint
    let t₀ := d / 2
    let fwdHi := forwardLayersPts V P_star d t₀ (d - t₀)
    let Z_star := ∑ R ∈ V_pts.powerset, flowList V_pts fwdHi.reverse (seedPts V_pts U_pts) R
    ∃ sched : StrictSchedule Z_star,
      strictForwardCost (strictScheduleForward sched) ≤ forwardCostBound b d := by
  intro V V_pts t₀ fwdHi Z_star
  let g_fwd := d / 8
  let reg (j : ℕ) : Labels := (growRegion V P_star d (t₀ + 4 * j)).image siteToPoint
  let fourEdges (j : ℕ) : List Edge :=
    (List.finRange 4).flatMap fun r =>
      (matchingEdges L ⟨(t₀ + 4 * j + r.1) % 4, Nat.mod_lt _ (by decide)⟩).filterMap fun e =>
        if inTerminalG V P_star d (t₀ + 4 * j + r.1) e then some (siteToPoint e.1, siteToPoint e.2)
        else none
  have hfour_eq : ∀ j, fourEdges j = forwardLayersPts V P_star d (t₀ + 4 * j) 4 := fun j => by
    unfold fourEdges forwardLayersPts layerEdgesPts
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange, List.ofFn_succ,
      List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.append_assoc]
  let law (j : ℕ) : SwapLaw := fun f =>
    grow (reg j).toList (evalList (forwardLayersPts V P_star d t₀ (4 * j)) f) ∅
  have hreg_mono : ∀ j₁ j₂, j₁ ≤ j₂ → reg j₁ ⊆ reg j₂ := fun j₁ j₂ hle p hp => by
    rcases mem_image.mp hp with ⟨x, hxG, rfl⟩
    have ⟨hxV, hfar⟩ := mem_filter.mp hxG
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hxV, farFrom_mono hfar (by omega)⟩)
  have hreg_sub_V : ∀ j, reg j ⊆ V_pts := fun j p hp => by
    rcases mem_image.mp hp with ⟨x, hxG, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mp hxG).1
  have hgen : ∀ j, Generated (reg j) (law j) := fun j => by
    have h0 : Generated (reg j) (fun f => grow (reg j).toList f ∅) := by
      have hg := generated_grow Generated.start (reg j).toList (reg j).nodup_toList (by simp)
      simpa only [Finset.empty_union, toFinset_toList'] using hg
    refine generated_evalList h0 _ fun e he => ?_
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    have hk_lt : k < 4 * j := List.mem_range.mp hk
    exact layerEdgesPts_in_growRegion (by omega) hek
  have hlaw_step : ∀ j (r : StrictRound (reg j)),
      r.xs = (reg (j + 1) \ reg j).toList →
      r.g = (fourEdges j).length →
      (∀ t : Fin (fourEdges j).length, r.e t.1 = (fourEdges j).get t) →
      law (j + 1) = strictExtendLaw r (law j) := by
    intro j r hxs hg he_fn
    funext f
    unfold strictExtendLaw law
    have hprop_eq : propagate r.e r.g f = evalList (fourEdges j) f := by
      have heq : propagate r.e r.g f = propagate (listEdgeFn (fourEdges j)) (fourEdges j).length f := by
        rw [hg]
        suffices ∀ (k : ℕ) (hk : k ≤ (fourEdges j).length) (g : TestFn),
            propagate r.e k g = propagate (listEdgeFn (fourEdges j)) k g from
          this (fourEdges j).length le_rfl f
        intro k
        induction k with
        | zero => intro _ g; rfl
        | succ k ih =>
          intro hk g
          have hlt : k < (fourEdges j).length := Nat.lt_of_succ_le hk
          rw [propagate, propagate, he_fn ⟨k, hlt⟩]
          simp only [listEdgeFn, hlt, ↓reduceDIte]
          exact ih (Nat.le_of_succ_le hk) _
      rw [heq, propagate_eq_evalList]
    rw [hprop_eq]
    have hdisj_es : ∀ x ∈ r.xs, ∀ e ∈ forwardLayersPts V P_star d t₀ (4 * j),
        x ≠ e.1 ∧ x ≠ e.2 := by
      intro x hx e he
      rw [hxs, Finset.mem_toList] at hx
      have hx_not : x ∉ reg j := (mem_sdiff.mp hx).2
      rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
      have hke := layerEdgesPts_in_growRegion (s := t₀ + 4 * j) (by have := List.mem_range.mp hk; omega) hek
      exact ⟨fun h => hx_not (h ▸ hke.1), fun h => hx_not (h ▸ hke.2.1)⟩
    have hcomm := funext fun S => grow_comm_evalList hdisj_es (evalList (fourEdges j) f) S
    rw [← hcomm, ← grow_append, ← evalList_append]
    have hsub : reg j ⊆ reg (j + 1) := hreg_mono j (j + 1) (by omega)
    have hnd_app : ((reg j).toList ++ r.xs).Nodup := by
      rw [List.nodup_append]
      refine ⟨(reg j).nodup_toList, hxs ▸ (reg (j + 1) \ reg j).nodup_toList, fun x hx1 hx2 => ?_⟩
      rw [hxs, Finset.mem_toList] at hx2
      exact (mem_sdiff.mp hx2).2 (Finset.mem_toList.mp hx1)
    have htoFin : ((reg j).toList ++ r.xs).toFinset = reg (j + 1) := by
      rw [List.toFinset_append, toFinset_toList', hxs, toFinset_toList',
        Finset.union_sdiff_of_subset hsub]
    have hgrow_eq := grow_nodup_congr (reg (j + 1)).nodup_toList hnd_app
      (by rw [toFinset_toList', htoFin])
      (evalList (forwardLayersPts V P_star d t₀ (4 * j) ++ fourEdges j) f) ∅ (by simp)
    have hlayers : forwardLayersPts V P_star d t₀ (4 * (j + 1)) =
        forwardLayersPts V P_star d t₀ (4 * j) ++ fourEdges j := by
      rw [hfour_eq j, show 4 * (j + 1) = 4 * j + 4 by ring, forwardLayersPts_add]
    rw [hlayers, hgrow_eq]
  have hfirst : law 0 (fun _ => 1) ≤ exp ((120 * d * K_of_d d : ℝ) ^ 2 * log (4 / 3)) := by
    dsimp only [law]
    have hlen0 : forwardLayersPts V P_star d t₀ 0 = [] := rfl
    rw [hlen0, evalList, grow_toList_eq_sum]
    simp only [mul_one, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (2 : ℝ) ^ (reg 0).card * (2 / 3 : ℝ) ^ (reg 0).card = (4 / 3 : ℝ) ^ (reg 0).card := by
      rw [← mul_pow]; norm_num
    rw [hmul, show (4 / 3 : ℝ) ^ (reg 0).card = exp ((reg 0).card * log (4 / 3)) by
      rw [exp_nat_mul, exp_log (by norm_num)]]
    apply exp_le_exp.mpr
    have hcard : (reg 0).card ≤ (120 * d * K_of_d d) ^ 2 :=
      (card_le_card (hreg_sub_V 0)).trans (card_image_le.trans hsize)
    have hcardR : ((reg 0).card : ℝ) ≤ ((120 * d * K_of_d d : ℝ) ^ 2) := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcardR (log_nonneg (by norm_num))
  have hterminal : Z_star ≤ exp ((1060 * b * d : ℝ) * log (4 / 3)) * law g_fwd (fun _ => 1) := by
    have hfwd_in_V : ∀ e ∈ fwdHi, e.1 ∈ V_pts ∧ e.2 ∈ V_pts ∧ e.1 ≠ e.2 := fun e he => by
      rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
      have hle := layerEdgesPts_in_growRegion (s := d) (by have := List.mem_range.mp hk; omega) hek
      rcases mem_image.mp hle.1 with ⟨x1, hx1, hx1_eq⟩
      rcases mem_image.mp hle.2.1 with ⟨x2, hx2, hx2_eq⟩
      exact ⟨hx1_eq ▸ mem_image_of_mem _ (mem_filter.mp hx1).1,
             hx2_eq ▸ mem_image_of_mem _ (mem_filter.mp hx2).1, hle.2.2⟩
    have hdu := swap_duality_bound hU fwdHi hfwd_in_V
    apply hdu.trans
    have hlen_split : d - t₀ = 4 * g_fwd + (d - (t₀ + 4 * g_fwd)) := by
      dsimp only [t₀, g_fwd]; omega
    have hsplit : fwdHi =
        forwardLayersPts V P_star d t₀ (4 * g_fwd) ++
        forwardLayersPts V P_star d (t₀ + 4 * g_fwd) (d - (t₀ + 4 * g_fwd)) := by
      dsimp only [fwdHi]
      conv_lhs => rw [hlen_split]
      exact forwardLayersPts_add V P_star d t₀ (4 * g_fwd) (d - (t₀ + 4 * g_fwd))
    rw [hsplit, evalList_append]
    have hdrop : grow V_pts.toList (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd))
        (evalList (forwardLayersPts V P_star d (t₀ + 4 * g_fwd) (d - (t₀ + 4 * g_fwd))) (fun _ => 1))) ∅ ≤
        grow V_pts.toList (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => 1)) ∅ :=
      grow_mono _ (fun S => evalList_mono _ (fun T => evalList_le_one _ (fun _ => le_rfl) T) S) ∅
    apply hdrop.trans
    let remSites := (V_pts \ reg g_fwd).toList
    have hnd_app : ((reg g_fwd).toList ++ remSites).Nodup := by
      rw [List.nodup_append]
      refine ⟨(reg g_fwd).nodup_toList, (V_pts \ reg g_fwd).nodup_toList, fun x hx1 hx2 => ?_⟩
      exact (mem_sdiff.mp (Finset.mem_toList.mp hx2)).2 (Finset.mem_toList.mp hx1)
    have htoFin : ((reg g_fwd).toList ++ remSites).toFinset = V_pts := by
      rw [List.toFinset_append, toFinset_toList', toFinset_toList',
        Finset.union_sdiff_of_subset (hreg_sub_V g_fwd)]
    rw [grow_nodup_congr V_pts.nodup_toList hnd_app (by rw [toFinset_toList', htoFin]) _ ∅ (by simp),
      grow_append]
    -- Commute `grow remSites` inside `evalList (forwardLayersPts t₀ (4 * g_fwd))`:
    have hdisj_rem : ∀ x ∈ remSites, ∀ e ∈ forwardLayersPts V P_star d t₀ (4 * g_fwd),
        x ≠ e.1 ∧ x ≠ e.2 := by
      intro x hx e he
      have hx_not : x ∉ reg g_fwd := (mem_sdiff.mp (Finset.mem_toList.mp hx)).2
      rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
      have hke := layerEdgesPts_in_growRegion (s := t₀ + 4 * g_fwd) (by have := List.mem_range.mp hk; omega) hek
      exact ⟨fun h => hx_not (h ▸ hke.1), fun h => hx_not (h ▸ hke.2.1)⟩
    have hcomm_rem : grow remSites (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => 1)) =
        evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (grow remSites (fun _ => 1)) :=
      funext fun S => grow_comm_evalList hdisj_rem (fun _ => 1) S
    rw [hcomm_rem]
    -- Notice `grow remSites (fun _ => 1) S = (4 / 3) ^ remSites.length` identically!
    have hgrow_const : ∀ (xs : List Point) (S : Labels), grow xs (fun _ => 1) S = (4 / 3 : ℝ) ^ xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp [grow]
      | cons x xs ih => intro S; rw [grow, newSite, ih, ih, List.length_cons, pow_succ']; ring
    have hpull_eval : ∀ (es : List Edge) (c : ℝ) (S : Labels),
        evalList es (fun _ => c) S ≤ c * evalList es (fun _ => 1) S := by
      intro es c
      have heq : ∀ (es : List Edge) (S : Labels),
          evalList es (fun _ => c) S = c * evalList es (fun _ => 1) S := by
        intro es
        induction es with
        | nil => intro _; simp [evalList]
        | cons e es ih =>
          intro S; simp only [evalList, gateStep]
          split_ifs
          · exact ih S
          · rw [ih, ih]; ring
      exact fun S => le_of_eq (heq es S)
    have hpull_grow : ∀ (xs : List Point) (c : ℝ) (f : TestFn) (S : Labels),
        grow xs (fun T => c * f T) S = c * grow xs f S := by
      intro xs c f
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih => intro S; rw [grow, newSite, grow, newSite, ih, ih]; ring
    have h1 : grow (reg g_fwd).toList
        (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (grow remSites (fun _ => 1))) ∅ ≤
        (4 / 3 : ℝ) ^ remSites.length * law g_fwd (fun _ => 1) := by
      have hfg : grow remSites (fun _ => 1) = fun _ => (4 / 3 : ℝ) ^ remSites.length :=
        funext (hgrow_const remSites)
      rw [hfg]
      calc grow (reg g_fwd).toList
            (evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => (4 / 3 : ℝ) ^ remSites.length)) ∅
          ≤ grow (reg g_fwd).toList (fun S => (4 / 3 : ℝ) ^ remSites.length *
              evalList (forwardLayersPts V P_star d t₀ (4 * g_fwd)) (fun _ => 1) S) ∅ :=
            grow_mono _ (hpull_eval _ _) ∅
        _ = (4 / 3 : ℝ) ^ remSites.length * law g_fwd (fun _ => 1) := hpull_grow _ _ _ _
    apply h1.trans
    -- Bound `remSites.length = (V_pts \ reg g_fwd).card ≤ 960 * b * d ≤ 1060 * b * d`!
    have hrem_card : remSites.length ≤ 1060 * b * d := by
      dsimp only [remSites]
      rw [Finset.length_toList]
      have hsub_rem : V_pts \ reg g_fwd ⊆
          (V.filter fun x => (∀ p ∈ P_star, 0 ≤ gridDist x p) ∧
            (∃ p ∈ P_star, gridDist x p ≤ 4)).image siteToPoint := by
        intro q hq
        have ⟨hqV, hqnot⟩ := mem_sdiff.mp hq
        rcases mem_image.mp hqV with ⟨x, hxV, rfl⟩
        refine mem_image_of_mem _ (mem_filter.mpr ⟨hxV, fun _ _ => Nat.zero_le _, ?_⟩)
        exact Classical.byContradiction fun hno =>
          hqnot (mem_image_of_mem _ (mem_filter.mpr ⟨hxV, fun p hp =>
            Classical.byContradiction fun hle => by
              have hgap4 : d - (t₀ + 4 * g_fwd) ≤ 4 := by dsimp only [t₀, g_fwd]; omega
              exact hno ⟨p, hp, by omega⟩⟩))
      have hband := dist_band_card_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
        (by omega : 1 ≤ d) P_star Is hS_eq hI_side hI_lt (lo := 0) (hi := 4) (by omega : 4 ≤ d)
      have h1' : (V_pts \ reg g_fwd).card ≤ 5 * (Is.card * (48 * d)) :=
        ((card_le_card hsub_rem).trans card_image_le).trans hband
      have h2' : Is.card * (48 * d) ≤ (4 * b) * (48 * d) := Nat.mul_le_mul_right _ hIs_card
      nlinarith
    have hlaw_nn : 0 ≤ law g_fwd (fun _ => 1) := by
      obtain ⟨a, hp, ha⟩ := generated_rep (hgen g_fwd)
      rw [ha]; exact sum_nonneg fun S hS => mul_nonneg (hp S hS) (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hlaw_nn
    rw [show (4 / 3 : ℝ) ^ remSites.length = exp ((remSites.length : ℝ) * log (4 / 3)) by
      rw [exp_nat_mul, exp_log (by norm_num)]]
    apply exp_le_exp.mpr
    have hremR : (remSites.length : ℝ) ≤ (1060 * b * d : ℝ) := by exact_mod_cast hrem_card
    exact mul_le_mul_of_nonneg_right hremR (log_nonneg (by norm_num))
  -- Assemble `StrictSchedule Z_star`!
  have hB_nn : 0 ≤ forwardRoundB b d := by
    unfold forwardRoundB
    have h43 : 0 ≤ log (4 / 3 : ℝ) := log_nonneg (by norm_num)
    positivity
  refine ⟨{
    α := forwardAlpha d
    B := forwardRoundB b d
    t := forwardT d
    initial := (120 * d * K_of_d d : ℝ) ^ 2 * log (4 / 3)
    extra := (1060 * b * d : ℝ) * log (4 / 3)
    groups := g_fwd
    V := reg
    law := law
    alpha_pos := halpha_pos
    alpha_le := halpha_le
    scale := hscale
    initial_nn := mul_nonneg (sq_nonneg _) (log_nonneg (by norm_num))
    overhead_nn := hB_nn
    first := hfirst
    rounds := fun j hj => by
      refine ⟨hgen j, ?_⟩
      have hs1 : 1 ≤ t₀ + 4 * j := by dsimp only [t₀]; omega
      have hs4 : t₀ + 4 * j + 4 ≤ d := by dsimp only [t₀, g_fwd] at hj ⊢; omega
      obtain ⟨r, hxs, hg, he_fn, hcost⟩ := concrete_forward_round (by omega : 2 ≤ d) hs1 hs4
        hx hy hxL hyL hsize P_star Is hIs_card hS_eq hI_side hI_lt
      have hreg_eq : reg (j + 1) = (growRegion V P_star d (t₀ + 4 * j + 4)).image siteToPoint := by
        dsimp only [reg]; rw [show t₀ + 4 * (j + 1) = t₀ + 4 * j + 4 by ring]
      have hxs' : r.xs = (reg (j + 1) \ reg j).toList := by
        rw [hreg_eq]; exact hxs
      exact ⟨r, hcost, hlaw_step j r hxs' hg he_fn⟩
    terminal := hterminal
  }, ?_⟩
  unfold strictForwardCost strictScheduleForward forwardCostBound
  exact le_rfl

/-! ## 3. Backward Binary-Branching Trajectory Tree & Concrete `StrictRectanglePaths` -/

/-- One partial backward branch across a single 4-layer group. -/
structure GroupBranch where
  w : ℝ
  cur : Labels
  state : ℕ → Labels

/-- Single-gate binary split of a `GroupBranch`:
- Like pair: 1 branch with weight `w`, unchanged `cur`, `state (k + 1) = cur`.
- Unlike pair: 2 branches with weight `w / 2`, `white e cur` and `black e cur`. -/
def splitBranch (e : Edge) (k : ℕ) (b : GroupBranch) : List GroupBranch :=
  if e.1 ∈ b.cur ↔ e.2 ∈ b.cur then
    [⟨b.w, b.cur, Function.update b.state (k + 1) b.cur⟩]
  else
    [⟨b.w / 2, white e b.cur, Function.update b.state (k + 1) (white e b.cur)⟩,
     ⟨b.w / 2, black e b.cur, Function.update b.state (k + 1) (black e b.cur)⟩]

/-- Run a prefix of `k` gates of `es` starting from `init : List GroupBranch`. -/
def runGroupPrefix (es : List Edge) : ℕ → List GroupBranch → List GroupBranch
  | 0, init => init
  | k + 1, init => (runGroupPrefix es k init).flatMap (splitBranch (listEdgeFn es k) k)

theorem splitBranch_props (e : Edge) (k : ℕ) (b : GroupBranch) (hb_cur : b.state k = b.cur)
    (hb_w : 0 ≤ b.w) (f : TestFn) :
    (∀ b' ∈ splitBranch e k b, 0 ≤ b'.w) ∧
    ((splitBranch e k b).map (·.w)).sum = b.w ∧
    (∀ b' ∈ splitBranch e k b,
      b'.state (k + 1) = b'.cur ∧
      (∀ t ≤ k, b'.state t = b.state t) ∧
      (∀ x, ¬ (x ∈ b'.state k ↔ x ∈ b'.state (k + 1)) →
        ¬ (e.1 ∈ b'.state k ↔ e.2 ∈ b'.state k) ∧ (x = e.1 ∨ x = e.2)) ∧
      (∀ y ∈ b'.cur, y ∈ b.cur ∨ ((y = e.1 ∨ y = e.2) ∧ (e.1 ∈ b.cur ∨ e.2 ∈ b.cur)))) ∧
    ((splitBranch e k b).map fun b' =>
      b'.w * (if e.1 ∈ b'.state k ↔ e.2 ∈ b'.state k then (1 : ℝ) else 4 / 5) * f b'.cur).sum =
      b.w * gateStep e f b.cur := by
  unfold splitBranch
  by_cases he : e.1 ∈ b.cur ↔ e.2 ∈ b.cur
  · simp only [if_pos he, List.mem_singleton, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, forall_eq]
    have hst : Function.update b.state (k + 1) b.cur k = b.cur := by
      rw [Function.update_of_ne (by omega), hb_cur]
    refine ⟨hb_w, trivial, ⟨Function.update_self _ _ _, fun t ht => Function.update_of_ne (by omega) _ _,
      fun x hx => by rw [hst, Function.update_self] at hx; exact absurd Iff.rfl hx,
      fun y hy => Or.inl hy⟩, ?_⟩
    simp only [hst, if_pos he, mul_one, gateStep]
  · simp only [if_neg he, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hstW : Function.update b.state (k + 1) (white e b.cur) k = b.cur := by
      rw [Function.update_of_ne (by omega), hb_cur]
    have hstB : Function.update b.state (k + 1) (black e b.cur) k = b.cur := by
      rw [Function.update_of_ne (by omega), hb_cur]
    have h_either : e.1 ∈ b.cur ∨ e.2 ∈ b.cur :=
      Classical.byContradiction fun h => by
        push_neg at h; exact he (iff_of_false h.1 h.2)
    refine ⟨fun b' hb' => by rcases hb' with rfl | rfl <;> linarith, by ring, fun b' hb' => ?_, ?_⟩
    · rcases hb' with rfl | rfl
      · refine ⟨Function.update_self _ _ _, fun t ht => Function.update_of_ne (by omega) _ _,
          fun x hx => ?_, fun y hy => Or.inl ((erase_subset _ _) ((erase_subset _ _) hy))⟩
        dsimp only at hx ⊢
        rw [hstW, Function.update_self] at hx
        rw [hstW]
        refine ⟨he, Classical.byContradiction fun hne => ?_⟩
        push_neg at hne
        exact hx (by simp [white, hne.1, hne.2])
      · refine ⟨Function.update_self _ _ _, fun t ht => Function.update_of_ne (by omega) _ _,
          fun x hx => ?_, fun y hy => ?_⟩
        · dsimp only at hx ⊢
          rw [hstB, Function.update_self] at hx
          rw [hstB]
          refine ⟨he, Classical.byContradiction fun hne => ?_⟩
          push_neg at hne
          exact hx (by simp [black, hne.1, hne.2])
        · simp only [black, mem_insert] at hy
          rcases hy with rfl | rfl | hy
          · exact Or.inr ⟨Or.inl rfl, h_either⟩
          · exact Or.inr ⟨Or.inr rfl, h_either⟩
          · exact Or.inl hy
    · dsimp only; simp only [hstW, hstB, if_neg he, gateStep]; ring

/-- Running `k` gates of `es` preserves total weight, matches `evalList (es.take k)`, and
produces valid `follows` trajectories! -/
theorem runGroupPrefix_props (es : List Edge) (k : ℕ) (hk : k ≤ es.length)
    (init : List GroupBranch)
    (hinit_w : ∀ b ∈ init, 0 ≤ b.w)
    (hinit_st : ∀ b ∈ init, b.state 0 = b.cur) :
    let out := runGroupPrefix es k init
    (∀ b ∈ out, 0 ≤ b.w) ∧
    (out.map (·.w)).sum = (init.map (·.w)).sum ∧
    (∀ b ∈ out, b.state k = b.cur ∧ follows k (listEdgeFn es) b.state ∧
      ∃ b₀ ∈ init, b.state 0 = b₀.cur) ∧
    (∀ f : TestFn,
      (out.map fun b => b.w * (4 / 5 : ℝ) ^ (active k (listEdgeFn es) b.state).card * f b.cur).sum =
      (init.map fun b => b.w * evalList (es.take k) f b.cur).sum) := by
  induction k with
  | zero =>
    refine ⟨hinit_w, rfl, fun b hb => ⟨hinit_st b hb, by simp [follows], b, hb, hinit_st b hb⟩, fun f => ?_⟩
    simp [runGroupPrefix, active, evalList]
  | succ k ih =>
    have hk' : k ≤ es.length := Nat.le_of_succ_le hk
    obtain ⟨hw_k, hsum_k, hst_k, heval_k⟩ := ih hk'
    set prev := runGroupPrefix es k init
    change (∀ b ∈ prev.flatMap (splitBranch (listEdgeFn es k) k), 0 ≤ b.w) ∧
      ((prev.flatMap (splitBranch (listEdgeFn es k) k)).map (·.w)).sum = (init.map (·.w)).sum ∧
      (∀ b ∈ prev.flatMap (splitBranch (listEdgeFn es k) k),
        b.state (k + 1) = b.cur ∧ follows (k + 1) (listEdgeFn es) b.state ∧
        ∃ b₀ ∈ init, b.state 0 = b₀.cur) ∧
      (∀ f : TestFn,
        ((prev.flatMap (splitBranch (listEdgeFn es k) k)).map fun b =>
          b.w * (4 / 5 : ℝ) ^ (active (k + 1) (listEdgeFn es) b.state).card * f b.cur).sum =
        (init.map fun b => b.w * evalList (es.take (k + 1)) f b.cur).sum)
    have hsp := fun b (hb : b ∈ prev) (f : TestFn) =>
      splitBranch_props (listEdgeFn es k) k b (hst_k b hb).1 (hw_k b hb) f
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b' hb'
      rcases List.mem_flatMap.mp hb' with ⟨b, hb, hb'm⟩
      exact (hsp b hb (fun _ => 0)).1 b' hb'm
    · rw [List.map_flatMap, sum_flatMap_eq]
      have hmap : prev.map (fun b => ((splitBranch (listEdgeFn es k) k b).map (·.w)).sum) =
          prev.map (·.w) := List.map_congr_left fun b hb => (hsp b hb (fun _ => 0)).2.1
      rw [hmap, hsum_k]
    · intro b' hb'
      rcases List.mem_flatMap.mp hb' with ⟨b, hb, hb'm⟩
      have hbp := (hsp b hb (fun _ => 0)).2.2.1 b' hb'm
      obtain ⟨hcur, hfol, b₀, hb₀, h0⟩ := hst_k b hb
      refine ⟨hbp.1, ?_, b₀, hb₀, by rw [hbp.2.1 0 (Nat.zero_le k), h0]⟩
      intro t ht x hx
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
      · exact hbp.2.2.1 x hx
      · rw [hbp.2.1 t (le_of_lt hlt)] at hx ⊢
        rw [hbp.2.1 (t + 1) hlt] at hx
        exact hfol t hlt x hx
    · intro f
      rw [List.map_flatMap, sum_flatMap_eq]
      have hterm : ∀ b ∈ prev,
          ((splitBranch (listEdgeFn es k) k b).map fun b' =>
            b'.w * (4 / 5 : ℝ) ^ (active (k + 1) (listEdgeFn es) b'.state).card * f b'.cur).sum =
          b.w * (4 / 5 : ℝ) ^ (active k (listEdgeFn es) b.state).card * gateStep (listEdgeFn es k) f b.cur := by
        intro b hb
        have hact : ∀ b' ∈ splitBranch (listEdgeFn es k) k b,
            (4 / 5 : ℝ) ^ (active (k + 1) (listEdgeFn es) b'.state).card =
            (4 / 5 : ℝ) ^ (active k (listEdgeFn es) b.state).card *
              (if (listEdgeFn es k).1 ∈ b'.state k ↔ (listEdgeFn es k).2 ∈ b'.state k then 1 else 4 / 5) := by
          intro b' hb'
          have hbp := (hsp b hb f).2.2.1 b' hb'
          have hactive_k : active k (listEdgeFn es) b'.state = active k (listEdgeFn es) b.state := by
            apply filter_congr; intro t ht
            rw [hbp.2.1 t (le_of_lt (mem_range.mp ht))]
          have hnot : k ∉ active k (listEdgeFn es) b'.state := by simp [active]
          rw [active, range_add_one, filter_insert]
          by_cases hlike : (listEdgeFn es k).1 ∈ b'.state k ↔ (listEdgeFn es k).2 ∈ b'.state k
          · simp only [hlike, not_true_eq_false, ↓reduceIte, mul_one]
            change (4 / 5 : ℝ) ^ (active k (listEdgeFn es) b'.state).card = _
            rw [hactive_k]
          · simp only [if_pos hlike, if_neg hlike]
            change (4 / 5 : ℝ) ^ (insert k (active k (listEdgeFn es) b'.state)).card = _
            rw [card_insert_of_not_mem hnot, hactive_k, pow_succ]
        have hrew : ((splitBranch (listEdgeFn es k) k b).map fun b' =>
            b'.w * (4 / 5 : ℝ) ^ (active (k + 1) (listEdgeFn es) b'.state).card * f b'.cur) =
            ((splitBranch (listEdgeFn es k) k b).map fun b' =>
              (4 / 5 : ℝ) ^ (active k (listEdgeFn es) b.state).card *
                (b'.w * (if (listEdgeFn es k).1 ∈ b'.state k ↔ (listEdgeFn es k).2 ∈ b'.state k
                  then (1 : ℝ) else 4 / 5) * f b'.cur)) :=
          List.map_congr_left fun b' hb' => by rw [hact b' hb']; ring
        rw [hrew, sum_map_const_mul, (hsp b hb f).2.2.2]
        ring
      have hmap : prev.map (fun b =>
          ((splitBranch (listEdgeFn es k) k b).map fun b' =>
            b'.w * (4 / 5 : ℝ) ^ (active (k + 1) (listEdgeFn es) b'.state).card * f b'.cur).sum) =
          prev.map (fun b =>
            b.w * (4 / 5 : ℝ) ^ (active k (listEdgeFn es) b.state).card * gateStep (listEdgeFn es k) f b.cur) :=
        List.map_congr_left hterm
      rw [hmap, heval_k (gateStep (listEdgeFn es k) f)]
      have hlt_k : k < es.length := Nat.lt_of_succ_le hk
      have htake : es.take (k + 1) = es.take k ++ [listEdgeFn es k] := by
        rw [List.take_succ, List.getElem?_eq_getElem hlt_k, Option.toList_some]
        simp only [listEdgeFn, hlt_k, ↓reduceDIte, List.get_eq_getElem]
      rw [htake, evalList_append]
      rfl

/-- Manhattan distance on `Point = ℕ × ℕ`. -/
def ptDist (p q : Point) : ℕ :=
  natDist p.1 q.1 + natDist p.2 q.2

theorem ptDist_siteToPoint {L : ℕ} (x y : Site L) :
    ptDist (siteToPoint x) (siteToPoint y) = gridDist x y :=
  (gridDist_eq_natDist x y).symm

theorem ptDist_triangle (p q r : Point) : ptDist p r ≤ ptDist p q + ptDist q r := by
  unfold ptDist natDist; omega

theorem ptDist_symm (p q : Point) : ptDist p q = ptDist q p := by
  unfold ptDist natDist; omega

/-- Across a pairwise vertex-disjoint matching list `M` of nearest-neighbor edges,
EVERY black site after running `M` is within `ptDist ≤ 1` of a black site before `M`! -/
theorem matching_layer_spread (M : List Edge)
    (hnn : ∀ e ∈ M, ptDist e.1 e.2 = 1)
    (hdisj : M.Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (k : ℕ) (hk : k ≤ M.length) (S₀ : Labels) (b : GroupBranch)
    (hb : b ∈ runGroupPrefix M k [⟨1, S₀, fun _ => S₀⟩]) :
    (∀ y ∈ b.cur, ∃ x ∈ S₀, ptDist x y ≤ 1) ∧
    (∀ e ∈ M.drop k, (e.1 ∈ b.cur ↔ e.1 ∈ S₀) ∧ (e.2 ∈ b.cur ↔ e.2 ∈ S₀)) := by
  induction k generalizing b with
  | zero =>
    simp only [runGroupPrefix, List.mem_singleton] at hb
    subst hb
    exact ⟨fun y hy => ⟨y, hy, by unfold ptDist natDist; omega⟩, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  | succ k ih =>
    rcases List.mem_flatMap.mp hb with ⟨b_prev, hb_prev, hb_sp⟩
    obtain ⟨hprev_sp, hprev_un⟩ := ih (Nat.le_of_succ_le hk) b_prev hb_prev
    have hlt_k : k < M.length := Nat.lt_of_succ_le hk
    have hk_mem : listEdgeFn M k ∈ M.drop k := by
      simp only [listEdgeFn, hlt_k, ↓reduceDIte]
      have hget : M.get ⟨k, hlt_k⟩ = (M.drop k).get ⟨0, by simp; omega⟩ := by simp
      rw [hget]; exact List.get_mem _ _
    have hk_in_M : listEdgeFn M k ∈ M := List.mem_of_mem_drop hk_mem
    have hnn_k : ptDist (listEdgeFn M k).1 (listEdgeFn M k).2 = 1 := hnn _ hk_in_M
    have hst_prev := (runGroupPrefix_props M k (Nat.le_of_succ_le hk) [⟨1, S₀, fun _ => S₀⟩]
      (by simp) (by simp)).2.2.1 b_prev hb_prev
    have hw_prev := (runGroupPrefix_props M k (Nat.le_of_succ_le hk) [⟨1, S₀, fun _ => S₀⟩]
      (by simp) (by simp)).1 b_prev hb_prev
    have hsp := (splitBranch_props (listEdgeFn M k) k b_prev hst_prev.1 hw_prev (fun _ => 0)).2.2.1 b hb_sp
    have hun_k := hprev_un (listEdgeFn M k) hk_mem
    refine ⟨fun y hy => ?_, fun e' he' => ?_⟩
    · rcases hsp.2.2.2 y hy with hy_prev | ⟨hor_y, hor_cur⟩
      · exact hprev_sp y hy_prev
      · -- At least one endpoint of `e_k` is in `b_prev.cur`, hence (by `hun_k`) ALREADY in `S₀`!
        rcases hor_cur with h1 | h2
        · have h1S0 : (listEdgeFn M k).1 ∈ S₀ := hun_k.1.mp h1
          rcases hor_y with rfl | rfl
          · exact ⟨_, h1S0, by unfold ptDist natDist; omega⟩
          · exact ⟨_, h1S0, by omega⟩
        · have h2S0 : (listEdgeFn M k).2 ∈ S₀ := hun_k.2.mp h2
          rcases hor_y with rfl | rfl
          · exact ⟨_, h2S0, by rw [ptDist_symm]; omega⟩
          · exact ⟨_, h2S0, by unfold ptDist natDist; omega⟩
    · -- `e' ∈ M.drop (k + 1)` is vertex-disjoint from `listEdgeFn M k`!
      have hdrop_cons : M.drop k = listEdgeFn M k :: M.drop (k + 1) := by
        simp only [listEdgeFn, hlt_k, ↓reduceDIte, List.get_eq_getElem]
        exact List.drop_eq_getElem_cons hlt_k
      have hpw_drop : (M.drop k).Pairwise (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :=
        List.Pairwise.drop hdisj
      rw [hdrop_cons, List.pairwise_cons] at hpw_drop
      have hne := hpw_drop.1 e' he'
      have he'_prev := hprev_un e' (hdrop_cons ▸ List.mem_cons_of_mem _ he')
      have hsame : ∀ x, x ≠ (listEdgeFn M k).1 → x ≠ (listEdgeFn M k).2 → (x ∈ b.cur ↔ x ∈ b_prev.cur) := by
        intro x hx1 hx2
        have hch := hsp.2.2.1 x
        rw [hsp.1, hsp.2.1 k le_rfl, hst_prev.1] at hch
        exact Classical.byContradiction fun hne_iff => by
          have := (hch (fun h => hne_iff h.symm)).2
          rcases this with rfl | rfl
          · exact hx1 rfl
          · exact hx2 rfl
      exact ⟨(hsame e'.1 hne.1.symm hne.2.2.1.symm).trans he'_prev.1,
             (hsame e'.2 hne.2.1.symm hne.2.2.2.symm).trans he'_prev.2⟩

/-- Helper: `layerEdgesPts` is a pairwise vertex-disjoint matching of `ptDist = 1` edges! -/
theorem layerEdgesPts_matching {L : ℕ} (V P_star : Finset (Site L)) (d ℓ : ℕ) :
    (∀ e ∈ layerEdgesPts V P_star d ℓ, ptDist e.1 e.2 = 1) ∧
    (layerEdgesPts V P_star d ℓ).Pairwise
      (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
  have hnodup_h : ∀ p, (horizMatching L p).Nodup := fun p => by
    unfold horizMatching
    refine List.nodup_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · refine List.Nodup.filterMap (fun c₁ c₂ e h1 h2 => ?_) (List.nodup_finRange L)
      rw [Option.mem_def] at h1 h2
      split_ifs at h1 h2
      have hEq : ((r, c₁), (r, (⟨c₁.1 + 1, _⟩ : Fin L))) = ((r, c₂), (r, (⟨c₂.1 + 1, _⟩ : Fin L))) :=
        Option.some.inj (h1.trans h2.symm)
      exact congrArg (fun p => p.1.2) hEq
    · refine List.Pairwise.imp (fun {r₁ r₂} hne e he1 he2 => ?_) (List.nodup_finRange L)
      rcases List.mem_filterMap.mp he1 with ⟨c₁, _, h1⟩
      rcases List.mem_filterMap.mp he2 with ⟨c₂, _, h2⟩
      split_ifs at h1 h2
      have hEq := Option.some.inj (h1.trans h2.symm)
      exact hne (congrArg (fun p => p.1.1) hEq)
  have hnodup_v : ∀ p, (vertMatching L p).Nodup := fun p => by
    unfold vertMatching
    refine List.nodup_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
    · refine List.Nodup.filterMap (fun c₁ c₂ e h1 h2 => ?_) (List.nodup_finRange L)
      rw [Option.mem_def] at h1 h2
      split_ifs at h1 h2
      have hEq : ((r, c₁), ((⟨r.1 + 1, _⟩ : Fin L), c₁)) = ((r, c₂), ((⟨r.1 + 1, _⟩ : Fin L), c₂)) :=
        Option.some.inj (h1.trans h2.symm)
      exact congrArg (fun p => p.1.2) hEq
    · refine List.Pairwise.imp (fun {r₁ r₂} hne e he1 he2 => ?_) (List.nodup_finRange L)
      rcases List.mem_filterMap.mp he1 with ⟨c₁, _, h1⟩
      rcases List.mem_filterMap.mp he2 with ⟨c₂, _, h2⟩
      split_ifs at h1 h2
      have hEq := Option.some.inj (h1.trans h2.symm)
      exact hne (congrArg (fun p => p.1.1) hEq)
  have hnodup_m : (matchingEdges L ⟨ℓ % 4, Nat.mod_lt _ (by decide)⟩).Nodup := by
    unfold matchingEdges
    split <;> first | exact hnodup_h _ | exact hnodup_v _
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_filterMap.mp he with ⟨ep, hm, hsome⟩
    split_ifs at hsome with _
    injection hsome with hEq; subst hEq
    rw [ptDist_siteToPoint]
    exact (matchingEdges_proper hm).2
  · unfold layerEdgesPts
    have hpw_m : (matchingEdges L ⟨ℓ % 4, Nat.mod_lt _ (by decide)⟩).Pairwise
        (fun ep₁ ep₂ => ep₁.1 ≠ ep₂.1 ∧ ep₁.1 ≠ ep₂.2 ∧ ep₁.2 ≠ ep₂.1 ∧ ep₁.2 ≠ ep₂.2) :=
      List.Pairwise.imp_of_mem (fun {a b} ha hb hne => matchingEdges_disjoint ha hb hne) hnodup_m
    refine List.Pairwise.filterMap (f := fun e => if inTerminalG V P_star d ℓ e
        then some (siteToPoint e.1, siteToPoint e.2) else none) ?_ hpw_m
    intro ep₁ ep₂ hdisj e₁ he₁ e₂ he₂
    dsimp only at he₁ he₂
    rw [Option.mem_def] at he₁ he₂
    split_ifs at he₁ he₂
    injection he₁ with h1; injection he₂ with h2; subst h1; subst h2
    exact ⟨fun h => hdisj.1 (siteToPoint_injective L h),
           fun h => hdisj.2.1 (siteToPoint_injective L h),
           fun h => hdisj.2.2.1 (siteToPoint_injective L h),
           fun h => hdisj.2.2.2 (siteToPoint_injective L h)⟩

/-- Helper: `flowList` along a single vertex-disjoint matching layer only puts positive weight
on `T` whose elements are all within `ptDist ≤ 1` of some element in the support of `a`! -/
theorem flowList_matching_support {V : Labels} (M : List Edge)
    (hM_in : ∀ e ∈ M, e.1 ∈ V ∧ e.2 ∈ V)
    (hnn : ∀ e ∈ M, ptDist e.1 e.2 = 1)
    (hdisj : M.Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    {a : Labels → ℝ} (ha_nn : ∀ S ∈ V.powerset, 0 ≤ a S)
    {P : Labels → Prop} (ha_supp : ∀ S ∈ V.powerset, 0 < a S → P S)
    {T : Labels} (hT : T ∈ V.powerset) (hpos : 0 < flowList V M a T) :
    ∃ S ∈ V.powerset, P S ∧ ∀ y ∈ T, ∃ x ∈ S, ptDist x y ≤ 1 := by
  -- Use `runGroupPrefix_props` with `f R = if R = T then 1 else 0`!
  let init : List GroupBranch := V.powerset.toList.map fun S => ⟨a S, S, fun _ => S⟩
  have hinit_w : ∀ b ∈ init, 0 ≤ b.w := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact ha_nn S (Finset.mem_toList.mp hS)
  have hprops := runGroupPrefix_props M M.length le_rfl init hinit_w
    (fun b hb => by rcases List.mem_map.mp hb with ⟨S, _, rfl⟩; rfl)
  have hev := hprops.2.2.2 (fun R => if R = T then (1 : ℝ) else 0)
  rw [List.take_length] at hev
  have hrhs : (init.map fun b => b.w * evalList M (fun R => if R = T then 1 else 0) b.cur).sum =
      flowList V M a T := by
    dsimp only [init]
    rw [List.map_map]
    change (V.powerset.toList.map fun S => a S * evalList M (fun R => if R = T then 1 else 0) S).sum = _
    rw [sum_map_toList, ← flowList_adjoint M hM_in]
    simp [hT]
  rw [hrhs] at hev
  have hex_b : ∃ b ∈ runGroupPrefix M M.length init, 0 < b.w ∧ b.cur = T :=
    Classical.byContradiction fun hno => by
      have hzero : ((runGroupPrefix M M.length init).map fun b =>
          b.w * (4 / 5 : ℝ) ^ (active M.length (listEdgeFn M) b.state).card *
            (if b.cur = T then (1 : ℝ) else 0)).sum ≤ 0 := by
        refine list_sum_nonpos _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        by_cases hcur : b.cur = T
        · have hbw : ¬ (0 < b.w) := fun hp => hno ⟨b, hb, hp, hcur⟩
          have hbw0 : b.w = 0 := le_antisymm (le_of_not_gt hbw) (hprops.1 b hb)
          simp [hbw0]
        · simp [hcur]
      linarith
  obtain ⟨b, hb_mem, hbw_pos, hcur_T⟩ := hex_b
  have hlin : ∀ (k : ℕ) (L : List GroupBranch) (b : GroupBranch),
      b ∈ runGroupPrefix M k L ↔ ∃ b₀ ∈ L, b ∈ runGroupPrefix M k [b₀] := by
    intro k
    induction k with
    | zero => intro L b; simp [runGroupPrefix]
    | succ k ih =>
      intro L b
      rw [runGroupPrefix, List.mem_flatMap]
      constructor
      · rintro ⟨bp, hbp, hsp⟩
        obtain ⟨b₀, hb₀, hbp0⟩ := (ih L bp).mp hbp
        exact ⟨b₀, hb₀, List.mem_flatMap.mpr ⟨bp, hbp0, hsp⟩⟩
      · rintro ⟨b₀, hb₀, hmem⟩
        rcases List.mem_flatMap.mp hmem with ⟨bp, hbp0, hsp⟩
        exact ⟨bp, (ih L bp).mpr ⟨b₀, hb₀, hbp0⟩, hsp⟩
  obtain ⟨b₀, hb₀_init, hb_from⟩ := (hlin M.length init b).mp hb_mem
  rcases List.mem_map.mp hb₀_init with ⟨S, hS_mem, rfl⟩
  have hS_pow : S ∈ V.powerset := Finset.mem_toList.mp hS_mem
  have haS_pos : 0 < a S := Classical.byContradiction fun hle => by
    have haS0 : a S = 0 := le_antisymm (le_of_not_gt hle) (ha_nn S hS_pow)
    have hsum0 := (runGroupPrefix_props M M.length le_rfl [⟨a S, S, fun _ => S⟩]
      (by simp [haS0]) (by simp)).2.1
    simp only [haS0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum0
    have hnn_all := (runGroupPrefix_props M M.length le_rfl [⟨0, S, fun _ => S⟩]
      (by simp) (by simp)).1
    have hle_sum : b.w ≤ ((runGroupPrefix M M.length [⟨0, S, fun _ => S⟩]).map (·.w)).sum := by
      rw [haS0] at hb_from
      exact List.single_le_sum (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hnn_all u hu)
        b.w (List.mem_map.mpr ⟨b, hb_from, rfl⟩)
    linarith
  have hscale_mem : ∀ (k : ℕ) (c : ℝ) (S : Labels) (b : GroupBranch),
      b ∈ runGroupPrefix M k [⟨c, S, fun _ => S⟩] →
      ∃ b₁ ∈ runGroupPrefix M k [⟨1, S, fun _ => S⟩], b₁.cur = b.cur := by
    intro k
    induction k with
    | zero =>
      intro c S b hb; simp only [runGroupPrefix, List.mem_singleton] at hb; subst hb
      exact ⟨⟨1, S, fun _ => S⟩, by simp [runGroupPrefix], rfl⟩
    | succ k ih =>
      intro c S b hb
      rcases List.mem_flatMap.mp hb with ⟨bp, hbp, hsp⟩
      obtain ⟨bp₁, hbp₁, hcur_eq⟩ := ih c S bp hbp
      unfold splitBranch at hsp
      by_cases hlike : (listEdgeFn M k).1 ∈ bp.cur ↔ (listEdgeFn M k).2 ∈ bp.cur
      · rw [if_pos hlike, List.mem_singleton] at hsp; subst hsp
        refine ⟨⟨bp₁.w, bp₁.cur, Function.update bp₁.state (k + 1) bp₁.cur⟩, ?_, hcur_eq⟩
        exact List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_pos (hcur_eq.symm ▸ hlike)]; simp⟩
      · rw [if_neg hlike, List.mem_cons, List.mem_singleton] at hsp
        rcases hsp with rfl | rfl
        · refine ⟨⟨bp₁.w / 2, white (listEdgeFn M k) bp₁.cur,
            Function.update bp₁.state (k + 1) (white (listEdgeFn M k) bp₁.cur)⟩, ?_, by dsimp only; rw [hcur_eq]⟩
          exact List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_neg (hcur_eq.symm ▸ hlike)]; simp⟩
        · refine ⟨⟨bp₁.w / 2, black (listEdgeFn M k) bp₁.cur,
            Function.update bp₁.state (k + 1) (black (listEdgeFn M k) bp₁.cur)⟩, ?_, by dsimp only; rw [hcur_eq]⟩
          exact List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_neg (hcur_eq.symm ▸ hlike)]; simp⟩
  obtain ⟨b₁, hb₁, hcur₁⟩ := hscale_mem M.length (a S) S b hb_from
  have hspr := (matching_layer_spread M hnn hdisj M.length le_rfl S b₁ hb₁).1
  rw [hcur₁, hcur_T] at hspr
  exact ⟨S, hS_pow, ha_supp S hS_pow haS_pos, hspr⟩

/-- One complete multi-group branch across `m` 4-layer groups (`states j` is the trajectory
of group `j`). Using `ℕ → ℕ → Labels` eliminates all dependent-index overhead. -/
structure MultiBranch where
  w : ℝ
  cur : Labels
  states : ℕ → ℕ → Labels

/-- Extend a list of `MultiBranch`es through group `idx` with gate list `gs`. -/
def stepMultiGroup (gs : List Edge) (idx : ℕ) (branches : List MultiBranch) : List MultiBranch :=
  branches.flatMap fun mb =>
    (runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map fun gb =>
      ⟨gb.w, gb.cur, Function.update mb.states idx gb.state⟩

/-- Run the first `m` groups `groupOf 0, ..., groupOf (m - 1)` sequentially. -/
def runMultiPrefix (groupOf : ℕ → List Edge) : ℕ → List MultiBranch → List MultiBranch
  | 0, init => init
  | m + 1, init => stepMultiGroup (groupOf m) m (runMultiPrefix groupOf m init)

/-- Helper: `4`-layer group spread (`≤ 4` steps of `ptDist ≤ 1` when `gs = M₀ ++ M₁ ++ M₂ ++ M₃`). -/
theorem four_matching_group_spread (M₀ M₁ M₂ M₃ : List Edge)
    (h0 : (∀ e ∈ M₀, ptDist e.1 e.2 = 1) ∧ M₀.Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (h1 : (∀ e ∈ M₁, ptDist e.1 e.2 = 1) ∧ M₁.Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (h2 : (∀ e ∈ M₂, ptDist e.1 e.2 = 1) ∧ M₂.Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (h3 : (∀ e ∈ M₃, ptDist e.1 e.2 = 1) ∧ M₃.Pairwise fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (S₀ : Labels) (w : ℝ) (gb : GroupBranch)
    (hgb : gb ∈ runGroupPrefix (M₀ ++ M₁ ++ M₂ ++ M₃) (M₀ ++ M₁ ++ M₂ ++ M₃).length [⟨w, S₀, fun _ => S₀⟩]) :
    ∀ y ∈ gb.cur, ∃ x ∈ S₀, ptDist x y ≤ 4 := by
  have hsplit_cur : ∀ (A B : List Edge) (w : ℝ) (S : Labels) (gb : GroupBranch),
      gb ∈ runGroupPrefix (A ++ B) (A ++ B).length [⟨w, S, fun _ => S⟩] →
      ∃ gbA ∈ runGroupPrefix A A.length [⟨1, S, fun _ => S⟩],
      ∃ gbB ∈ runGroupPrefix B B.length [⟨1, gbA.cur, fun _ => gbA.cur⟩],
        gbB.cur = gb.cur := by
    intro A B w S gb hmem
    have hgen : ∀ (k : ℕ) (hk : k ≤ B.length) (gb : GroupBranch),
        gb ∈ runGroupPrefix (A ++ B) (A.length + k) [⟨w, S, fun _ => S⟩] →
        ∃ gbA ∈ runGroupPrefix A A.length [⟨1, S, fun _ => S⟩],
        ∃ gbB ∈ runGroupPrefix B k [⟨1, gbA.cur, fun _ => gbA.cur⟩],
          gbB.cur = gb.cur := by
      intro k
      induction k with
      | zero =>
        intro _ gb hmem
        have hprefA : ∀ (m : ℕ) (hm : m ≤ A.length) (gb : GroupBranch),
            gb ∈ runGroupPrefix (A ++ B) m [⟨w, S, fun _ => S⟩] →
            ∃ gb₁ ∈ runGroupPrefix A m [⟨1, S, fun _ => S⟩], gb₁.cur = gb.cur := by
          intro m
          induction m with
          | zero =>
            intro _ gb h; simp only [runGroupPrefix, List.mem_singleton] at h; subst h
            exact ⟨⟨1, S, fun _ => S⟩, by simp [runGroupPrefix], rfl⟩
          | succ m ihm =>
            intro hm gb h
            rcases List.mem_flatMap.mp h with ⟨bp, hbp, hsp⟩
            obtain ⟨bp₁, hbp₁, hceq⟩ := ihm (Nat.le_of_succ_le hm) bp hbp
            have hm_lt : m < A.length := Nat.lt_of_succ_le hm
            have hlt : m < (A ++ B).length := by rw [List.length_append]; omega
            have he_eq : listEdgeFn (A ++ B) m = listEdgeFn A m := by
              simp only [listEdgeFn, hlt, hm_lt, ↓reduceDIte, List.get_eq_getElem]
              exact List.getElem_append_left hm_lt
            rw [he_eq] at hsp
            unfold splitBranch at hsp
            by_cases hl : (listEdgeFn A m).1 ∈ bp.cur ↔ (listEdgeFn A m).2 ∈ bp.cur
            · rw [if_pos hl, List.mem_singleton] at hsp; subst hsp
              exact ⟨⟨bp₁.w, bp₁.cur, Function.update bp₁.state (m + 1) bp₁.cur⟩,
                List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_pos (hceq.symm ▸ hl)]; simp⟩, hceq⟩
            · rw [if_neg hl, List.mem_cons, List.mem_singleton] at hsp
              rcases hsp with rfl | rfl
              · exact ⟨⟨bp₁.w / 2, white (listEdgeFn A m) bp₁.cur,
                  Function.update bp₁.state (m + 1) (white (listEdgeFn A m) bp₁.cur)⟩,
                  List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_neg (hceq.symm ▸ hl)]; simp⟩,
                  by dsimp only; rw [hceq]⟩
              · exact ⟨⟨bp₁.w / 2, black (listEdgeFn A m) bp₁.cur,
                  Function.update bp₁.state (m + 1) (black (listEdgeFn A m) bp₁.cur)⟩,
                  List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_neg (hceq.symm ▸ hl)]; simp⟩,
                  by dsimp only; rw [hceq]⟩
        obtain ⟨gbA, hgbA, hceq⟩ := hprefA A.length le_rfl gb hmem
        exact ⟨gbA, hgbA, ⟨1, gbA.cur, fun _ => gbA.cur⟩, by simp [runGroupPrefix], hceq⟩
      | succ k ihk =>
        intro hk gb hmem
        rw [Nat.add_succ] at hmem
        rcases List.mem_flatMap.mp hmem with ⟨bp, hbp, hsp⟩
        obtain ⟨gbA, hgbA, bp₁, hbp₁, hceq⟩ := ihk (Nat.le_of_succ_le hk) bp hbp
        have hk_lt : k < B.length := Nat.lt_of_succ_le hk
        have hlt : A.length + k < (A ++ B).length := by rw [List.length_append]; omega
        have he_eq : listEdgeFn (A ++ B) (A.length + k) = listEdgeFn B k := by
          simp only [listEdgeFn, hlt, hk_lt, ↓reduceDIte, List.get_eq_getElem]
          have h1 : (A ++ B)[A.length + k] = B[A.length + k - A.length] :=
            List.getElem_append_right (by omega)
          simpa only [Nat.add_sub_cancel_left] using h1
        rw [he_eq] at hsp
        unfold splitBranch at hsp
        by_cases hl : (listEdgeFn B k).1 ∈ bp.cur ↔ (listEdgeFn B k).2 ∈ bp.cur
        · rw [if_pos hl, List.mem_singleton] at hsp; subst hsp
          exact ⟨gbA, hgbA, ⟨bp₁.w, bp₁.cur, Function.update bp₁.state (k + 1) bp₁.cur⟩,
            List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_pos (hceq.symm ▸ hl)]; simp⟩, hceq⟩
        · rw [if_neg hl, List.mem_cons, List.mem_singleton] at hsp
          rcases hsp with rfl | rfl
          · exact ⟨gbA, hgbA, ⟨bp₁.w / 2, white (listEdgeFn B k) bp₁.cur,
              Function.update bp₁.state (k + 1) (white (listEdgeFn B k) bp₁.cur)⟩,
              List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_neg (hceq.symm ▸ hl)]; simp⟩,
              by dsimp only; rw [hceq]⟩
          · exact ⟨gbA, hgbA, ⟨bp₁.w / 2, black (listEdgeFn B k) bp₁.cur,
              Function.update bp₁.state (k + 1) (black (listEdgeFn B k) bp₁.cur)⟩,
              List.mem_flatMap.mpr ⟨bp₁, hbp₁, by unfold splitBranch; rw [if_neg (hceq.symm ▸ hl)]; simp⟩,
              by dsimp only; rw [hceq]⟩
    rw [List.length_append] at hmem
    exact hgen B.length le_rfl gb hmem
  obtain ⟨g012, hg012, g3, hg3, hcur3⟩ := hsplit_cur (M₀ ++ M₁ ++ M₂) M₃ w S₀ gb hgb
  obtain ⟨g01, hg01, g2, hg2, hcur2⟩ := hsplit_cur (M₀ ++ M₁) M₂ 1 S₀ g012 hg012
  obtain ⟨g0, hg0, g1, hg1, hcur1⟩ := hsplit_cur M₀ M₁ 1 S₀ g01 hg01
  intro y hy
  rw [← hcur3] at hy
  obtain ⟨z3, hz3, hd3⟩ := (matching_layer_spread M₃ h3.1 h3.2 M₃.length le_rfl g012.cur g3 hg3).1 y hy
  rw [← hcur2] at hz3
  obtain ⟨z2, hz2, hd2⟩ := (matching_layer_spread M₂ h2.1 h2.2 M₂.length le_rfl g01.cur g2 hg2).1 z3 hz3
  rw [← hcur1] at hz2
  obtain ⟨z1, hz1, hd1⟩ := (matching_layer_spread M₁ h1.1 h1.2 M₁.length le_rfl g0.cur g1 hg1).1 z2 hz2
  obtain ⟨z0, hz0, hd0⟩ := (matching_layer_spread M₀ h0.1 h0.2 M₀.length le_rfl S₀ g0 hg0).1 z1 hz1
  have ht1 := ptDist_triangle z0 z1 z2
  have ht2 := ptDist_triangle z0 z2 z3
  have ht3 := ptDist_triangle z0 z3 y
  exact ⟨z0, hz0, by omega⟩

/-- Helper: `runGroupPrefix` stays inside `V_pts` whenever `S₀ ⊆ V_pts` and every gate lies in `V_pts`! -/
theorem runGroupPrefix_subset {V_pts : Labels} (es : List Edge)
    (hes : ∀ e ∈ es, e.1 ∈ V_pts ∧ e.2 ∈ V_pts)
    (k : ℕ) (hk : k ≤ es.length) (init : List GroupBranch)
    (hinit : ∀ b ∈ init, b.cur ⊆ V_pts) :
    ∀ b ∈ runGroupPrefix es k init, b.cur ⊆ V_pts := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
    intro b hb
    rcases List.mem_flatMap.mp hb with ⟨bp, hbp, hsp⟩
    have hbp_sub := ih (Nat.le_of_succ_le hk) bp hbp
    have hk_lt : k < es.length := Nat.lt_of_succ_le hk
    have he_in : listEdgeFn es k ∈ es := by
      simp only [listEdgeFn, hk_lt, ↓reduceDIte]; exact List.get_mem _ _
    have ⟨h1, h2⟩ := hes _ he_in
    unfold splitBranch at hsp
    split_ifs at hsp
    · simp only [List.mem_singleton] at hsp; subst hsp; exact hbp_sub
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl
      · exact (erase_subset _ _).trans ((erase_subset _ _).trans hbp_sub)
      · exact insert_subset h1 (insert_subset h2 hbp_sub)

/-- Master invariant theorem for `runMultiPrefix` across `m` 4-layer groups! -/
theorem runMultiPrefix_props {V_pts : Labels} (groupOf : ℕ → List Edge)
    (hgroup_in : ∀ j, ∀ e ∈ groupOf j, e.1 ∈ V_pts ∧ e.2 ∈ V_pts)
    (hgroup_spread : ∀ j w S gb,
      gb ∈ runGroupPrefix (groupOf j) (groupOf j).length [⟨w, S, fun _ => S⟩] →
      ∀ y ∈ gb.cur, ∃ x ∈ S, ptDist x y ≤ 4)
    (m : ℕ) (init : List MultiBranch)
    (hinit_w : ∀ b ∈ init, 0 ≤ b.w)
    (hinit_sub : ∀ b ∈ init, b.cur ⊆ V_pts)
    (A_pts : Labels) (d₀_init : ℕ)
    (hinit_dist : ∀ b ∈ init, ∀ y ∈ b.cur, ∃ a ∈ A_pts, ptDist a y ≤ d₀_init) :
    let out := runMultiPrefix groupOf m init
    (∀ b ∈ out, 0 ≤ b.w) ∧
    (out.map (·.w)).sum = (init.map (·.w)).sum ∧
    (∀ b ∈ out, b.cur ⊆ V_pts ∧
      (∀ y ∈ b.cur, ∃ a ∈ A_pts, ptDist a y ≤ d₀_init + 4 * m) ∧
      (∀ j < m,
        follows (groupOf j).length (listEdgeFn (groupOf j)) (b.states j) ∧
        b.states j 0 ⊆ V_pts ∧
        (∀ y ∈ b.states j 0, ∃ a ∈ A_pts, ptDist a y ≤ d₀_init + 4 * j) ∧
        (∀ y ∈ b.cur, ∃ w ∈ b.states j 0, ptDist w y ≤ 4 * (m - j)))) ∧
    (∀ f : TestFn,
      (out.map fun b =>
        b.w * (4 / 5 : ℝ) ^ (∑ j ∈ range m,
          (active (groupOf j).length (listEdgeFn (groupOf j)) (b.states j)).card) * f b.cur).sum =
      (init.map fun b => b.w * evalList ((List.range m).flatMap groupOf) f b.cur).sum) := by
  induction m with
  | zero =>
    refine ⟨hinit_w, rfl, fun b hb => ⟨hinit_sub b hb, fun y hy => by simpa using hinit_dist b hb y hy,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩, fun f => ?_⟩
    simp [runMultiPrefix, evalList]
  | succ m ih =>
    obtain ⟨hw_m, hsum_m, hinv_m, heval_m⟩ := ih
    set prev := runMultiPrefix groupOf m init
    set gs := groupOf m
    change (∀ b ∈ stepMultiGroup gs m prev, 0 ≤ b.w) ∧
      ((stepMultiGroup gs m prev).map (·.w)).sum = (init.map (·.w)).sum ∧
      (∀ b ∈ stepMultiGroup gs m prev, b.cur ⊆ V_pts ∧
        (∀ y ∈ b.cur, ∃ a ∈ A_pts, ptDist a y ≤ d₀_init + 4 * (m + 1)) ∧
        (∀ j < m + 1,
          follows (groupOf j).length (listEdgeFn (groupOf j)) (b.states j) ∧
          b.states j 0 ⊆ V_pts ∧
          (∀ y ∈ b.states j 0, ∃ a ∈ A_pts, ptDist a y ≤ d₀_init + 4 * j) ∧
          (∀ y ∈ b.cur, ∃ w ∈ b.states j 0, ptDist w y ≤ 4 * (m + 1 - j)))) ∧
      (∀ f : TestFn,
        ((stepMultiGroup gs m prev).map fun b =>
          b.w * (4 / 5 : ℝ) ^ (∑ j ∈ range (m + 1),
            (active (groupOf j).length (listEdgeFn (groupOf j)) (b.states j)).card) * f b.cur).sum =
        (init.map fun b => b.w * evalList ((List.range (m + 1)).flatMap groupOf) f b.cur).sum)
    have hgp := fun mb (hmb : mb ∈ prev) =>
      runGroupPrefix_props gs gs.length le_rfl [⟨mb.w, mb.cur, fun _ => mb.cur⟩]
        (by simp [hw_m mb hmb]) (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_flatMap.mp hb with ⟨mb, hmb, hmap⟩
      rcases List.mem_map.mp hmap with ⟨gb, hgb, rfl⟩
      exact (hgp mb hmb).1 gb hgb
    · unfold stepMultiGroup
      rw [List.map_flatMap, sum_flatMap_eq]
      have hmap : prev.map (fun mb =>
          (((runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map
            fun gb => (⟨gb.w, gb.cur, Function.update mb.states m gb.state⟩ : MultiBranch)).map (·.w)).sum) =
          prev.map (·.w) := List.map_congr_left fun mb hmb => by
        rw [List.map_map]
        have h := (hgp mb hmb).2.1
        simpa using h
      rw [hmap, hsum_m]
    · intro b hb
      rcases List.mem_flatMap.mp hb with ⟨mb, hmb, hmap⟩
      rcases List.mem_map.mp hmap with ⟨gb, hgb, rfl⟩
      obtain ⟨hmb_sub, hmb_dist, hmb_j⟩ := hinv_m mb hmb
      have hgb_props := (hgp mb hmb).2.2.1 gb hgb
      have hgb_0 : gb.state 0 = mb.cur := by
        obtain ⟨b₀, hb₀, heq⟩ := hgb_props.2.2
        simp only [List.mem_singleton] at hb₀; subst hb₀; exact heq
      have hgb_spr := hgroup_spread m mb.w mb.cur gb hgb
      have hgb_sub : gb.cur ⊆ V_pts :=
        runGroupPrefix_subset gs (hgroup_in m) gs.length le_rfl [⟨mb.w, mb.cur, fun _ => mb.cur⟩]
          (by simp [hmb_sub]) gb hgb
      refine ⟨hgb_sub, fun y hy => ?_, fun j hj => ?_⟩
      · obtain ⟨x, hx, hxy⟩ := hgb_spr y hy
        obtain ⟨a, ha, hax⟩ := hmb_dist x hx
        exact ⟨a, ha, (ptDist_triangle a x y).trans (by omega)⟩
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · simp only [Function.update_self, hgb_0]
          refine ⟨hgb_props.2.1, hmb_sub, hmb_dist, fun y hy => ?_⟩
          obtain ⟨x, hx, hxy⟩ := hgb_spr y hy
          exact ⟨x, hx, by omega⟩
        · simp only [Function.update_of_ne (ne_of_lt hlt)]
          obtain ⟨hfol, hsub_j, hdist_j, hback_j⟩ := hmb_j j hlt
          refine ⟨hfol, hsub_j, hdist_j, fun y hy => ?_⟩
          obtain ⟨x, hx, hxy⟩ := hgb_spr y hy
          obtain ⟨w, hw, hwx⟩ := hback_j x hx
          exact ⟨w, hw, (ptDist_triangle w x y).trans (by omega)⟩
    · intro f
      unfold stepMultiGroup
      rw [List.map_flatMap, sum_flatMap_eq]
      have hterm : ∀ mb ∈ prev,
          ((((runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map
            fun gb => (⟨gb.w, gb.cur, Function.update mb.states m gb.state⟩ : MultiBranch)).map fun b =>
            b.w * (4 / 5 : ℝ) ^ (∑ j ∈ range (m + 1),
              (active (groupOf j).length (listEdgeFn (groupOf j)) (b.states j)).card) * f b.cur)).sum =
          mb.w * (4 / 5 : ℝ) ^ (∑ j ∈ range m,
            (active (groupOf j).length (listEdgeFn (groupOf j)) (mb.states j)).card) *
            evalList gs f mb.cur := by
        intro mb hmb
        rw [List.map_map]
        have hsum_exp : ∀ gb : GroupBranch,
            (∑ j ∈ range (m + 1), (active (groupOf j).length (listEdgeFn (groupOf j))
              (Function.update mb.states m gb.state j)).card) =
            (∑ j ∈ range m, (active (groupOf j).length (listEdgeFn (groupOf j)) (mb.states j)).card) +
            (active gs.length (listEdgeFn gs) gb.state).card := fun gb => by
          rw [Finset.sum_range_succ, Function.update_self]
          congr 1
          exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_lt (mem_range.mp hj))]
        have hrew : ((runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map fun gb =>
            gb.w * (4 / 5 : ℝ) ^ (∑ j ∈ range (m + 1),
              (active (groupOf j).length (listEdgeFn (groupOf j))
                (Function.update mb.states m gb.state j)).card) * f gb.cur) =
            ((runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map fun gb =>
              (4 / 5 : ℝ) ^ (∑ j ∈ range m,
                (active (groupOf j).length (listEdgeFn (groupOf j)) (mb.states j)).card) *
              (gb.w * (4 / 5 : ℝ) ^ (active gs.length (listEdgeFn gs) gb.state).card * f gb.cur)) :=
          List.map_congr_left fun gb _ => by rw [hsum_exp gb, pow_add]; ring
        have hev_gs := (hgp mb hmb).2.2.2 f
        rw [List.take_length] at hev_gs
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hev_gs
        change ((runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map fun gb =>
            gb.w * (4 / 5 : ℝ) ^ (∑ j ∈ range (m + 1),
              (active (groupOf j).length (listEdgeFn (groupOf j))
                (Function.update mb.states m gb.state j)).card) * f gb.cur).sum = _
        rw [hrew, sum_map_const_mul, hev_gs]
        ring
      have hmap_eq : prev.map (fun mb =>
          (((runGroupPrefix gs gs.length [⟨mb.w, mb.cur, fun _ => mb.cur⟩]).map
            fun gb => (⟨gb.w, gb.cur, Function.update mb.states m gb.state⟩ : MultiBranch)).map fun b =>
            b.w * (4 / 5 : ℝ) ^ (∑ j ∈ range (m + 1),
              (active (groupOf j).length (listEdgeFn (groupOf j)) (b.states j)).card) * f b.cur).sum) =
          prev.map (fun mb =>
            mb.w * (4 / 5 : ℝ) ^ (∑ j ∈ range m,
              (active (groupOf j).length (listEdgeFn (groupOf j)) (mb.states j)).card) *
              evalList gs f mb.cur) := List.map_congr_left hterm
      rw [hmap_eq, heval_m (evalList gs f)]
      have hflat : (List.range (m + 1)).flatMap groupOf = (List.range m).flatMap groupOf ++ gs := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hflat, evalList_append]

/-- **Concrete Backward `StrictRectanglePaths Z_* mass` (SM Sec. II.D, lines 254–268):** -/
theorem concrete_backward_paths {L d r0 r1 c0 c1 : ℕ}
    (hd : 16 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1)
    (hk_le : A_cells.card ≤ 18 * d)
    (hb_half : 2 * (A_cells ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
      A_cells.card)
    (hempty : A_cells.card ≤ 2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells).card)
    (U_pts : Labels)
    (hU_sub : U_pts ⊆ (A_cells.biUnion (cellSites L d)).image siteToPoint) :
    let V := physRect L d r0 r1 c0 c1
    let V_pts := V.image siteToPoint
    let A_star := A_cells.biUnion (cellSites L d)
    let P_star := Pstar V A_star d
    let t₀ := d / 2
    let bwdHi := (forwardLayersPts V P_star d t₀ (d - t₀)).reverse
    let bwdLo := (forwardLayersPts V P_star d 0 t₀).reverse
    let Z_star := ∑ R ∈ V_pts.powerset, flowList V_pts bwdHi (seedPts V_pts U_pts) R
    let Perm : Finset Labels := V_pts.powerset.filter fun S =>
      ∀ u ∈ A_cells \ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1),
        ∃ x ∈ cellSites L d u, ∃ y ∈ S, ptDist (siteToPoint x) y ≤ d
    let mass := ∑ R ∈ Perm, flowList V_pts (bwdHi ++ bwdLo) (seedPts V_pts U_pts) R
    ∃ p : StrictRectanglePaths Z_star mass, p.d = d ∧ p.k = A_cells.card ∧ p.n = d / 8 := by
  intro V V_pts A_star P_star t₀ bwdHi bwdLo Z_star Perm mass
  let M := N_of_Ld L d * K_of_d d
  let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
  let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
  have hK : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega) hN
  have hx_len : 20 * d ≤ x1 - x0 + 1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x0, x1]; omega
  have hy_len : 20 * d ≤ y1 - y0 + 1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hp : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hx01 : x0 ≤ x1 := by omega
  have hy01 : y0 ≤ y1 := by omega
  have hV_box : V = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hN
  have hA_sub_V : A_star ⊆ V := by
    dsimp only [V, A_star]; rw [physRect_eq_biUnion_cells (by omega) hN]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hA_sub
  have hir := innerRect_props (by omega : 1 ≤ d) hx_len hy_len hxL hyL
  let V_circ := (innerRect L x0 x1 y0 y1 d).image siteToPoint
  have hVc_eq : V_circ = Icc (innerX0 x0 d) (innerX1 L x1 d) ×ˢ Icc (innerY0 y0 d) (innerY1 L y1 d) :=
    boxSites_image_eq hir.2.2.1 hir.2.2.2.1
  have hVc_rect : rectangle V_circ := by
    rw [hVc_eq]; intro a ha b hb z h1 h2 h3 h4
    simp only [mem_product, mem_Icc] at ha hb ⊢; omega
  have hVc_closed : crossClosed V_circ := by
    rw [hVc_eq]; intro x hx y hy
    simp only [mem_product, mem_Icc] at hx hy ⊢; exact ⟨hx.1, hy.2⟩
  have hrev_layer_in_V : ∀ ℓ, ∀ e ∈ (layerEdgesPts V P_star d ℓ).reverse, e.1 ∈ V_pts ∧ e.2 ∈ V_pts := by
    intro ℓ e he
    rw [List.mem_reverse] at he
    rcases List.mem_filterMap.mp he with ⟨ep, _, hsome⟩
    split_ifs at hsome with hG
    injection hsome with hEq; subst hEq
    exact ⟨mem_image_of_mem _ hG.1, mem_image_of_mem _ hG.2.1⟩
  have hrev_layer_matching : ∀ ℓ,
      (∀ e ∈ (layerEdgesPts V P_star d ℓ).reverse, ptDist e.1 e.2 = 1) ∧
      (layerEdgesPts V P_star d ℓ).reverse.Pairwise
        (fun e₁ e₂ => e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := fun ℓ => by
    have hm := layerEdgesPts_matching V P_star d ℓ
    refine ⟨fun e he => hm.1 e (List.mem_reverse.mp he), ?_⟩
    rw [List.pairwise_reverse]
    exact List.Pairwise.imp (fun h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hm.2
  let n := d / 8
  have h4n_le_t0 : 4 * n ≤ t₀ := by dsimp only [n, t₀]; omega
  let bwdGap := (forwardLayersPts V P_star d (4 * n) (t₀ - 4 * n)).reverse
  let bwdMain := (forwardLayersPts V P_star d 0 (4 * n)).reverse
  have hbwdLo_eq : bwdLo = bwdGap ++ bwdMain := by
    dsimp only [bwdLo, bwdGap, bwdMain]
    rw [← List.reverse_append]
    congr 1
    conv_lhs => rw [show t₀ = 4 * n + (t₀ - 4 * n) by omega, forwardLayersPts_add, Nat.zero_add]
  let bwdGroup (j : ℕ) : List Edge :=
    (layerEdgesPts V P_star d (4 * (n - 1 - j) + 3)).reverse ++
    (layerEdgesPts V P_star d (4 * (n - 1 - j) + 2)).reverse ++
    (layerEdgesPts V P_star d (4 * (n - 1 - j) + 1)).reverse ++
    (layerEdgesPts V P_star d (4 * (n - 1 - j))).reverse
  have hbwdGroup_eq : ∀ j, bwdGroup j = (forwardLayersPts V P_star d (4 * (n - 1 - j)) 4).reverse := by
    intro j; unfold bwdGroup forwardLayersPts
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append, Nat.add_zero]
    simp only [List.append_assoc]
  have hmain_flat : (List.range n).flatMap bwdGroup = bwdMain := by
    suffices ∀ m ≤ n, (List.range m).flatMap bwdGroup =
        (forwardLayersPts V P_star d (4 * (n - m)) (4 * m)).reverse by
      simpa using this n le_rfl
    intro m
    induction m with
    | zero => intro _; simp [forwardLayersPts]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ih (Nat.le_of_succ_le hm), hbwdGroup_eq m, ← List.reverse_append]
      congr 1
      have hstep : 4 * (n - (m + 1)) + 4 = 4 * (n - m) := by omega
      have hmul : 4 * (m + 1) = 4 + 4 * m := by ring
      have hidx : n - 1 - m = n - (m + 1) := by omega
      rw [hidx, hmul, forwardLayersPts_add, hstep]
  have hbwdGroup_in : ∀ j, ∀ e ∈ bwdGroup j, e.1 ∈ V_pts ∧ e.2 ∈ V_pts := fun j e he => by
    simp only [bwdGroup, List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact hrev_layer_in_V _ e h
    · exact hrev_layer_in_V _ e h
    · exact hrev_layer_in_V _ e h
    · exact hrev_layer_in_V _ e h
  have hbwdGroup_spread : ∀ j w S gb,
      gb ∈ runGroupPrefix (bwdGroup j) (bwdGroup j).length [⟨w, S, fun _ => S⟩] →
      ∀ y ∈ gb.cur, ∃ x ∈ S, ptDist x y ≤ 4 := fun j w S gb hgb =>
    four_matching_group_spread _ _ _ _
      (hrev_layer_matching _) (hrev_layer_matching _) (hrev_layer_matching _) (hrev_layer_matching _)
      S w gb hgb
  -- Cover lemma: every internal edge `p ∈ gridNNEdges V_circ` appears in `bwdGroup j`!
  have hbwdGroup_cover : ∀ j (p : Edge), p ∈ gridNNEdges V_circ →
      ∃ t < (bwdGroup j).length, listEdgeFn (bwdGroup j) t = p := by
    intro j p hp
    have he1 := gridNNEdges_mem_left hp
    have he2 := gridNNEdges_mem_right hp
    rcases mem_image.mp he1 with ⟨x, hxI, hx_eq⟩
    rcases mem_image.mp he2 with ⟨y, hyI, hy_eq⟩
    have hside : strictSide (siteToPoint x) (siteToPoint y) := by
      rw [hx_eq, hy_eq, strictSide_iff]
      rcases (mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Or.inl h1, h2⟩
      · right; exact ⟨h1, Or.inl h2⟩
    have hdist : gridDist x y = 1 := (gridDist_eq_one_iff_strictSide x y).mpr hside
    obtain ⟨r, hr_m⟩ := four_layers_cover_internal_edge (4 * (n - 1 - j)) hdist
    -- Since both `matchingEdges` and `gridNNEdges` orient edges in increasing coordinate order,
    -- only `(x, y)` can appear!
    have hxy_m : (x, y) ∈ matchingEdges L ⟨(4 * (n - 1 - j) + r.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
      rcases hr_m with h1 | h2
      · exact h1
      · exfalso
        have hp_inc := (mem_filter.mp hp).2
        rw [← hx_eq, ← hy_eq] at hp_inc
        have hme_inc : y.1.1 + 1 = x.1.1 ∧ y.2.1 = x.2.1 ∨ y.1.1 = x.1.1 ∧ y.2.1 + 1 = x.2.1 := by
          unfold matchingEdges at h2
          split at h2
          · have h := mem_horizMatching.mp h2; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_horizMatching.mp h2; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_vertMatching.mp h2; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
          · have h := mem_vertMatching.mp h2; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
        dsimp only [siteToPoint] at hp_inc
        rcases hp_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hme_inc with ⟨c, e⟩ | ⟨c, e⟩ <;> omega
    have hG_xy : inTerminalG V P_star d (4 * (n - 1 - j) + r.1) (x, y) := by
      have hG := innerRect_edges_in_G (by omega : 1 ≤ d) hx01 hy01 hxL hyL hx_len hy_len A_star
        (e := (x, y)) (t := 4 * (n - 1 - j) + r.1) hxI hyI
      rwa [← hV_box] at hG
    have hp_in_layer : p ∈ layerEdgesPts V P_star d (4 * (n - 1 - j) + r.1) :=
      List.mem_filterMap.mpr ⟨(x, y), hxy_m, by rw [if_pos hG_xy, hx_eq, hy_eq]⟩
    have hp_in_grp : p ∈ bwdGroup j := by
      fin_cases r <;> simp only [bwdGroup, List.mem_append, List.mem_reverse]
      · right; simpa using hp_in_layer
      · left; right; simpa using hp_in_layer
      · left; left; right; simpa using hp_in_layer
      · left; left; left; simpa using hp_in_layer
    obtain ⟨idx, hidx⟩ := List.get_of_mem hp_in_grp
    exact ⟨idx.1, idx.2, by dsimp only [listEdgeFn]; rw [dif_pos idx.2]; exact hidx⟩
  -- Intermediate distribution `a_mid` after `bwdHi ++ bwdGap`:
  let a_mid := flowList V_pts (bwdHi ++ bwdGap) (seedPts V_pts U_pts)
  have ha_mid_nn : ∀ S ∈ V_pts.powerset, 0 ≤ a_mid S :=
    flowList_nonneg _ (fun S _ => seedPts_nonneg V_pts U_pts S)
  have ha_mid_sum : ∑ S ∈ V_pts.powerset, a_mid S ≤ Z_star := by
    dsimp only [a_mid, Z_star]
    rw [flowList_append]
    refine flowList_mass_le bwdGap ?_ (flowList_nonneg _ (fun S _ => seedPts_nonneg V_pts U_pts S))
    intro e he
    rw [List.mem_reverse] at he
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    exact hrev_layer_in_V _ e (List.mem_reverse.mpr hek)
  have ha_mid_supp : ∀ S ∈ V_pts.powerset, 0 < a_mid S →
      ∀ y ∈ S, ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ d - 4 * n := by
    have hpre_eq : bwdHi ++ bwdGap = (forwardLayersPts V P_star d (4 * n) (d - 4 * n)).reverse := by
      dsimp only [bwdHi, bwdGap]
      rw [← List.reverse_append, show d - 4 * n = (t₀ - 4 * n) + (d - t₀) by omega,
        forwardLayersPts_add, show 4 * n + (t₀ - 4 * n) = t₀ by omega]
    suffices ∀ m ≤ d, ∀ S ∈ V_pts.powerset,
        0 < flowList V_pts (forwardLayersPts V P_star d (d - m) m).reverse (seedPts V_pts U_pts) S →
        ∀ y ∈ S, ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ m by
      intro S hS hpos
      rw [show a_mid = flowList V_pts (forwardLayersPts V P_star d (4 * n) (d - 4 * n)).reverse
        (seedPts V_pts U_pts) by dsimp only [a_mid]; rw [hpre_eq]] at hpos
      have hres := this (d - 4 * n) (Nat.sub_le d _) S hS
      rw [show d - (d - 4 * n) = 4 * n by omega] at hres
      exact hres hpos
    intro m
    induction m with
    | zero =>
      intro _ S _ hpos y hy
      simp only [forwardLayersPts, List.range_zero, List.flatMap_nil, List.reverse_nil, flowList] at hpos
      have hSU : S ⊆ U_pts := Classical.byContradiction fun hn => by
        rw [seedPts, if_neg hn] at hpos; exact lt_irrefl _ hpos
      exact ⟨y, hU_sub (hSU hy), by unfold ptDist natDist; omega⟩
    | succ m ih =>
      intro hm S hS hpos
      have hsplit : (forwardLayersPts V P_star d (d - (m + 1)) (m + 1)).reverse =
          (forwardLayersPts V P_star d (d - m) m).reverse ++
          (layerEdgesPts V P_star d (d - (m + 1))).reverse := by
        rw [← List.reverse_append]
        congr 1
        have hadd := forwardLayersPts_add V P_star d (d - (m + 1)) 1 m
        rw [show 1 + m = m + 1 by ring, show d - (m + 1) + 1 = d - m by omega] at hadd
        rw [hadd]; congr 1; unfold forwardLayersPts; simp [List.range_succ]
      rw [hsplit, flowList_append] at hpos
      have hM_in := hrev_layer_in_V (d - (m + 1))
      have hM_m := hrev_layer_matching (d - (m + 1))
      obtain ⟨S_prev, _, hSp_dist, hstep_sp⟩ :=
        flowList_matching_support _ hM_in hM_m.1 hM_m.2
          (flowList_nonneg _ (fun R _ => seedPts_nonneg V_pts U_pts R))
          (ih (Nat.le_of_succ_le hm)) hS hpos
      intro y hy
      obtain ⟨x, hxSp, hxy⟩ := hstep_sp y hy
      obtain ⟨a, haA, hax⟩ := hSp_dist x hxSp
      exact ⟨a, haA, (ptDist_triangle a x y).trans (by omega)⟩
  -- Run `runMultiPrefix bwdGroup n` on `suppSet`!
  let suppSet : Finset Labels :=
    V_pts.powerset.filter fun S => ∀ y ∈ S, ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ d - 4 * n
  let initMulti : List MultiBranch := suppSet.toList.map fun S => ⟨a_mid S, S, fun _ _ => ∅⟩
  have hinitMulti_w : ∀ b ∈ initMulti, 0 ≤ b.w := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact ha_mid_nn S (filter_subset _ _ (Finset.mem_toList.mp hS))
  have hinitMulti_sub : ∀ b ∈ initMulti, b.cur ⊆ V_pts := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact mem_powerset.mp (filter_subset _ _ (Finset.mem_toList.mp hS))
  have hinitMulti_dist : ∀ b ∈ initMulti, ∀ y ∈ b.cur,
      ∃ a ∈ A_star.image siteToPoint, ptDist a y ≤ d - 4 * n := fun b hb => by
    rcases List.mem_map.mp hb with ⟨S, hS, rfl⟩
    exact (mem_filter.mp (Finset.mem_toList.mp hS)).2
  have hinitMulti_sum : (initMulti.map (·.w)).sum ≤ Z_star := by
    dsimp only [initMulti]; rw [List.map_map]
    change (suppSet.toList.map a_mid).sum ≤ Z_star
    rw [sum_map_toList]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S hS _ => ha_mid_nn S hS)).trans ha_mid_sum
  obtain ⟨hout_w, hout_sum, hout_inv, hout_eval⟩ :=
    runMultiPrefix_props bwdGroup hbwdGroup_in hbwdGroup_spread n initMulti
      hinitMulti_w hinitMulti_sub (A_star.image siteToPoint) (d - 4 * n) hinitMulti_dist
  -- Filter to branches ending in `Perm`:
  let out := runMultiPrefix bwdGroup n initMulti
  let good := out.filter fun b => decide (b.cur ∈ Perm)
  have hgood_mem : ∀ b ∈ good, b ∈ out ∧ b.cur ∈ Perm := fun b hb => by
    have ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact ⟨h1, of_decide_eq_true h2⟩
  -- For every `b ∈ good` and every `j : Fin n`, build `StrictMarkedSweep d A_cells.card`!
  have hbuild_sweep : ∀ (b : MultiBranch), b ∈ good → ∀ j : Fin n,
      ∃ sw : StrictMarkedSweep d A_cells.card,
        strictUpdates sw = (active (bwdGroup j.1).length (listEdgeFn (bwdGroup j.1)) (b.states j.1)).card := by
    intro b hb j
    have ⟨hb_out, hb_perm⟩ := hgood_mem b hb
    obtain ⟨hfol, hsub_j, hdist_j, hback_j⟩ := (hout_inv b hb_out).2.2 j.1 j.2
    -- 1. White witness boxes: every empty cell center has `ptDist > d` from `A_star`!
    have hwhite_j : ∀ u ∈ (Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells, cellCenter L d u ∉ b.states j.1 0 := by
      intro u hu hmem
      obtain ⟨a_pt, ha_im, had⟩ := hdist_j (cellCenter L d u) hmem
      rcases mem_image.mp ha_im with ⟨a, ha_star, rfl⟩
      rcases mem_biUnion.mp ha_star with ⟨u', hu'A, hau'⟩
      have hcell_eq : cellOf L d a = u' := (mem_filter.mp hau').2
      have hne : cellOf L d a ≠ u := by
        rw [hcell_eq]; intro heq; exact (mem_sdiff.mp hu).2 (heq ▸ hu'A)
      have hgt := cellCenter_dist_gt_d (by omega : 1 ≤ d) hN hne
      have hdist_le : ptDist (siteToPoint a) (cellCenter L d u) ≤ d := by
        have hle_d : d - 4 * n + 4 * j.1 ≤ d := by omega
        exact had.trans hle_d
      rw [ptDist_symm] at hdist_le
      unfold ptDist siteToPoint at hdist_le
      dsimp only at hdist_le
      omega
    obtain ⟨wb⟩ := white_witness_boxes (by omega : 1 ≤ d) hN hr hc hrM hcM A_cells hempty
      (b.states j.1 0) hwhite_j
    -- 2. Black witness boxes: every non-artificial occupied cell has a black site in `b.states j 0` within `2 * d`!
    have hblack_j : ∀ u ∈ A_cells \ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1),
        ∃ x ∈ cellSites L d u, ∃ w : Site L, siteToPoint w ∈ b.states j.1 0 ∧ gridDist x w ≤ 2 * d := by
      intro u hu
      obtain ⟨x, hx_cell, y, hy_cur, hxy_le⟩ := (mem_filter.mp hb_perm).2 u hu
      obtain ⟨w_pt, hw_mem, hwy_le⟩ := hback_j y hy_cur
      rcases mem_image.mp (hsub_j hw_mem) with ⟨w, _, rfl⟩
      refine ⟨x, hx_cell, w, hw_mem, ?_⟩
      rw [← ptDist_siteToPoint]
      have htri := ptDist_triangle (siteToPoint x) y (siteToPoint w)
      rw [ptDist_symm y (siteToPoint w)] at htri
      have h4nj : 4 * (n - j.1) ≤ d := by dsimp only [n]; omega
      omega
    obtain ⟨bb⟩ := black_witness_boxes (by omega : 1 ≤ d) hN hr hc hrM hcM A_cells hA_sub hb_half
      (b.states j.1 0) hblack_j
    -- 3. Assemble `StrictMarkedSweep d A_cells.card`!
    have hsw_sweep : Sweep (gridNNEdges V_circ) (bwdGroup j.1).length (listEdgeFn (bwdGroup j.1)) (b.states j.1) := by
      refine ⟨hbwdGroup_cover j.1, gridNNEdges_degree_le_four V_circ, fun t ht x hx => ?_⟩
      have hf := hfol t ht x hx
      exact ⟨mem_filter.mpr ⟨mem_range.mpr ht, hf.1⟩, hf.2⟩
    refine ⟨{
      V := V_circ
      E := gridNNEdges V_circ
      g := (bwdGroup j.1).length
      edge := listEdgeFn (bwdGroup j.1)
      state := b.states j.1
      rect := hVc_rect
      closed := hVc_closed
      all := gridNNEdges_allSides V_circ
      sweep := hsw_sweep
      black := bb
      white := wb
    }, rfl⟩
  -- Choose `pathFun a j` for `a : Fin good.length`, `j : Fin n`!
  let pathFun (a : Fin good.length) (j : Fin n) : StrictMarkedSweep d A_cells.card :=
    (hbuild_sweep (good.get a) (List.get_mem good a) j).choose
  have hpath_upd : ∀ a j, strictUpdates (pathFun a j) =
      (active (bwdGroup j.1).length (listEdgeFn (bwdGroup j.1)) ((good.get a).states j.1)).card :=
    fun a j => (hbuild_sweep (good.get a) (List.get_mem good a) j).choose_spec
  -- Check `∑ a : Fin good.length, (good.get a).w ≤ Z_star`!
  have hfin_sum : ∀ {α : Type} (L : List α) (f : α → ℝ),
      ∑ a : Fin L.length, f (L.get a) = (L.map f).sum := by
    intro α L f
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
        List.get_cons_zero, List.get_cons_succ]
      congr 1
  have hfilter_sum_le : ∀ {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ),
      (∀ x ∈ L, 0 ≤ f x) → ((L.filter p).map f).sum ≤ (L.map f).sum := by
    intro α L p f hnn
    induction L with
    | nil => simp
    | cons x xs ih =>
      have h1 := ih (fun y hy => hnn y (List.mem_cons_of_mem x hy))
      have hx := hnn x List.mem_cons_self
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith
  have hfilter_sum_ite : ∀ {α : Type} (L : List α) (p : α → Bool) (f : α → ℝ),
      ((L.filter p).map f).sum = (L.map fun x => if p x then f x else 0).sum := by
    intro α L p f
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x
      · simp [ih]
      · simp [ih]
  have hnorm : ∑ a : Fin good.length, (good.get a).w ≤ Z_star := by
    rw [hfin_sum good (fun b => b.w)]
    exact (hfilter_sum_le out _ (fun b => b.w) hout_w).trans (hout_sum.le.trans hinitMulti_sum)
  -- Check `mass ≤ ∑ a, (good.get a).w * (4 / 5) ^ (∑ j, strictUpdates (pathFun a j))`!
  have hbranch : mass ≤
      ∑ a : Fin good.length, (good.get a).w * (4 / 5 : ℝ) ^ (∑ j : Fin n, strictUpdates (pathFun a j)) := by
    have heq_rhs : (∑ a : Fin good.length, (good.get a).w *
        (4 / 5 : ℝ) ^ (∑ j : Fin n, strictUpdates (pathFun a j))) =
        (out.map fun b => b.w * (4 / 5 : ℝ) ^
          (∑ j ∈ range n, (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) (b.states j)).card) *
          (if b.cur ∈ Perm then (1 : ℝ) else 0)).sum := by
      have h1 : (∑ a : Fin good.length, (good.get a).w *
          (4 / 5 : ℝ) ^ (∑ j : Fin n, strictUpdates (pathFun a j))) =
          ∑ a : Fin good.length, (good.get a).w * (4 / 5 : ℝ) ^
            (∑ j ∈ range n, (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) ((good.get a).states j)).card) := by
        refine sum_congr rfl fun a _ => ?_
        congr 2
        simp_rw [hpath_upd a]
        rw [Fin.sum_univ_eq_sum_range (fun j => (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) ((good.get a).states j)).card) n]
      rw [h1, hfin_sum good (fun b => b.w * (4 / 5 : ℝ) ^
          (∑ j ∈ range n, (active (bwdGroup j).length (listEdgeFn (bwdGroup j)) (b.states j)).card)),
        hfilter_sum_ite out (fun b => decide (b.cur ∈ Perm))]
      congr 1; apply List.map_congr_left; intro b _
      by_cases hP : b.cur ∈ Perm <;> simp [hP]
    rw [heq_rhs, hout_eval (fun R => if R ∈ Perm then (1 : ℝ) else 0), hmain_flat]
    dsimp only [initMulti]
    rw [List.map_map]
    change (suppSet.toList.map fun S => a_mid S * evalList bwdMain (fun R => if R ∈ Perm then 1 else 0) S).sum ≥ _
    rw [sum_map_toList]
    have hsum2 : ∑ S ∈ suppSet, a_mid S * evalList bwdMain (fun R => if R ∈ Perm then 1 else 0) S =
        ∑ S ∈ V_pts.powerset, a_mid S * evalList bwdMain (fun R => if R ∈ Perm then 1 else 0) S := by
      refine Finset.sum_subset (filter_subset _ _) fun S hS hnot => ?_
      have ha0 : a_mid S = 0 := Classical.byContradiction fun hne => by
        have hpos : 0 < a_mid S := lt_of_le_of_ne (ha_mid_nn S hS) (Ne.symm hne)
        exact hnot (mem_filter.mpr ⟨hS, ha_mid_supp S hS hpos⟩)
      rw [ha0, zero_mul]
    rw [hsum2]
    have hbwdMain_in : ∀ e ∈ bwdMain, e.1 ∈ V_pts ∧ e.2 ∈ V_pts := fun e he => by
      rw [← hmain_flat] at he
      rcases List.mem_flatMap.mp he with ⟨j, _, hej⟩
      exact hbwdGroup_in j e hej
    rw [← flowList_adjoint bwdMain hbwdMain_in]
    have hmass_eq : ∑ T ∈ V_pts.powerset, flowList V_pts bwdMain a_mid T * (if T ∈ Perm then 1 else 0) = mass := by
      dsimp only [mass, a_mid]
      rw [← flowList_append, List.append_assoc, ← hbwdLo_eq]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
      rw [Finset.inter_eq_right.mpr (filter_subset _ _)]
    rw [hmass_eq]
  exact ⟨{
    d := d
    k := A_cells.card
    n := n
    size := hk_le
    count := good.length
    path := pathFun
    w := fun a => (good.get a).w
    pos := fun a => hout_w (good.get a) (hgood_mem _ (List.get_mem good a)).1
    norm := hnorm
    branch := hbranch
  }, rfl, rfl, rfl⟩

/-! ## 4. Multi-Rectangle `localWeight` Bridge, `cone` Matching Spread, & Master `StrictBoxSchedule` -/

/-- For a single step `j` in an interleaved multi-rectangle sequence `e : ℕ → V_all × V_all`:
- If `tag (e j).1 ≠ i`, `localWeight` is UNCHANGED on rectangle `i`.
- If `tag (e j).1 = i`, `localWeight` applies `stepFlow` along the embedded edge `φ (e j)`! -/
theorem localWeight_eq_flowList {V_all : Type} [DecidableEq V_all] [Fintype V_all]
    {r : ℕ} (tag : V_all → Fin r) (U : Finset V_all) (e : ℕ → V_all × V_all) (t : ℕ)
    (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (i : Fin r) (φ : V_all → Point) (hφ_inj : ∀ x y : V_all, tag x = i → tag y = i → φ x = φ y → x = y) :
    ∀ S : Piece tag i,
      localWeight tag U e t i S =
        flowList ((univ.filter fun x : V_all => tag x = i).image φ)
          ((List.range t).filterMap fun j =>
            if tag (e j).1 = i then some (φ (e j).1, φ (e j).2) else none)
          (seedPts ((univ.filter fun x : V_all => tag x = i).image φ)
            ((U.filter fun x : V_all => tag x = i).image φ))
          (S.val.image φ) := by
  let V_i : Labels := (univ.filter fun x : V_all => tag x = i).image φ
  let U_i : Labels := (U.filter fun x : V_all => tag x = i).image φ
  let toLbl (S : Piece tag i) : Labels := S.val.image φ
  have htag_of : ∀ (S : Piece tag i) (x : V_all), x ∈ S.val → tag x = i := fun S x hx =>
    (mem_filter.mp (mem_powerset.mp S.2 hx)).2
  have htoLbl_sub : ∀ S : Piece tag i, toLbl S ∈ V_i.powerset := fun S =>
    mem_powerset.mpr fun p hp => by
      rcases mem_image.mp hp with ⟨x, hxS, rfl⟩
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, htag_of S x hxS⟩)
  have htoLbl_inj : Function.Injective toLbl := fun S₁ S₂ heq => by
    apply Subtype.ext; ext x
    constructor
    · intro hx
      have hmem : φ x ∈ toLbl S₂ := heq ▸ mem_image_of_mem _ hx
      rcases mem_image.mp hmem with ⟨y, hy, hxy⟩
      have := hφ_inj x y (htag_of S₁ x hx) (htag_of S₂ y hy) hxy.symm
      exact this ▸ hy
    · intro hx
      have hmem : φ x ∈ toLbl S₁ := heq.symm ▸ mem_image_of_mem _ hx
      rcases mem_image.mp hmem with ⟨y, hy, hxy⟩
      have := hφ_inj x y (htag_of S₂ x hx) (htag_of S₁ y hy) hxy.symm
      exact this ▸ hy
  have htoLbl_surj : ∀ A ∈ V_i.powerset, ∃ S : Piece tag i, toLbl S = A := fun A hA => by
    let S_set : Finset V_all := (univ.filter fun x => tag x = i).filter fun x => φ x ∈ A
    refine ⟨⟨S_set, mem_powerset.mpr fun x hx => (mem_filter.mp hx).1⟩, ?_⟩
    ext p; simp only [toLbl, S_set, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨_, hpx⟩, rfl⟩; exact hpx
    · intro hpA
      rcases mem_image.mp (mem_powerset.mp hA hpA) with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨(mem_filter.mp hx).2, hpA⟩, rfl⟩
  induction t with
  | zero =>
    intro S
    simp only [List.range_zero, List.filterMap_nil, flowList, localWeight]
    have hUV : U_i ∩ V_i = U_i := Finset.inter_eq_left.mpr fun p hp => by
      rcases mem_image.mp hp with ⟨x, hx, rfl⟩
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
    have hU_card : U_i.card = (U.filter fun x => tag x = i).card :=
      card_image_of_injOn fun x hx y hy hxy =>
        hφ_inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy
    have hsub_iff : toLbl S ⊆ U_i ↔ S.val ⊆ U := by
      constructor
      · intro h x hxS
        rcases mem_image.mp (h (mem_image_of_mem _ hxS)) with ⟨y, hyU, hxy⟩
        have hy_tag : tag y = i := (mem_filter.mp hyU).2
        have := hφ_inj x y (htag_of S x hxS) hy_tag hxy.symm
        exact this ▸ (mem_filter.mp hyU).1
      · intro h p hp
        rcases mem_image.mp hp with ⟨x, hxS, rfl⟩
        exact mem_image_of_mem _ (mem_filter.mpr ⟨h hxS, htag_of S x hxS⟩)
    unfold partSeed seedPts
    change _ = if toLbl S ⊆ U_i then (2 / 3 : ℝ) ^ (U_i ∩ V_i).card else 0
    rw [hUV, hU_card]
    by_cases hSU : S.val ⊆ U
    · rw [if_pos (hsub_iff.mpr hSU)]
      have hfac : ∀ x ∈ univ.filter (fun x : V_all => tag x = i),
          factorSeed (color U x) (color S.val x) = if x ∈ U then (2 / 3 : ℝ) else 1 := fun x _ => by
        by_cases hxU : x ∈ U
        · simp [factorSeed, color, hxU]
        · have hxS : x ∉ S.val := fun h => hxU (hSU h)
          simp [factorSeed, color, hxU, hxS]
      unfold region
      rw [prod_congr rfl hfac, Finset.prod_ite, prod_const, prod_const_one, mul_one]
      congr 2; ext x; simp [mem_filter]; tauto
    · rw [if_neg (mt hsub_iff.mp hSU)]
      obtain ⟨x, hxS, hxU⟩ := Finset.not_subset.mp hSU
      exact prod_eq_zero (mem_filter.mpr ⟨mem_univ x, htag_of S x hxS⟩) (by simp [factorSeed, color, hxS, hxU])
  | succ t ih =>
    intro T
    have hins_t : ∀ j < t, tag (e j).1 = tag (e j).2 := fun j hj => inside j (by omega)
    have hrange : ((List.range (t + 1)).filterMap fun j =>
        if tag (e j).1 = i then some (φ (e j).1, φ (e j).2) else none) =
        ((List.range t).filterMap fun j =>
          if tag (e j).1 = i then some (φ (e j).1, φ (e j).2) else none) ++
        (if tag (e t).1 = i then [(φ (e t).1, φ (e t).2)] else []) := by
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      split_ifs <;> simp
    rw [hrange, flowList_append, localWeight]
    by_cases htag : tag (e t).1 = i
    · rw [if_pos htag, flowList, flowList]
      change (∑ S : Piece tag i, localWeight tag U e t i S * partKernel tag (e t) i S T) =
        stepFlow V_i (φ (e t).1, φ (e t).2) _ (toLbl T)
      dsimp only [stepFlow]
      refine Finset.sum_bij (fun (S : Piece tag i) _ => toLbl S) (fun S _ => htoLbl_sub S)
        (fun _ _ _ _ h => htoLbl_inj h) (fun A hA => let ⟨S, hS⟩ := htoLbl_surj A hA; ⟨S, mem_univ S, hS⟩) ?_
      intro S _
      rw [ih hins_t S]
      congr 1
      rw [partKernel, if_pos htag.symm]
      have htag2 : tag (e t).2 = i := (inside t (by omega)).symm.trans htag
      have hmem_iff : ∀ x, tag x = i → (φ x ∈ toLbl S ↔ x ∈ S.val) := fun x hx => by
        simp only [toLbl, mem_image]
        exact ⟨fun ⟨y, hy, hxy⟩ => (hφ_inj x y hx (htag_of S y hy) hxy.symm) ▸ hy, fun hxS => ⟨x, hxS, rfl⟩⟩
      have hclear : toLbl ⟨clearEdge (e t) S.val, mem_powerset.mpr fun x hx =>
          mem_filter.mpr ⟨mem_univ x, htag_of S x ((erase_subset _ _) ((erase_subset _ _) hx))⟩⟩ =
          white (φ (e t).1, φ (e t).2) (toLbl S) := by
        ext p; simp only [toLbl, clearEdge, white, mem_image, mem_erase]
        constructor
        · rintro ⟨x, ⟨h2, h1, hxS⟩, rfl⟩
          exact ⟨fun h => h2 (hφ_inj x (e t).2 (htag_of S x hxS) htag2 h),
                 fun h => h1 (hφ_inj x (e t).1 (htag_of S x hxS) htag h), x, hxS, rfl⟩
        · rintro ⟨hp2, hp1, x, hxS, rfl⟩
          exact ⟨x, ⟨fun h => hp2 (congrArg φ h), fun h => hp1 (congrArg φ h), hxS⟩, rfl⟩
      have hfill : toLbl ⟨fillEdge (e t) S.val, mem_powerset.mpr fun x hx =>
          mem_filter.mpr ⟨mem_univ x, by
            simp only [fillEdge, mem_insert] at hx
            rcases hx with rfl | rfl | hxS; exact htag; exact htag2; exact htag_of S x hxS⟩⟩ =
          black (φ (e t).1, φ (e t).2) (toLbl S) := by
        ext p; simp only [toLbl, fillEdge, black, mem_image, mem_insert]
        constructor
        · rintro ⟨x, rfl | rfl | hxS, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨x, hxS, rfl⟩)
        · rintro (rfl | rfl | ⟨x, hxS, rfl⟩)
          · exact ⟨(e t).1, Or.inl rfl, rfl⟩
          · exact ⟨(e t).2, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨x, Or.inr (Or.inr hxS), rfl⟩
      unfold labelWeight moveSwap labelWeightPts gateStep
      dsimp only
      have hiff_all : (φ (e t).1 ∈ toLbl S ↔ φ (e t).2 ∈ toLbl S) ↔ ((e t).1 ∈ S.val ↔ (e t).2 ∈ S.val) := by
        rw [hmem_iff _ htag, hmem_iff _ htag2]
      by_cases he : (e t).1 ∈ S.val ↔ (e t).2 ∈ S.val
      · rw [if_pos he, if_pos (hiff_all.mpr he)]
        by_cases hST : S = T
        · subst hST; simp
        · rw [if_neg (fun h => hST (Subtype.ext h)), if_neg (fun h => hST (htoLbl_inj h))]
      · rw [if_neg he, if_neg (mt hiff_all.mp he)]
        have heqW : (clearEdge (e t) S.val = T.val) ↔ (white (φ (e t).1, φ (e t).2) (toLbl S) = toLbl T) := by
          rw [← hclear]; constructor
          · intro h; dsimp only [toLbl]; rw [h]
          · intro h; exact congrArg Subtype.val (htoLbl_inj h)
        have heqB : (fillEdge (e t) S.val = T.val) ↔ (black (φ (e t).1, φ (e t).2) (toLbl S) = toLbl T) := by
          rw [← hfill]; constructor
          · intro h; dsimp only [toLbl]; rw [h]
          · intro h; exact congrArg Subtype.val (htoLbl_inj h)
        simp only [heqW, heqB]
    · rw [if_neg htag, flowList]
      dsimp only
      have hstep : ∑ S : Piece tag i, localWeight tag U e t i S * partKernel tag (e t) i S T =
          localWeight tag U e t i T := by
        have hpk : ∀ S : Piece tag i, partKernel tag (e t) i S T = if S = T then 1 else 0 := fun S => by
          rw [partKernel, if_neg (Ne.symm htag)]
        simp only [hpk, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [hstep, ih hins_t T]

/-- Across a serialized list of `m` pairwise vertex-disjoint matching layers, `cone` spreads
by at most `1` grid step per layer (`≤ m` steps total)! -/
theorem cone_single_matching_spread {V : Type} [DecidableEq V]
    (e : ℕ → V × V) (a len : ℕ) (dist : V → V → ℕ)
    (_hdist_refl : ∀ x, dist x x = 0)
    (_hdist_edge : ∀ k < len, dist (e (a + k)).1 (e (a + k)).2 ≤ 1 ∧ dist (e (a + k)).2 (e (a + k)).1 ≤ 1)
    (hdisj : ∀ k₁ < len, ∀ k₂ < len, k₁ ≠ k₂ →
      (e (a + k₁)).1 ≠ (e (a + k₂)).1 ∧ (e (a + k₁)).1 ≠ (e (a + k₂)).2 ∧
      (e (a + k₁)).2 ≠ (e (a + k₂)).1 ∧ (e (a + k₁)).2 ≠ (e (a + k₂)).2)
    (A : Set V) :
    let coneFrom : ℕ → Set V := fun m =>
      Nat.rec A (fun k C => {y | ∃ x ∈ C, nearby {e (a + k)} x y}) m
    ∀ m ≤ len, ∀ y ∈ coneFrom m,
      (y ∈ A) ∨ (∃ k < m, ((y = (e (a + k)).1 ∧ (e (a + k)).2 ∈ A) ∨
                            (y = (e (a + k)).2 ∧ (e (a + k)).1 ∈ A))) := by
  intro coneFrom m
  induction m with
  | zero => intro _ y hy; exact Or.inl hy
  | succ m ih =>
    intro hm y ⟨x, hx, hnear⟩
    have hm' : m ≤ len := Nat.le_of_succ_le hm
    rcases hnear with rfl | h1 | h2
    · rcases ih hm' x hx with hxA | ⟨k, hk, hor⟩
      · exact Or.inl hxA
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hor⟩
    · have hpair := mem_singleton.mp h1
      have hx1 : x = (e (a + m)).1 := congrArg Prod.fst hpair
      have hy2 : y = (e (a + m)).2 := congrArg Prod.snd hpair
      rcases ih hm' x hx with hxA | ⟨k, hk, hor⟩
      · exact Or.inr ⟨m, Nat.lt_succ_self m, Or.inr ⟨hy2, hx1 ▸ hxA⟩⟩
      · -- Impossible! `x = (e (a + m)).1` cannot equal an endpoint of an earlier edge `k < m`!
        exfalso
        have hd := hdisj k (lt_of_lt_of_le hk hm') m hm (ne_of_lt hk)
        rcases hor with ⟨hxk, _⟩ | ⟨hxk, _⟩
        · exact hd.1 (hxk.symm.trans hx1)
        · exact hd.2.2.1 (hxk.symm.trans hx1)
    · have hpair := mem_singleton.mp h2
      have hy1 : y = (e (a + m)).1 := congrArg Prod.fst hpair
      have hx2 : x = (e (a + m)).2 := congrArg Prod.snd hpair
      rcases ih hm' x hx with hxA | ⟨k, hk, hor⟩
      · exact Or.inr ⟨m, Nat.lt_succ_self m, Or.inl ⟨hy1, hx2 ▸ hxA⟩⟩
      · exfalso
        have hd := hdisj k (lt_of_lt_of_le hk hm') m hm (ne_of_lt hk)
        rcases hor with ⟨hxk, _⟩ | ⟨hxk, _⟩
        · exact hd.2.1 (hxk.symm.trans hx2)
        · exact hd.2.2.2 (hxk.symm.trans hx2)

/-- Corollary: `cone` across `m` consecutive steps inside a single vertex-disjoint matching
increases `dist` by at most `1`! -/
theorem cone_matching_dist_one {V : Type} [DecidableEq V]
    (e : ℕ → V × V) (a len : ℕ) (dist : V → V → ℕ)
    (hdist_refl : ∀ x, dist x x = 0)
    (hdist_edge : ∀ k < len, dist (e (a + k)).1 (e (a + k)).2 ≤ 1 ∧ dist (e (a + k)).2 (e (a + k)).1 ≤ 1)
    (hdisj : ∀ k₁ < len, ∀ k₂ < len, k₁ ≠ k₂ →
      (e (a + k₁)).1 ≠ (e (a + k₂)).1 ∧ (e (a + k₁)).1 ≠ (e (a + k₂)).2 ∧
      (e (a + k₁)).2 ≠ (e (a + k₂)).1 ∧ (e (a + k₁)).2 ≠ (e (a + k₂)).2)
    (A : Set V) (y : V)
    (hy : y ∈ (Nat.rec A (fun k C => {z | ∃ x ∈ C, nearby {e (a + k)} x z}) len : Set V)) :
    ∃ x ∈ A, dist x y ≤ 1 := by
  rcases cone_single_matching_spread e a len dist hdist_refl hdist_edge hdisj A len le_rfl y hy with
    hyA | ⟨k, hk, ⟨rfl, h2A⟩ | ⟨rfl, h1A⟩⟩
  · exact ⟨y, hyA, by rw [hdist_refl]; exact Nat.zero_le 1⟩
  · exact ⟨(e (a + k)).2, h2A, (hdist_edge k hk).2⟩
  · exact ⟨(e (a + k)).1, h1A, (hdist_edge k hk).1⟩

/-- Helper: `cone E A (a + len)` equals running `len` steps from `cone E A a`! -/
theorem cone_add {V : Type} [DecidableEq V] (E : ℕ → Matching V) (A : Set V) (a len : ℕ) :
    cone E A (a + len) = Nat.rec (cone E A a) (fun k C => {z | ∃ x ∈ C, nearby (E (a + k)) x z}) len := by
  induction len with
  | zero => rfl
  | succ len ih => rw [Nat.add_succ, cone, ih]

/-- **MASTER THEOREM (`concrete_box_schedule`):**
For ANY `d ≥ d₀` (where `d₀` is the threshold from `CoarseGrid.exists_d0_feasibility`),
ANY mixed or sparse rectangle `V_cells = Icc r0 r1 ×ˢ Icc c0 c1 ⊆ grid (N * K)` with
occupied cells `A_cells ⊆ V_cells`, ANY idle count `idle ≤ idleBound b d`, and ANY
interleaved multi-rectangle Heisenberg gate sequence `e` whose rectangle-`i` subsequence
equals the terminal gates `(forwardLayersPts V P_star d 0 d).reverse` and whose `cone`
spreads by `≤ d` grid steps:
constructs a concrete **`StrictBoxSchedule idle mass (lossOfD d)`**! -/
theorem concrete_box_schedule {L d r0 r1 c0 c1 idle : ℕ}
    {V_all : Type} [DecidableEq V_all] [Fintype V_all] {r : ℕ}
    (hd16 : 16 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1)
    (hsize : (physRect L d r0 r1 c0 c1).card ≤ (120 * d * K_of_d d) ^ 2)
    (hk_le : A_cells.card ≤ 18 * d)
    (hempty : A_cells.card ≤ 2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells).card)
    (halpha_pos : 0 < forwardAlpha d) (halpha_le : forwardAlpha d ≤ 1)
    (hscale : forwardAlpha d * forwardT d = log (5 / 4) / 8)
    (hb_half : 2 * (A_cells ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
      A_cells.card)
    (hdepth : (idleBound (A_cells ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d : ℝ) * log 2 +
      forwardCostBound (A_cells ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d +
      2 * lossOfD d ≤ swapPenalty (d / 8) A_cells.card)
    (hidle : idle ≤ idleBound (A_cells ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card d)
    (tag : V_all → Fin r) (U : Finset V_all) (e : ℕ → V_all × V_all) (t : ℕ)
    (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (marks : Fin r → Set (Set V_all)) (i : Fin r)
    (φ : V_all → Point)
    (hφ_inj : ∀ x y : V_all, tag x = i → tag y = i → φ x = φ y → x = y)
    (hV_eq : (univ.filter fun x : V_all => tag x = i).image φ =
      (physRect L d r0 r1 c0 c1).image siteToPoint)
    (hU_sub : (U.filter fun x : V_all => tag x = i).image φ ⊆
      (A_cells.biUnion (cellSites L d)).image siteToPoint)
    (hes_eq : ((List.range t).filterMap fun j =>
        if tag (e j).1 = i then some (φ (e j).1, φ (e j).2) else none) =
      (forwardLayersPts (physRect L d r0 r1 c0 c1)
        (Pstar (physRect L d r0 r1 c0 c1) (A_cells.biUnion (cellSites L d)) d) d 0 d).reverse)
    (hmarks_perm : ∀ h ∈ permitted tag (fun j => {e j}) t marks i,
      ∀ u ∈ A_cells \ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1),
        ∃ x ∈ cellSites L d u, ∃ y ∈ h.val.image φ, ptDist (siteToPoint x) y ≤ d) :
    Nonempty (StrictBoxSchedule idle
      (∑ h ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i h) (lossOfD d)) := by
  let M := N_of_Ld L d * K_of_d d
  let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
  let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
  let V := physRect L d r0 r1 c0 c1
  let V_pts := V.image siteToPoint
  let A_star := A_cells.biUnion (cellSites L d)
  let P_star := Pstar V A_star d
  let b := (A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)).card
  let U_pts := (U.filter fun x : V_all => tag x = i).image φ
  have hK : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega) hN
  have hx1_pos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
  have hy1_pos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
  have hx01 : x0 ≤ x1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0, x1]; omega
  have hy01 : y0 ≤ y1 := by
    have hg := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hm : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    dsimp only [y1]; omega
  have hV_box : V = boxSites L x0 x1 y0 y1 := physRect_eq_boxSites (by omega) hN
  have hA_sub_V : A_star ⊆ V := by
    dsimp only [V, A_star]; rw [physRect_eq_biUnion_cells (by omega) hN]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hA_sub
  have hU_sub_V : U_pts ⊆ V_pts := hU_sub.trans (Finset.image_subset_image hA_sub_V)
  -- 1. Decompose `P_star` into `≤ 4 * b` side intervals!
  obtain ⟨Is, hIs_card, hP_eq, hI_side, hI_lt⟩ :=
    Pstar_eq_biUnion_sideIntervals (by omega : 2 ≤ d) hN hr hc hrM hcM A_cells hA_sub
  -- 2. Construct the concrete forward `StrictSchedule Z_*`!
  have hP_eq' : Pstar (boxSites L x0 x1 y0 y1) A_star d = Is.biUnion SideInterval.sites := by
    rw [← hV_box]; exact hP_eq
  obtain ⟨sched, hsched_cost⟩ := concrete_forward_schedule hd16 hx01 hy01 hxL hyL
    (hV_box ▸ hsize) halpha_pos halpha_le hscale (Pstar (boxSites L x0 x1 y0 y1) A_star d)
    Is hIs_card hP_eq' hI_side hI_lt U_pts (hV_box ▸ hU_sub_V)
  -- 3. Construct the concrete backward `StrictRectanglePaths Z_* mass_perm`!
  obtain ⟨paths, hpd, hpk, hpn⟩ := concrete_backward_paths hd16 hN hr hc hrM hcM A_cells hA_sub
    hk_le hb_half hempty U_pts hU_sub
  -- 4. Show `∑ h ∈ permitted ..., localWeight ... ≤ mass_perm` via `localWeight_eq_flowList`!
  let Perm : Finset Labels := V_pts.powerset.filter fun S =>
    ∀ u ∈ A_cells \ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1),
      ∃ x ∈ cellSites L d u, ∃ y ∈ S, ptDist (siteToPoint x) y ≤ d
  have hmass_le : (∑ h ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i h) ≤
      ∑ R ∈ Perm, flowList V_pts
        ((forwardLayersPts V P_star d (d / 2) (d - d / 2)).reverse ++
         (forwardLayersPts V P_star d 0 (d / 2)).reverse) (seedPts V_pts U_pts) R := by
    have hsplit_all : (forwardLayersPts V P_star d 0 d).reverse =
        (forwardLayersPts V P_star d (d / 2) (d - d / 2)).reverse ++
        (forwardLayersPts V P_star d 0 (d / 2)).reverse := by
      rw [← List.reverse_append]
      congr 1
      have hadd := forwardLayersPts_add V P_star d 0 (d / 2) (d - d / 2)
      rw [show d / 2 + (d - d / 2) = d by omega, Nat.zero_add] at hadd
      exact hadd
    have hlw := localWeight_eq_flowList tag U e t inside i φ hφ_inj
    have hrew : ∀ h ∈ permitted tag (fun j => {e j}) t marks i,
        localWeight tag U e t i h =
        flowList V_pts
          ((forwardLayersPts V P_star d (d / 2) (d - d / 2)).reverse ++
           (forwardLayersPts V P_star d 0 (d / 2)).reverse) (seedPts V_pts U_pts) (h.val.image φ) := fun h _ => by
      have h1 := hlw h
      rw [hV_eq, hes_eq, hsplit_all] at h1
      exact h1
    rw [sum_congr rfl hrew]
    have htag_of : ∀ (h : Piece tag i) (x : V_all), x ∈ h.val → tag x = i := fun h x hx =>
      (mem_filter.mp (mem_powerset.mp h.2 hx)).2
    have hinj_img : Set.InjOn (fun h : Piece tag i => h.val.image φ)
        (↑(permitted tag (fun j => {e j}) t marks i) : Set (Piece tag i)) := by
      intro h₁ _ h₂ _ heq
      dsimp only at heq
      apply Subtype.ext; ext x
      constructor
      · intro hx
        have hmem : φ x ∈ h₂.val.image φ := heq ▸ mem_image_of_mem _ hx
        rcases mem_image.mp hmem with ⟨y, hy, hxy⟩
        exact (hφ_inj x y (htag_of h₁ x hx) (htag_of h₂ y hy) hxy.symm) ▸ hy
      · intro hx
        have hmem : φ x ∈ h₁.val.image φ := heq.symm ▸ mem_image_of_mem _ hx
        rcases mem_image.mp hmem with ⟨y, hy, hxy⟩
        exact (hφ_inj x y (htag_of h₂ x hx) (htag_of h₁ y hy) hxy.symm) ▸ hy
    rw [← Finset.sum_image hinj_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun R hR _ =>
      flowList_nonneg _ (fun S _ => seedPts_nonneg V_pts U_pts S) R (filter_subset _ _ hR))
    intro R hR
    rcases mem_image.mp hR with ⟨h, hh, rfl⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, hmarks_perm h hh⟩
    rcases mem_image.mp hp with ⟨x, hx, rfl⟩
    dsimp only [V_pts]
    rw [← hV_eq]; exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x, htag_of h x hx⟩)
  -- Cast `sched` from `boxSites L x0 x1 y0 y1` to `V` via `strictSchedule_cast`!
  have hZ_eq : (∑ R ∈ ((boxSites L x0 x1 y0 y1).image siteToPoint).powerset,
      flowList ((boxSites L x0 x1 y0 y1).image siteToPoint)
        (forwardLayersPts (boxSites L x0 x1 y0 y1) (Pstar (boxSites L x0 x1 y0 y1) A_star d) d (d / 2) (d - d / 2)).reverse
        (seedPts ((boxSites L x0 x1 y0 y1).image siteToPoint) U_pts) R) =
      (∑ R ∈ V_pts.powerset,
        flowList V_pts (forwardLayersPts V P_star d (d / 2) (d - d / 2)).reverse (seedPts V_pts U_pts) R) := by
    dsimp only [V_pts, P_star]; rw [hV_box]
  obtain ⟨hsched', hcost_eq⟩ := strictSchedule_cast hZ_eq sched
  have hsched_cost' : strictForwardCost (strictScheduleForward hsched') ≤ forwardCostBound b d :=
    hcost_eq ▸ hsched_cost
  -- Assemble `StrictRectanglePaths` for the smaller sum `∑ h ∈ permitted ..., localWeight ...`!
  let paths' : StrictRectanglePaths
      (∑ R ∈ V_pts.powerset,
        flowList V_pts (forwardLayersPts V P_star d (d / 2) (d - d / 2)).reverse (seedPts V_pts U_pts) R)
      (∑ h ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i h) := {
    d := paths.d
    k := paths.k
    n := paths.n
    size := paths.size
    count := paths.count
    path := paths.path
    w := paths.w
    pos := paths.pos
    norm := paths.norm
    branch := hmass_le.trans paths.branch
  }
  refine ⟨{
    Z := _
    forward := hsched'
    backward := paths'
    depth := ?_
  }⟩
  have hidleR : (idle : ℝ) * log 2 ≤ (idleBound b d : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hidle) (log_nonneg (by norm_num))
  have hpen_eq : swapPenalty paths'.n paths'.k = swapPenalty (d / 8) A_cells.card := by
    dsimp only [paths']; rw [hpn, hpk]
  rw [hpen_eq]
  linarith

end
end Paper.Seeded.SwapScheduleConcrete
