import Paper.ShellJointOperator

/-!
# Assigning selected shell hits to the two Walsh supports

At selected centers a hit belongs to the first support if possible, and to
the second only when the first misses it. This is a disjoint decomposition.
A hit at an unselected center is expanded as the identity minus a common
miss. Every extra miss becomes a single-copy contraction.
-/
set_option autoImplicit false
namespace Paper.ShellJoint

open Finset Real MeasureTheory FinalLayer
open scoped Classical
noncomputable section

variable {I Ω : Type*} [DecidableEq I]

/-- Pairs of centers and required shell indices. -/
abbrev Hit := (v : Point) × (fun _ : Point => ℕ) v

def hits (V : Finset Point) (A : Point → Finset ℕ) : Finset Hit :=
  V.sigma (fun v => A v)

def region (Q : Point → ℕ → Finset I) (e : Hit) : Finset I := Q e.fst e.snd

def test (Q : Point → ℕ → Finset I) (E : Finset Hit) (S : Finset I) : Prop :=
  ∀ e ∈ E, ¬Disjoint (region Q e) S

omit [DecidableEq I] in
theorem test_iff (Q : Point → ℕ → Finset I) (V : Finset Point)
    (A : Point → Finset ℕ) (S : Finset I) :
    test Q (hits V A) S ↔ ∀ v ∈ V, ∀ a ∈ A v, ¬Disjoint (Q v a) S := by
  constructor
  · exact fun h v hv a ha => h ⟨v,a⟩ (mem_sigma.mpr ⟨hv,ha⟩)
  · exact fun h e he => h _ (mem_sigma.mp he).1 _ (mem_sigma.mp he).2

/-- A hit outside the selected class still costs at most two terms. The
negative term is charged as a common additional miss on both supports. -/
theorem extra_hits {C : (SupportPair I → Prop) → ℝ} (h : Signed C)
    (Q : Point → ℕ → Finset I) (E : Finset Hit)
    (G : SupportPair I → Prop) (D : Finset I) {K : ℝ}
    (hb : ∀ D' : Finset I, D ⊆ D' → C (fun p => G p ∧ Disjoint D' (occupied p)) ≤ K) :
    C (fun p => G p ∧ Disjoint D (occupied p) ∧ test Q E (occupied p)) ≤
      2^E.card * K := by
  induction E using Finset.induction_on generalizing D with
  | empty => simpa [test] using hb D Subset.rfl
  | @insert e E he ih =>
    let P := fun p => G p ∧ Disjoint D (occupied p) ∧ test Q E (occupied p)
    let R := fun p => Disjoint (region Q e) (occupied p)
    have heq : (fun p => G p ∧ Disjoint D (occupied p) ∧ test Q (insert e E) (occupied p)) =
        (fun p => P p ∧ ¬ R p) := by
      funext p
      simp only [P, R, test, forall_mem_insert]
      exact propext (by tauto)
    have hn : C (fun p => P p ∧ R p) ≤ 2^E.card * K := by
      have hr : (fun p => P p ∧ R p) =
          (fun p => G p ∧ Disjoint (D ∪ region Q e) (occupied p) ∧ test Q E (occupied p)) := by
        funext p
        simp only [P, R, disjoint_union_left]
        exact propext (by tauto)
      rw [hr]
      exact ih _ (fun D' hD => hb D' (subset_union_left.trans hD))
    rw [heq, card_insert_of_not_mem he]
    exact (h.sub P R).trans ((add_le_add (ih D hb) hn).trans_eq (by ring))

/-- Assignment `true` uses the first support, `false` the second. -/
def assigned (Q : Point → ℕ → Finset I) (e : Hit) (b : Bool) (p : SupportPair I) : Prop :=
  if b = true then ¬ Disjoint (region Q e) p.1
  else Disjoint (region Q e) p.1 ∧ ¬ Disjoint (region Q e) p.2

theorem assignment_iff (Q : Point → ℕ → Finset I) (e : Hit) (p : SupportPair I) :
    (∃ b ∈ (univ : Finset Bool), assigned Q e b p) ↔ ¬ Disjoint (region Q e) (occupied p) := by
  simp only [assigned, mem_univ, true_and, Bool.exists_bool, occupied, disjoint_union_right]
  simp only [Bool.false_eq_true, if_false, if_true]
  tauto

omit [DecidableEq I] in
theorem assignment_unique (Q : Point → ℕ → Finset I) (e : Hit) {a b : Bool}
    (p : SupportPair I) (ha : assigned Q e a p) (hb : assigned Q e b p) : a = b := by
  cases a <;> cases b <;> simp_all [assigned]

def leftHits (A : Point → Finset ℕ) (f : Hit → Bool) (v : Point) : Finset ℕ :=
  (A v).filter fun a => f ⟨v,a⟩ = true

def rightHits (A : Point → Finset ℕ) (f : Hit → Bool) (v : Point) : Finset ℕ :=
  (A v).filter fun a => ¬ f ⟨v,a⟩ = true

theorem assigned_count (A : Point → Finset ℕ) (f : Hit → Bool) (v : Point) :
    (leftHits A f v).card + (rightHits A f v).card = (A v).card :=
  filter_card_add_filter_neg_card_eq_card _

def leftMiss (Q : Point → ℕ → Finset I) (V : Finset Point)
    (A : Point → Finset ℕ) (f : Hit → Bool) : Finset I :=
  (hits V (rightHits A f)).biUnion (region Q)

theorem mem_left (V : Finset Point) (A : Point → Finset ℕ) (f : Hit → Bool) (e : Hit) :
    e ∈ hits V (leftHits A f) ↔ e ∈ hits V A ∧ f e = true := by
  simp only [hits, mem_sigma, leftHits, mem_filter, and_assoc]

theorem mem_right (V : Finset Point) (A : Point → Finset ℕ) (f : Hit → Bool) (e : Hit) :
    e ∈ hits V (rightHits A f) ↔ e ∈ hits V A ∧ ¬ f e = true := by
  simp only [hits, mem_sigma, rightHits, mem_filter, and_assoc]

/-- A fixed assignment gives a product of two single-copy tests with
additional commuting averages. -/
theorem assignment_factor (Q : Point → ℕ → Finset I) (V : Finset Point)
    (A : Point → Finset ℕ) (f : Hit → Bool) (D : Finset I) (p : SupportPair I) :
    (Disjoint D (occupied p) ∧ ∀ e ∈ hits V A, assigned Q e (f e) p) ↔
      (test Q (hits V (leftHits A f)) p.1 ∧ Disjoint (D ∪ leftMiss Q V A f) p.1) ∧
      (test Q (hits V (rightHits A f)) p.2 ∧ Disjoint D p.2) := by
  rw [occupied, disjoint_union_right, disjoint_union_left, leftMiss, disjoint_biUnion_left]
  constructor
  · rintro ⟨⟨hd₁, hd₂⟩, ha⟩
    refine ⟨⟨?_,hd₁,?_⟩,?_,hd₂⟩
    · intro e he
      obtain ⟨he, hfe⟩ := (mem_left V A f e).mp he
      simpa only [assigned, if_pos hfe] using ha e he
    · intro e he
      obtain ⟨he, hfe⟩ := (mem_right V A f e).mp he
      have h := ha e he
      rw [assigned, if_neg hfe] at h
      exact h.1
    · intro e he
      obtain ⟨he, hfe⟩ := (mem_right V A f e).mp he
      have h := ha e he
      rw [assigned, if_neg hfe] at h
      exact h.2
  · rintro ⟨⟨hl,hd₁,hm⟩,hr,hd₂⟩
    refine ⟨⟨hd₁,hd₂⟩,?_⟩
    intro e he
    by_cases hfe : f e = true
    · rw [assigned, if_pos hfe]
      exact hl e ((mem_left V A f e).mpr ⟨he,hfe⟩)
    · rw [assigned, if_neg hfe]
      have hs := (mem_right V A f e).mpr ⟨he,hfe⟩
      exact ⟨hm e hs, hr e hs⟩

/-- The signed exponent after the geometric mean, with either sign allowed. -/
def weight (x : ℝ) (A : Point → Finset ℕ) (v : Point) : ℝ :=
  x/4 * (4400 - 15*((A v).card:ℝ))

def oneWeight (x : ℝ) (A : Point → Finset ℕ) (v : Point) : ℝ :=
  x/2 * (2200 - 15*((A v).card:ℝ))

theorem assignment_weight (x : ℝ) (V : Finset Point) (A : Point → Finset ℕ) (f : Hit → Bool) :
    ((∑ v ∈ V, oneWeight x (leftHits A f) v) +
      (∑ v ∈ V, oneWeight x (rightHits A f) v)) / 2 =
      ∑ v ∈ V, weight x A v := by
  rw [← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [oneWeight, oneWeight, weight, ← assigned_count A f v, Nat.cast_add]
  ring

end
end Paper.ShellJoint
