import Paper.RouteSignedDet

/-!
# Simultaneous binary expansion of the required hits in SM S11

A term chooses a subset of unselected hits to replace by negative common
misses, and an owner copy for each selected hit. Only the former choices
contribute a sign. The product index has exactly two choices per hit.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset Real MeasureTheory FinalLayer Paper.ShellJoint Paper.ShellJoint.Walsh
open scoped Classical
noncomputable section

variable {E F : Finset Hit}

abbrev Owners (F : Finset Hit) := ∀ e ∈ F, Bool

def owner (f : Owners F) (e : Hit) : Bool := if he : e ∈ F then f e he else false

abbrev Split (F : Finset Hit) := Finset Hit × Owners F

def splits (E F : Finset Hit) : Finset (Split F) :=
  (E \ F).powerset ×ˢ F.pi (fun _ => univ)

theorem splits_card (h : F ⊆ E) : (splits E F).card = 2^E.card := by
  rw [splits, card_product, card_powerset, card_pi]
  simp only [card_univ, Fintype.card_bool, prod_const, ← pow_add, card_sdiff_add_card_eq_card h]

private theorem and_flag (P R : Prop) : flag (P ∧ R) = flag P * flag R := by
  by_cases h : P <;> simp [flag,h]

private theorem hits_flag (F : Finset Hit) (P : Hit → Prop) :
    flag (∀ e ∈ F, P e) = ∏ e ∈ F, flag (P e) := by
  by_cases h : ∀ e ∈ F, P e
  · exact (if_pos h).trans (prod_eq_one fun e he => if_pos (h e he)).symm
  rw [flag, if_neg h]
  push_neg at h
  obtain ⟨e,he,hn⟩ := h
  exact (prod_eq_zero he (if_neg hn)).symm

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem assigned_factor (Q : Point → ℕ → Finset I) (e : Hit) (p : SupportPair I) :
    H (region Q e) p = ∑ t : Bool, flag (assigned Q e t p) := by
  rw [split_hit, Fintype.sum_bool]
  by_cases hl : Disjoint (region Q e) p.1 <;> by_cases hr : Disjoint (region Q e) p.2 <;>
    simp [assigned,D,flag,hl,hr]

omit [DecidableEq I] in
theorem assigned_product (Q : Point → ℕ → Finset I) (F : Finset Hit) (p : SupportPair I) :
    (∏ e ∈ F, H (region Q e) p) =
      ∑ f ∈ F.pi (fun _ => (univ : Finset Bool)), flag (∀ e ∈ F, assigned Q e (owner f e) p) := by
  simp_rw [assigned_factor]
  rw [prod_sum F (fun _ => univ) (fun e t => flag (assigned Q e t p))]
  refine sum_congr rfl fun f _ => ?_
  rw [hits_flag, ← prod_attach F (fun e => flag (assigned Q e (owner f e) p))]
  exact prod_congr rfl fun e _ => by rw [owner, dif_pos e.property]

/-- At all unselected centers, choose the negative term on R and the
identity on its complement. Overlapping negative terms yield one mask. -/
theorem direct_product (Q : Point → ℕ → Finset I) (E : Finset Hit) (p : SupportPair I) :
    (∏ e ∈ E, H (region Q e) p) =
      ∑ R ∈ E.powerset, (-1:ℝ)^R.card * flag (Disjoint (R.biUnion (region Q)) (occupied p)) := by
  simp_rw [H, tensor_miss, D]
  rw [prod_sub (fun _ : Hit => (1:ℝ)) (fun e => flag (Disjoint (region Q e) (occupied p))) E]
  refine sum_congr rfl fun R _ => ?_
  rw [prod_const_one, mul_one, disjoint_biUnion_left, hits_flag]

def splitTest (Q : Point → ℕ → Finset I) (Z : Finset I) (t : Split F) (p : SupportPair I) : Prop :=
  Disjoint (Z ∪ t.1.biUnion (region Q)) (occupied p) ∧
    ∀ e ∈ F, assigned Q e (owner t.2 e) p

/-- The signed multiplier on the full ordered support pair, with the
original prescribed misses Z and an arbitrary subset F of selected hits. -/
theorem split_expansion (Q : Point → ℕ → Finset I) (Z : Finset I) (h : F ⊆ E)
    (p : SupportPair I) :
    flag (test Q E (occupied p) ∧ Disjoint Z (occupied p)) =
      ∑ t ∈ splits E F, (-1:ℝ)^t.1.card * flag (splitTest Q Z t p) := by
  rw [and_flag, test, hits_flag]
  simp_rw [← tensor_hit]
  rw [← prod_sdiff h, direct_product, assigned_product, splits, sum_product]
  simp_rw [sum_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun R _ => sum_congr rfl fun f _ => ?_
  simp only [splitTest, disjoint_union_left, and_flag]
  ring

/-- Specializing the binary expansion to the exact tests and the common
miss mask produced by one outer branch. -/
theorem branch_split {N : ℕ} {W : Finset Point} {b : Branch W} (hW : W ⊆ grid N)
    (hb : b ∈ branches N W) (Q : Point → ℕ → Finset I)
    (h : F ⊆ hits (W ∪ merged b.1) (required W (atPoint b.2))) (p : SupportPair I) :
    flag (passes N Q b p) =
      ∑ t ∈ splits (hits (W ∪ merged b.1) (required W (atPoint b.2))) F,
        (-1:ℝ)^t.1.card * flag (splitTest Q (misses Q (merged b.1) (atPoint b.2)) t p) := by
  rw [passes_iff hW hb]
  exact split_expansion Q _ h p

end
end Paper.RouteSigned
