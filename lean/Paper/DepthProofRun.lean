import Paper.DepthProofMatching

/-! Deterministic trajectories with an assigned coin per gate. -/
set_option autoImplicit false
namespace Paper.DepthProof
open Paper.DepthGeometry Paper.DepthCount Paper.SwapScheduleConcrete FinalLayer Finset
open scoped Classical
noncomputable section

def labelBit (S : Labels) (p : Point) := decide (p ∈ S)
def readBits (S : Labels) (e : Edge) : DepthCount.Bits := (labelBit S e.1, labelBit S e.2)

def turn (e : Edge) (b : Bool) (S : Labels) : Labels :=
  if e.1 ∈ S ↔ e.2 ∈ S then S else if b then black e S else white e S

def run : List Edge → (Edge → Bool) → Labels → Labels
  | [], _, S => S
  | e :: es, coin, S => run es coin (turn e (coin e) S)

def charge (es : List Edge) (S : Labels) := (badEdges es.toFinset S).card

variable {W W' S T : Labels} {m : Fin 4} {e f : Edge} {es : List Edge}

theorem labelBit_iff (S : Labels) (p : Point) : labelBit S p = true ↔ p ∈ S := by
  simp [labelBit]

theorem readBits_eq (S : Labels) (e : Edge) :
    (readBits S e).1 = (readBits S e).2 ↔ (e.1 ∈ S ↔ e.2 ∈ S) := by
  simp [readBits,labelBit]


theorem turn_gate (S : Labels) (e : Edge) (b : Bool) :
    readBits (turn e b S) e = Connector.update true (readBits S e) b := by
  unfold Connector.update Connector.mixed
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> cases b <;>
    simp [readBits, turn, labelBit, black, white, h₁, h₂]

theorem turn_skip {x : Point} (h₁ : x ≠ e.1) (h₂ : x ≠ e.2) (S : Labels) (b : Bool) :
    x ∈ turn e b S ↔ x ∈ S := by
  unfold turn
  split_ifs <;> simp [white,black,h₁,h₂]

theorem turn_pair (S : Labels) (e : Edge) (b : Bool) :
    e.1 ∈ turn e b S ↔ e.2 ∈ turn e b S := by
  unfold turn
  split
  · assumption
  split <;> simp [white,black]

theorem turn_subset (he : e.1 ∈ W) (hf : e.2 ∈ W) (hs : S ⊆ W) (b : Bool) :
    turn e b S ⊆ W := by
  unfold turn
  split_ifs
  · exact hs
  · exact insert_subset he (insert_subset hf hs)
  · exact (erase_subset _ _).trans ((erase_subset _ _).trans hs)

theorem run_subset (h : Internal W es) (hs : S ⊆ W) (coin : Edge → Bool) :
    run es coin S ⊆ W := by
  induction es generalizing S with
  | nil => exact hs
  | cons e es ih =>
    have he := h e List.mem_cons_self
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) (turn_subset he.1 he.2 hs _)


theorem run_skip {x : Point} (h : ∀ e ∈ es, x ≠ e.1 ∧ x ≠ e.2) (S : Labels)
    (coin : Edge → Bool) : x ∈ run es coin S ↔ x ∈ S := by
  induction es generalizing S with
  | nil => rfl
  | cons e es ih =>
    have he := h e List.mem_cons_self
    exact (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) _).trans
      (turn_skip he.1 he.2 S _)

theorem run_congr {c d : Edge → Bool} (h : ∀ e ∈ es, c e = d e) (S : Labels) :
    run es c S = run es d S := by
  induction es generalizing S with
  | nil => rfl
  | cons e es ih =>
    rw [run, run, h e List.mem_cons_self]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) _

theorem isolated_bits (h : ∀ f ∈ es,
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) (S : Labels) (coin : Edge → Bool) :
    readBits (run es coin S) e = readBits S e := by
  have h₁ := run_skip (fun f hf => ⟨(h f hf).1, (h f hf).2.1⟩) S coin
  have h₂ := run_skip (fun f hf => (h f hf).2.2) S coin
  simp [readBits,labelBit,h₁,h₂]

/-- A sublist at any stage of evaluation of a matching. -/
structure Serial (W : Labels) (m : Fin 4) (es : List Edge) : Prop where
  unique : es.Nodup
  valid : ∀ e ∈ es, e ∈ bonds W m

theorem IsLayer.serial (h : IsLayer W m es) : Serial W m es :=
  ⟨h.unique, fun _ => h.mem.mp⟩

namespace Serial

theorem tail (h : Serial W m (e :: es)) : Serial W m es :=
  ⟨(List.nodup_cons.mp h.unique).2, fun f hf => h.valid f (List.mem_cons_of_mem _ hf)⟩

theorem disjoint (h : Serial W m (e :: es)) (hf : f ∈ es) :
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 := by
  have hne : e ≠ f := fun h' => (List.nodup_cons.mp h.unique).1 (h' ▸ hf)
  exact bond_disjoint (h.valid e List.mem_cons_self) (h.tail.valid f hf) hne


theorem turn_before (h : Serial W m (e :: es)) (hf : f ∈ es) (S : Labels) (b : Bool) :
    readBits (turn e b S) f = readBits S f := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.disjoint hf
  simp [readBits,labelBit,turn_skip h₁.symm h₃.symm,turn_skip h₂.symm h₄.symm]

theorem run_gate (h : Serial W m es) (hf : f ∈ es) (S : Labels) (coin : Edge → Bool) :
    readBits (run es coin S) f = Connector.update true (readBits S f) (coin f) := by
  induction es generalizing S with
  | nil => contradiction
  | cons e es ih =>
    rw [run]
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [isolated_bits (fun g hg => h.disjoint hg), turn_gate]
    · rw [ih h.tail hf, h.turn_before hf]

theorem charge_tail (h : Serial W m (e :: es)) (S : Labels) (b : Bool) :
    charge es (turn e b S) = charge es S := by
  unfold charge
  congr 1
  ext f
  simp only [badEdges, mem_filter, List.mem_toFinset]
  by_cases hf : f ∈ es
  · rw [← readBits_eq, ← readBits_eq S, h.turn_before hf]
  · simp [hf]

theorem charge_cons (h : Serial W m (e :: es)) (S : Labels) :
    charge (e :: es) S = charge es S + if e.1 ∈ S ↔ e.2 ∈ S then 0 else 1 := by
  have hn : e ∉ badEdges es.toFinset S := by
    exact fun he => (List.nodup_cons.mp h.unique).1 (List.mem_toFinset.mp (mem_filter.mp he).1)
  unfold badEdges at hn
  unfold charge badEdges
  rw [List.toFinset_cons, filter_insert]
  by_cases he : e.1 ∈ S ↔ e.2 ∈ S
  · simp [he]
  · rw [if_pos he, if_neg he, card_insert_of_not_mem hn]

end Serial


theorem turn_one_site (e : Edge) (S : Labels) (b : Bool) :
    ∃ p, ∀ x, x ≠ p → (x ∈ turn e b S ↔ x ∈ S) := by
  by_cases h : e.1 ∈ turn e b S ↔ e.1 ∈ S
  · refine ⟨e.2, fun x hx => ?_⟩
    by_cases he : x = e.1
    · rwa [he]
    · exact turn_skip he hx S b
  · have hm : ¬(e.1 ∈ S ↔ e.2 ∈ S) := by
      intro hh
      exact h (by rw [turn, if_pos hh])
    have ht := turn_pair S e b
    refine ⟨e.1, fun x hx => ?_⟩
    by_cases he : x = e.2
    · rw [he]
      tauto
    · exact turn_skip hx he S b

theorem change_one_site {p : Point} (h : ∀ x, x ≠ p → (x ∈ T ↔ x ∈ S))
    (W : Labels) (m : Fin 4) : count W T m ≤ count W S m + 1 := by
  let A := changes W T m \ changes W S m
  have touch (e : Edge) (he : e ∈ A) : e.1 = p ∨ e.2 = p := by
    by_contra hn
    obtain ⟨ht, hs⟩ := mem_sdiff.mp he
    obtain ⟨hb, hne⟩ := mem_changes.mp ht
    obtain ⟨h₁,h₂⟩ := not_or.mp hn
    rw [h _ h₁, h _ h₂] at hne
    exact hs (mem_changes.mpr ⟨hb,hne⟩)

  have hcard : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    by_contra hne
    have he' := (mem_changes.mp (mem_sdiff.mp he).1).1
    have hf' := (mem_changes.mp (mem_sdiff.mp hf).1).1
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bond_disjoint he' hf' hne
    rcases touch e he with h | h <;> rcases touch f hf with k | k
    · exact h₁ (h.trans k.symm)
    · exact h₂ (h.trans k.symm)
    · exact h₃ (h.trans k.symm)
    · exact h₄ (h.trans k.symm)
  have hh : (changes W T m).card ≤ A.card + (changes W S m).card := card_le_card_sdiff_add_card
  unfold count
  exact_mod_cast (show (changes W T m).card ≤ (changes W S m).card + 1 by omega)

theorem Serial.change_bound (h : Serial W m es) (coin : Edge → Bool) (S V : Labels) (n : Fin 4) :
    count V (run es coin S) n ≤ count V S n + charge es S := by
  induction es generalizing S with
  | nil => simp [run,charge,badEdges]
  | cons e es ih =>
    have hh := ih h.tail (turn e (coin e) S)
    rw [h.charge_tail] at hh
    rw [run, h.charge_cons]
    by_cases he : e.1 ∈ S ↔ e.2 ∈ S
    · simpa only [turn, if_pos he, Nat.add_zero] using hh
    · rw [if_neg he, Nat.cast_add, Nat.cast_one]
      obtain ⟨p,hp⟩ := turn_one_site e S (coin e)
      linarith only [hh, change_one_site hp V n]


theorem IsLayer.charge_eq (h : IsLayer W m es) (S : Labels) :
    (charge es S:ℝ) = count W S m := by rw [charge,h.all]; rfl

theorem IsLayer.run_aligned (h : IsLayer W m es) (coin : Edge → Bool) (S : Labels) :
    Aligned W (run es coin S) m := by
  intro p hp hq hc
  let e := (p,inc (fixedAxis m) p)
  have he : e ∈ es := h.mem.mpr (mem_bonds.mpr ⟨hp,hq,rfl,hc⟩)
  apply (readBits_eq _ e).mp
  rw [h.serial.run_gate he]
  rw [← turn_gate]
  exact (readBits_eq _ e).mpr (turn_pair _ _ _)

end
end Paper.DepthProof
