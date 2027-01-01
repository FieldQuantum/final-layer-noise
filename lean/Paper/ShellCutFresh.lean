import Paper.DepthProofCoins
import Paper.DepthCountFresh
import Mathlib.Data.Finset.SymmDiff

/-!
# Fresh disagreements in an arbitrary physical matching

Choose one new endpoint on every newly created bond. Flipping its
label changes exactly one disagreement bit. Averaging these involutions
successively proves the full fair-bit law, including bonds with two
fresh endpoints and unused fresh wires.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open FinalLayer Paper.DepthProof Paper.DepthCount Finset
open scoped Classical symmDiff
noncomputable section

section Coins
variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {coin : Ω → Edge → Bool}
    {es : List Edge}

private def bits (coin : Ω → Edge → Bool) (A : Finset Edge) (k : Ω) : ℝ :=
  ∑ e ∈ A, ((coin k e).toNat : ℝ)

private def stepAvg (f : ℝ → ℝ) (x : ℝ) := (f x + f (1 + x)) / 2

private theorem insert_avg (hc : FairCoins es w coin) {e : Edge} (he : e ∈ es)
    {A : Finset Edge} (hA : ∀ a ∈ A, a ∈ es) (hne : e ∉ A) (f : ℝ → ℝ) :
    ∑ k, w k * f (bits coin (insert e A) k) =
    ∑ k, w k * stepAvg f (bits coin A k) := by
  obtain ⟨s,hw,hc',ho⟩ := hc.toggle e he
  let g := fun k => w k * f (bits coin (insert e A) k)
  have hsum : ∑ k, g k = ((∑ k, g k) + ∑ k, g (s k)) / 2 := by
    rw [Equiv.sum_comp s g]
    ring
  change (∑ k, g k) = _
  rw [hsum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have hbits : bits coin A (s k) = bits coin A k := by
    refine sum_congr rfl fun a ha => ?_
    rw [ho k a (hA a ha) (fun h => hne (h ▸ ha))]
  have hi (j : Ω) : bits coin (insert e A) j =
      ((coin j e).toNat : ℝ) + bits coin A j := by rw [bits,sum_insert hne]; rfl
  unfold g stepAvg
  rw [hi,hi,hw,hc',hbits]
  cases coin k e <;> simp <;> ring

private def law (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ t : Fin n → Bool, ((1/2 : ℝ)^n) * f (∑ i, ((t i).toNat : ℝ))

private theorem law_succ (n : ℕ) (f : ℝ → ℝ) :
    law (n+1) f = law n (stepAvg f) := by
  unfold law
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp [Fin.consEquiv_apply, Fin.sum_univ_succ, stepAvg,pow_succ]
  ring

private theorem law_eq (hc : FairCoins es w coin)
    (A : Finset Edge) (hA : ∀ a ∈ A, a ∈ es) (f : ℝ → ℝ) :
    ∑ k, w k * f (bits coin A k) = law A.card f := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have h : ∀ k, bits coin ∅ k = 0 := by simp [bits]
    simp_rw [h]
    rw [← sum_mul,hc.normal]
    simp [law]
  | @insert e A hne ih =>
    have ha := fun a (ha : a ∈ A) => hA a (mem_insert_of_mem ha)
    rw [insert_avg hc (hA e (mem_insert_self _ _)) ha hne, ih ha, card_insert_of_not_mem hne,
      law_succ]

/-- Coordinatewise fair toggles imply the full joint counting law. -/
theorem fair_bitSum (hc : FairCoins es w coin) {A : Finset Edge}
    (hA : ∀ a ∈ A, a ∈ es) {g : ℕ} (hg : A.card ≤ g) :
    BitSum w (fun k => ∑ e ∈ A, ((coin k e).toNat : ℝ)) g :=
  ⟨A.card,hg,law_eq hc A hA⟩
end Coins

namespace Fresh

def diff (S : Labels) (e : Edge) : Bool := decide (¬(e.1 ∈ S ↔ e.2 ∈ S))

theorem count_eq (V S : Labels) (m : Fin 4) :
    count V S m = ∑ e ∈ bonds V m, ((diff S e).toNat : ℝ) := by
  unfold count changes badEdges
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.1 ∈ S ↔ e.2 ∈ S <;> simp [diff,he]

variable {W V S : Labels} {m : Fin 4} {e f : Edge}

def pivot (W : Labels) (e : Edge) : Point := if e.1 ∈ W then e.2 else e.1

theorem pivot_end (W : Labels) (e : Edge) : pivot W e = e.1 ∨ pivot W e = e.2 := by
  unfold pivot
  split <;> simp

theorem pivot_mem (he : e ∈ bonds V m \ bonds W m) : pivot W e ∈ V \ W := by
  obtain ⟨he,he'⟩ := mem_sdiff.mp he
  obtain ⟨hp,hq,hh⟩ := mem_bonds.mp he
  unfold pivot
  split
  · rename_i h
    exact mem_sdiff.mpr ⟨hq,fun h' => he' (mem_bonds.mpr ⟨h,h',hh⟩)⟩
  · exact mem_sdiff.mpr ⟨hp,by assumption⟩

theorem other_end (he : e ∈ bonds V m) (hf : f ∈ bonds V m) (hne : f ≠ e) :
    f.1 ≠ pivot W e ∧ f.2 ≠ pivot W e := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bond_disjoint hf he hne
  rcases pivot_end W e with h|h
  · rw [h]; exact ⟨h₁,h₃⟩
  · rw [h]; exact ⟨h₂,h₄⟩

theorem fresh_card (W V : Labels) (m : Fin 4) :
    (bonds V m \ bonds W m).card ≤ (V \ W).card := by
  have hinj : Set.InjOn (pivot W) (↑(bonds V m \ bonds W m)) := by
    intro e he f hf h
    by_contra hne
    have hp := other_end (W := W) (mem_sdiff.mp hf).1 (mem_sdiff.mp he).1 hne
    rcases pivot_end W e with h'|h'
    · exact hp.1 (h'.symm.trans h)
    · exact hp.2 (h'.symm.trans h)
  rw [← card_image_of_injOn hinj]
  exact card_le_card (image_subset_iff.mpr fun _ he => pivot_mem he)

variable {U : Labels} {x : Point}

def toggle (hx : x ∈ U) (Y : ↥U.powerset) : ↥U.powerset :=
  ⟨Y.val ∆ {x}, mem_powerset.mpr fun p hp => by
    rcases mem_symmDiff.mp hp with ⟨h,_⟩|⟨h,_⟩
    · exact mem_powerset.mp Y.2 h
    · exact mem_singleton.mp h ▸ hx⟩

theorem toggle_twice (hx : x ∈ U) : Function.Involutive (toggle hx) := by
  intro Y
  apply Subtype.ext
  ext p
  simp only [toggle,mem_symmDiff,mem_singleton]
  tauto

def flip (hx : x ∈ U) : Equiv.Perm ↥U.powerset :=
  ⟨toggle hx,toggle hx,toggle_twice hx,toggle_twice hx⟩

theorem flip_self (hx : x ∈ U) (h : x ∉ S) (Y : ↥U.powerset) :
    x ∈ S ∪ (flip hx Y).val ↔ x ∉ S ∪ Y.val := by
  simp [flip,toggle,mem_symmDiff,h]

theorem flip_other (hx : x ∈ U) (Y : ↥U.powerset) {p : Point} (h : p ≠ x) (S : Labels) :
    p ∈ S ∪ (flip hx Y).val ↔ p ∈ S ∪ Y.val := by
  simp [flip,toggle,mem_symmDiff,h]

theorem flip_edge (hx : x ∈ U) (h : x ∉ S) (Y : ↥U.powerset) (he : e.1 ≠ e.2)
    (hp : x = e.1 ∨ x = e.2) :
    diff (S ∪ (flip hx Y).val) e = !diff (S ∪ Y.val) e := by
  unfold diff
  rcases hp with rfl|rfl
  · simp only [flip_self hx h, flip_other hx Y he.symm]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    tauto
  · simp only [flip_self hx h, flip_other hx Y he]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    tauto

theorem normal (U : Labels) :
    ∑ _ : ↥U.powerset, (1/2 : ℝ) ^ U.card = 1 := by
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

theorem fair_fresh (hS : S ⊆ W) :
    FairCoins (bonds V m \ bonds W m).toList
      (fun _ : ↥(V \ W).powerset => (1/2:ℝ)^(V \ W).card)
      (fun Y => diff (S ∪ Y.val)) := by
  refine ⟨fun _ => by positivity, normal _, ?_⟩
  intro e he
  have he' := mem_toList.mp he
  have heV := (mem_sdiff.mp he').1
  have hx := pivot_mem he'
  have hn : pivot W e ∉ S := fun hp => (mem_sdiff.mp hx).2 (hS hp)
  refine ⟨flip hx,fun _ => rfl,fun Y => flip_edge hx hn Y (bond_ne heV) (pivot_end W e),?_⟩
  intro Y f hf hne
  have hh := other_end (W := W) heV (mem_sdiff.mp (mem_toList.mp hf)).1 hne
  simp only [diff,flip_other hx Y hh.1,flip_other hx Y hh.2]

theorem fresh_diff (hW : W ⊆ V) (S : Labels) (m : Fin 4) (Y : ↥(V \ W).powerset) :
    count V (S ∪ Y.val) m - count W S m =
      ∑ e ∈ bonds V m \ bonds W m, ((diff (S ∪ Y.val) e).toNat : ℝ) := by
  have hmem (x : Point) (hx : x ∈ W) : x ∈ S ∪ Y.val ↔ x ∈ S := by
    exact mem_union.trans (or_iff_left (fun h => (mem_sdiff.mp (mem_powerset.mp Y.2 h)).2 hx))
  have heq : (∑ e ∈ bonds W m, ((diff S e).toNat : ℝ)) =
      ∑ e ∈ bonds W m, ((diff (S ∪ Y.val) e).toNat : ℝ) := by
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hp,hq,_⟩ := mem_bonds.mp he
    simp only [diff,hmem _ hp,hmem _ hq]
  rw [count_eq,count_eq,heq,sub_eq_iff_eq_add]
  exact (sum_sdiff (bonds_mono hW)).symm

end Fresh

/-- After independent fair labels are placed on the newly active wires,
the increase in disagreements is a sum of at most their number of
independent fair bits. The old labels need no distributional assumption. -/
theorem fresh_bitSum (W V S : Labels) (m : Fin 4) (hW : W ⊆ V) (hS : S ⊆ W) :
    let U := V \ W
    BitSum (fun _ : ↥U.powerset => (1/2 : ℝ)^U.card)
      (fun Y => count V (S ∪ Y.val) m - count W S m) U.card := by
  dsimp only
  simp_rw [Fresh.fresh_diff hW]
  exact fair_bitSum (Fresh.fair_fresh hS) (fun _ he => mem_toList.mpr he)
    (Fresh.fresh_card W V m)

end
end Paper.ShellCut
