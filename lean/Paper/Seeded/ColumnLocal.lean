import Paper.Seeded.ColumnInput
import Paper.Seeded.ColumnPackBase
import Paper.Seeded.ColumnDPBase
import Paper.Seeded.GateHistoryBase
import Paper.Seeded.BandBudget

/-!
# Three consecutive columns suffice

Assign every gate factor to the column of its first endpoint. An input
wire of a gate there can have been written by an occurrence anchored
in the previous, current or next column. This is a statement about the
actual ordered, filtered list, including repeated edges.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnLocal
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.IntegerQuery Paper.Seeded.GateHistory
open Paper.Seeded.ColumnInput Paper.Seeded.ColumnPack Paper.Seeded.ColumnDP

variable {L H : ℕ} {gs : List (WordGate L)}

def patch (c : Fin L) (u v w : Column H) (k : Fin L) : Column H :=
  if k.val < c.val then u else if k = c then v else w

def gates (gs : List (WordGate L)) (c : Fin L) :=
  univ.filter fun j => key gs j = c

def sites (c : Fin L) : Finset (Site L) :=
  univ.filter fun z => z.2 = c

/-- One call. Neither the product over gates nor the trace over sites
enumerates assignments outside these three supplied columns. -/
def localValue (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (c : Fin L) (u v w : Column H) : GaussianInt :=
  let b := decode h (patch c u v w)
  padCheck h c v * (∏ j ∈ gates gs c, weight gs b j) *
    ∏ z ∈ sites c, accept gs A i x s b z

def cell (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (k : ℕ) (u v w : Column H) : GaussianInt :=
  if hk : k < L then localValue h A i x s ⟨k,hk⟩ u v w else 0

private theorem nearby (h : Fits gs H) (c : Fin L) (a b : Fin L → Column H)
    (he : ∀ k : Fin L, k.val ≤ c.val+1 → c.val ≤ k.val+1 → b k = a k)
    (v : Site L) (hv : v.2.val = c.val ∨ v.2.val = c.val+1)
    (f : Label → EdgeSpace) (k : ℕ) :
    state gs (fun j => f (decode h b j)) k v = state gs (fun j => f (decode h a j)) k v := by
  apply state_local
  intro j hj
  have hu : v.2.val = (key gs j).val ∨ v.2.val = (key gs j).val + 1 := by
    rcases hj with rfl|rfl
    · exact Or.inl rfl
    · exact h.adjacent j
  unfold decode
  rw [he (key gs j) (by omega) (by omega)]

theorem local_eq (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (a : Fin L → Column H) (c : Fin L)
    (u w : Column H)
    (he : ∀ k : Fin L, k.val ≤ c.val+1 → c.val ≤ k.val+1 → patch c u (a c) w k = a k) :
    cell h A i x s c.val u (a c) w = padCheck h c (a c) *
      (∏ j ∈ gates gs c, weight gs (decode h a) j) *
      ∏ z ∈ sites c, accept gs A i x s (decode h a) z := by
  let b := patch c u (a c) w
  have hs := nearby h c a b he
  simp only [cell, dif_pos c.isLt, localValue]
  congr 1
  · congr 1
    apply prod_congr rfl
    intro j hj
    have hkey := (mem_filter.mp hj).2
    have hv : (gs.get j).1.2.val = c.val := congrArg Fin.val hkey
    have hw := h.adjacent j
    rw [hkey] at hw
    have hd : decode h b j = decode h a j := by
      unfold decode b
      rw [hkey, he c (by omega) (by omega)]
    have hf (f : Label → EdgeSpace) :
        factor gs (fun t => f (decode h b t)) j = factor gs (fun t => f (decode h a t)) j := by
      simp only [factor, port]
      rw [hd, hs _ (Or.inl hv) f, hs _ hw f]
    exact congrArg₂ (· * ·) (hf Prod.fst) (congrArg star (hf Prod.snd))
  · apply prod_congr rfl
    intro z hz
    have hv : z.2.val = c.val := congrArg Fin.val (mem_filter.mp hz).2
    have ho (f : Label → EdgeSpace) :
        outputBits gs (fun t => f (decode h b t)) z = outputBits gs (fun t => f (decode h a t)) z :=
      congrArg qubitToBool (hs z (Or.inl hv) f _)
    change accept gs A i x s (decode h b) z = _
    unfold accept
    rw [ho Prod.fst, ho Prod.snd]

/-- p is the number of fractional bits per component (including the extra bit). -/
def Small (gs : List (WordGate L)) (p : ℕ) : Prop :=
  ∀ (j : Fin gs.length) (a b : EdgeSpace),
    let z := (gs.get j).2.2 a b
    max z.1.natAbs z.2.natAbs ≤ 2^p

theorem small_query {d : ℕ} (U : Paper.Seeded.FinitePrecision.Gates L d)
    (m : ℕ) (A : Finset (Site L)) (i : Site L) :
    Small (query U m A i) (Paper.Seeded.GatePrecision.precision L d m + 1) := by
  intro j a b
  obtain ⟨g,_,hg⟩ := List.mem_map.mp (List.get_mem (query U m A i) j)
  rw [← hg]
  exact Paper.Seeded.BandBudget.input_size g.2.2 a b _

theorem weight_le {p : ℕ} (hg : Small gs p) (b : Hist gs) (j : Fin gs.length) :
    size (weight gs b j) ≤ 2^((p+1)*2) := by
  have hf (f : Label → EdgeSpace) :
      size (factor gs (fun t => f (b t)) j) ≤ 2^(p+1) := by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add (max_le_iff.mp (hg j _ _)).1 (max_le_iff.mp (hg j _ _)).2
  have st (z : GaussianInt) : size (star z) = size z := by
    change z.re.natAbs + (-z.im).natAbs = _
    rw [Int.natAbs_neg]
    rfl
  rw [pow_mul, sq]
  apply (size_mul _ _).trans
  rw [st]
  exact Nat.mul_le_mul (hf Prod.fst) (hf Prod.snd)

/-- All intermediate products, including before a zero test discards them. -/
theorem products_le {p : ℕ} (hg : Small gs p) (h : Fits gs H) (A : Finset (Site L))
    (i : Site L) (x : Site L → Bool) (s : Bool) (b : Hist gs) (c : Fin L)
    (J : Finset (Fin gs.length)) (S : Finset (Site L)) (hj : J ⊆ gates gs c) :
    size (∏ j ∈ J, weight gs b j) ≤ 2^((p+1)*2*H) ∧
      size (∏ z ∈ S, accept gs A i x s b z) ≤ 1 := by
  constructor
  · rw [pow_mul]
    exact (size_prod_le (fun j _ => weight_le hg b j)).trans
      (Nat.pow_le_pow_right (by positivity) ((card_le_card hj).trans (h.width c)))
  · have ha (z : Site L) : size (accept gs A i x s b z) ≤ 1 := by
      rcases accept_cases gs A i x s b z with e|e <;> simp [e]
    simpa using size_prod_le (s := S) (f := accept gs A i x s b) (fun z _ => ha z)

theorem cell_le {p : ℕ} (hg : Small gs p) (h : Fits gs H) (A : Finset (Site L))
    (i : Site L) (x : Site L → Bool) (s : Bool) (k : ℕ) (u v w : Column H) :
    size (cell h A i x s k u v w) ≤ 2^((p+1)*2*H) := by
  unfold cell
  split
  · rename_i hk
    let c : Fin L := ⟨k,hk⟩
    obtain ⟨h₁,h₂⟩ := products_le hg h A i x s (decode h (patch c u v w)) c
      (gates gs c) (sites c) (Subset.refl _)
    have hp : size (padCheck h c v) ≤ 1 := by
      rcases padCheck_cases h c v with e|e <;> simp [e]
    exact (size_mul _ _).trans ((Nat.mul_le_mul ((size_mul _ _).trans (Nat.mul_le_mul hp h₁)) h₂).trans
      (by simp))
  · simp

end Paper.Seeded.ColumnLocal
