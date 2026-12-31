import Paper.Seeded.ColumnRefine
import Paper.Seeded.ColumnSchedule

/-!
# Binary evaluation of a three-column factor

All Gaussian products, including the two-copy coefficient of a single
gate, use the signed bit routines. The products are taken in explicit
list order. Bounds for every suffix follow from the subset bounds for
the same occurrence and site sets as in 'ColumnLocal.localValue'.

Non-arithmetic work uses the scan prices of 'ColumnSchedule.factorOps'.
Both filters pay for their whole source lists, including rejected entries.
The two output labels in a gate weight are read separately, as are the
four wires supplying their inputs. Conjugation flips a sign bit.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnFactorBits

open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.IntegerQuery Paper.Seeded.GateHistory
open Paper.Seeded.ColumnPack Paper.Seeded.ColumnInput Paper.Seeded.ColumnLocal
open Paper.Seeded.ColumnDP (size)
open Paper.Seeded.ColumnRefine (Scalar load mul)
open Paper.Seeded.ColumnArithmetic (bitUnits)
open Paper.Seeded.ColumnSchedule (factorOps addressOps)

variable {k : ℕ} {α : Type}

/-- Upper price in units of one word operation. -/
def Priced (k : ℕ) (r : Scalar) (z : GaussianInt) (n : ℕ) : Prop :=
  r.val = z ∧ r.ops ≤ n * bitUnits k

theorem priced_load (k : ℕ) (z : GaussianInt) (n : ℕ) :
    Priced k (load k z n) z n := ⟨rfl, le_rfl⟩

theorem Priced.mul {a b : Scalar} {z w : GaussianInt} {m n : ℕ}
    (ha : Priced k a z m) (hb : Priced k b w n) (hz : size z ≤ 2^k) (hw : size w ≤ 2^k) :
    Priced k (ColumnRefine.mul k a b) (z*w) (m+n+1) := by
  have h₁ : size a.val ≤ 2^k := ha.1.symm ▸ hz
  have h₂ : size b.val ≤ 2^k := hb.1.symm ▸ hw
  obtain ⟨e,c⟩ := ColumnArithmetic.mul_spec h₁ h₂
  refine ⟨e.trans (congrArg₂ (· * ·) ha.1 hb.1), ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add ha.2 hb.2) c

theorem Priced.weaken {a : Scalar} {z : GaussianInt} {m n : ℕ}
    (ha : Priced k a z m) (h : m ≤ n) : Priced k a z n :=
  ⟨ha.1, ha.2.trans (Nat.mul_le_mul_right _ h)⟩

def product (k : ℕ) (g : α → Scalar) : List α → Scalar
  | [] => load k 1 0
  | i :: is => mul k (g i) (product k g is)

theorem product_spec [DecidableEq α] {g : α → Scalar} {f : α → GaussianInt}
    {rate : ℕ} (hg : ∀ i, Priced k (g i) (f i) rate)
    (xs : List α) (hd : xs.Nodup)
    (hb : ∀ J ⊆ xs.toFinset, size (∏ i ∈ J, f i) ≤ 2^k) :
    Priced k (product k g xs) (∏ i ∈ xs.toFinset, f i) (xs.length * (rate+1)) := by
  induction xs with
  | nil =>
    simp only [product, List.toFinset_nil, prod_empty, List.length_nil, Nat.zero_mul]
    exact priced_load _ _ _
  | cons i is ih =>
    obtain ⟨hi,hd'⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons] at hb
    have hs := hb is.toFinset (subset_insert _ _)
    have ht := ih hd' (fun J hJ => hb J (hJ.trans (subset_insert _ _)))
    have hu := hb {i} (singleton_subset_iff.mpr (mem_insert_self _ _))
    rw [prod_singleton] at hu
    rw [product, List.toFinset_cons, prod_insert (by simpa only [List.mem_toFinset]),
        List.length_cons, Nat.succ_mul]
    exact ((hg i).mul ht hu hs).weaken (by omega)

variable {L H p : ℕ} {gs : List (WordGate L)}

/-- One lookup of a previous wire value may read every gate and recompute
its address. These are the word rates used by the outer schedule. -/
def wireRate (m H : ℕ) := 1 + m * (addressOps m H + 3*(m+1) + 8)

def gateRate (m H : ℕ) :=
  4 * wireRate m H + 2 * addressOps m H + 8*(m+1) + 2*16 + 8

def siteRate (n m H : ℕ) := 2 * wireRate m H + 2*n + 9

/-- Even a rejected index pays for scanning the gate list to read its key.
Allow a full digit traversal for every candidate padding position. -/
def setupRate (n m H : ℕ) :=
  H * (m * (addressOps m H + 2) + (4*H+4)) + m*(m+3) + n*2 + 2

theorem rate_identity (n m H : ℕ) :
    setupRate n m H + m * (gateRate m H + 1 + 1) + 1 + n * (siteRate n m H + 1) + 1 =
      factorOps n m H := by
  unfold factorOps setupRate gateRate siteRate wireRate
  ring

def weightBits (k H : ℕ) (gs : List (WordGate L)) (b : Hist gs) (j : Fin gs.length) : Scalar :=
  let z := factor gs (fun t => (b t).1) j
  let w := star (factor gs (fun t => (b t).2) j)
  mul k (load k z (gateRate gs.length H)) (load k w 0)

theorem weight_spec (hg : Small gs p) (hk : p+1 ≤ k) (b : Hist gs) (j : Fin gs.length) :
    Priced k (weightBits k H gs b j) (weight gs b j) (gateRate gs.length H + 1) := by
  have hf (f : Label → EdgeSpace) :
      size (factor gs (fun t => f (b t)) j) ≤ 2^k := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hk)
    rw [pow_succ, mul_two]
    exact Nat.add_le_add (max_le_iff.mp (hg j _ _)).1 (max_le_iff.mp (hg j _ _)).2
  have st (z : GaussianInt) : size (star z) = size z := by
    change z.re.natAbs + (-z.im).natAbs = _
    rw [Int.natAbs_neg]
    rfl
  let z := factor gs (fun t => (b t).1) j
  let w := star (factor gs (fun t => (b t).2) j)
  have hw : size w ≤ 2^k := by unfold w; rw [st]; exact hf Prod.snd
  have h := (priced_load k z (gateRate gs.length H)).mul (priced_load k w 0) (hf Prod.fst) hw
  rw [Nat.add_zero] at h
  exact h

def gateList (gs : List (WordGate L)) (c : Fin L) :=
  (List.finRange gs.length).filter fun j => decide (key gs j = c)

def siteList (c : Fin L) : List (Site L) :=
  (List.finRange L ×ˢ List.finRange L).filter fun z => decide (z.2 = c)

theorem gateList_spec (gs : List (WordGate L)) (c : Fin L) :
    (gateList gs c).Nodup ∧ (gateList gs c).toFinset = gates gs c ∧
      (gateList gs c).length ≤ gs.length := by
  refine ⟨(List.nodup_finRange _).filter _, ?_, ?_⟩
  · ext j
    simp [gateList, gates]
  · simpa using List.length_filter_le (fun j => decide (key gs j = c)) (List.finRange gs.length)

theorem siteList_spec (c : Fin L) :
    (siteList c).Nodup ∧ (siteList c).toFinset = sites c ∧ (siteList c).length ≤ L*L := by
  refine ⟨((List.nodup_finRange _).product (List.nodup_finRange _)).filter _, ?_, ?_⟩
  · ext ⟨r,q⟩
    simp [siteList, sites, List.mem_product]
  · simpa [List.length_product] using List.length_filter_le (fun z : Site L => decide (z.2 = c))
      (List.finRange L ×ˢ List.finRange L)

def gateProduct (k H : ℕ) (gs : List (WordGate L)) (b : Hist gs) (c : Fin L) :=
  product k (weightBits k H gs b) (gateList gs c)

def siteProduct (k H : ℕ) (gs : List (WordGate L)) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (b : Hist gs) (c : Fin L) :=
  product k (fun z => load k (accept gs A i x s b z) (siteRate (L*L) gs.length H)) (siteList c)

theorem gate_product_spec (hg : Small gs p) (hk : p+1 ≤ k) (b : Hist gs) (c : Fin L)
    (hb : ∀ J ⊆ gates gs c, size (∏ j ∈ J, weight gs b j) ≤ 2^k) :
    Priced k (gateProduct k H gs b c) (∏ j ∈ gates gs c, weight gs b j)
      (gs.length * (gateRate gs.length H + 1 + 1)) := by
  obtain ⟨hd,he,hl⟩ := gateList_spec gs c
  have hh := product_spec (weight_spec (H := H) hg hk b) (gateList gs c) hd (by rw [he]; exact hb)
  rw [he] at hh
  exact hh.weaken (Nat.mul_le_mul_right _ hl)

theorem site_product_spec (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (b : Hist gs) (c : Fin L)
    (hb : ∀ S : Finset (Site L), size (∏ z ∈ S, accept gs A i x s b z) ≤ 2^k) :
    Priced k (siteProduct k H gs A i x s b c) (∏ z ∈ sites c, accept gs A i x s b z)
      (L*L * (siteRate (L*L) gs.length H + 1)) := by
  obtain ⟨hd,he,hl⟩ := siteList_spec c
  have hh := product_spec
    (fun z => priced_load k (accept gs A i x s b z) (siteRate (L*L) gs.length H))
    (siteList c) hd (fun S _ => hb S)
  rw [he] at hh
  exact hh.weaken (Nat.mul_le_mul_right _ hl)

def localBits (k : ℕ) (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (c : Fin L) (u v w : Column H) : Scalar :=
  let b := decode h (patch c u v w)
  let r := load k (padCheck h c v) (setupRate (L*L) gs.length H)
  mul k (mul k r (gateProduct k H gs b c)) (siteProduct k H gs A i x s b c)

theorem local_spec (h : Fits gs H) (hg : Small gs p) (hk : (p+1)*2*H+p+2 ≤ k)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (c : Fin L) (u v w : Column H) :
    Priced k (localBits k h A i x s c u v w) (localValue h A i x s c u v w)
      (factorOps (L*L) gs.length H) := by
  let b := decode h (patch c u v w)
  have h1 : 1 ≤ (2:ℕ)^k := Nat.two_pow_pos k
  have hp : size (padCheck h c v) ≤ 1 := by
    rcases padCheck_cases h c v with e|e <;> simp [e]
  have hj (J : Finset (Fin gs.length)) (hs : J ⊆ gates gs c) :
      size (∏ j ∈ J, weight gs b j) ≤ 2^k :=
    (products_le hg h A i x s b c J ∅ hs).1.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hs (S : Finset (Site L)) : size (∏ z ∈ S, accept gs A i x s b z) ≤ 2^k :=
    (products_le hg h A i x s b c ∅ S (empty_subset _)).2.trans h1
  have pad := priced_load k (padCheck h c v) (setupRate (L*L) gs.length H)
  have a := gate_product_spec (H := H) hg (by omega : p+1 ≤ k) b c hj
  have t := site_product_spec (H := H) A i x s b c hs
  have hz := hj (gates gs c) (Subset.refl _)
  have hz' : size (padCheck h c v * ∏ j ∈ gates gs c, weight gs b j) ≤ 2^k :=
    (ColumnDP.size_mul _ _).trans ((Nat.mul_le_mul hp hz).trans (by simp))
  have hh := (pad.mul a (hp.trans h1) hz).mul t hz' (hs (sites c))
  rw [rate_identity] at hh
  exact hh

/-- This interface has the same arguments as the factor passed to the
transfer, with an additional public exponent k for binary registers. -/
def cell (k : ℕ) (h : Fits gs H) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (j : ℕ) (u v w : Column H) : Scalar :=
  if hj : j < L then localBits k h A i x s ⟨j,hj⟩ u v w else load k 0 1

theorem cell_spec (h : Fits gs H) (hg : Small gs p) (hk : (p+1)*2*H+p+2 ≤ k)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (j : ℕ) (u v w : Column H) :
    (cell k h A i x s j u v w).val = ColumnLocal.cell h A i x s j u v w ∧
    (cell k h A i x s j u v w).ops ≤ factorOps (L*L) gs.length H * bitUnits k := by
  change Priced k (cell k h A i x s j u v w) (ColumnLocal.cell h A i x s j u v w)
    (factorOps (L*L) gs.length H)
  unfold cell ColumnLocal.cell
  split
  · exact local_spec h hg hk _ _ _ _ _ _ _ _
  · exact (priced_load k 0 1).weaken ((by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _))

end Paper.Seeded.ColumnFactorBits
