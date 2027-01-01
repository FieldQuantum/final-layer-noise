import Paper.TensorCostGaussian
import Paper.TensorCostTransfer

/-! Refinement of the two innermost folds to binary arithmetic. Both the
value and the bit counter are computed by the refined algorithm. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.TensorChain

/-- Compare an implementation returning a bit count with one counting RAM
instructions. The common bound also applies to operands containing zeros. -/
def Refines {α : Type*} (W : ℕ) (binary word : α × ℕ) : Prop :=
  binary.1 = word.1 ∧ binary.2 ≤ word.2 * opCost W

variable {W K D : ℕ}

theorem Refines.of_eq {α : Type*} (x : α) (n W : ℕ) : Refines W (x,n*opCost W) (x,n) :=
  ⟨rfl,le_rfl⟩

theorem DotFits.init {a b : Fin (D+1) → GaussianInt} (h : DotFits a b K) :
    DotFits (fun i : Fin D => a i.castSucc) (fun i => b i.castSucc) K := by
  refine ⟨fun i => h.left _, fun i => h.right _, fun i => h.products _, ?_⟩
  intro I
  have hs := h.partials (I.image Fin.castSucc)
  rw [sum_image (fun i _ j _ hij => Fin.castSucc_injective _ hij)] at hs
  exact hs

def bitDot (W : ℕ) : (n : ℕ) → (Fin n → GaussianInt) →
    (Fin n → GaussianInt × ℕ) → GaussianInt × ℕ
  | 0, _, _ => (0,0)
  | n+1, a, b =>
    let z := bitDot W n (fun i => a i.castSucc) (fun i => b i.castSucc)
    let k := b (Fin.last n)
    let t := Bit.gmul W (a (Fin.last n)) k.1
    let out := Bit.gadd W z.1 t.1
    (out.1, z.2 + k.2 + t.2 + out.2)

theorem bitDot_refines (a : Fin D → GaussianInt) (b B : Fin D → GaussianInt × ℕ)
    (hb : ∀ i, Refines W (b i) (B i)) (hs : DotFits a (fun i => (B i).1) K) (hk : K < W) :
    Refines W (bitDot W D a b) (chargedDot D a B) := by
  induction D with
  | zero => simp [Refines, bitDot, chargedDot]
  | succ n ih =>
    let y := Fin.last n
    let a' := fun i : Fin n => a i.castSucc
    let b' := fun i : Fin n => b i.castSucc
    let B' := fun i : Fin n => B i.castSucc
    let prev := bitDot W n a' b'
    let old := chargedDot n a' B'
    have ih' : Refines W prev old := ih _ _ _ (fun _ => hb _) hs.init
    have hpow : (2:ℕ)^K < 2^W := Nat.pow_lt_pow_right (by decide) hk
    have hprev : mag prev.1 < 2^W := by
      rw [ih'.1]
      unfold old
      rw [chargedDot_spec, Paper.Contraction.dot_spec]
      exact (hs.init.partials univ).trans_lt hpow
    have hlast : mag (b y).1 < 2^W := by
      rw [(hb y).1]
      exact (hs.right y).trans_lt hpow
    let t := Bit.gmul W (a y) (b y).1
    have ht : t.1 = a y * (B y).1 ∧ t.2 ≤ opCost W := by
      obtain ⟨he,hc⟩ := Bit.gmul_spec ((hs.left y).trans_lt hpow) hlast
      exact ⟨he.trans (congrArg (a y * ·) (hb y).1), hc⟩
    have hprod : mag t.1 < 2^W := by
      rw [ht.1]
      exact (hs.products y).trans_lt hpow
    let out := Bit.gadd W prev.1 t.1
    have ho : out.1 = prev.1+t.1 ∧ out.2 ≤ opCost W := Bit.gadd_spec hprev hprod
    change out.1 = old.1 + a y * (B y).1 ∧ prev.2 + (b y).2 + t.2 + out.2 ≤
      (old.2 + (B y).2 + 2) * opCost W
    constructor
    · rw [ho.1, ih'.1, ht.1]
    · rw [Nat.add_mul, Nat.add_mul, Nat.two_mul]
      have h₁ := ih'.2
      have h₂ := (hb y).2
      omega

def bitProd (W : ℕ) : List (GaussianInt × ℕ) → GaussianInt × ℕ
  | [] => (1,0)
  | h :: l =>
    let z := bitProd W l
    let y := Bit.gmul W h.1 z.1
    (y.1, h.2 + y.2 + z.2)

theorem bitProd_refines {α : Type*} (l : List α) (f F : α → GaussianInt × ℕ)
    (hf : ∀ i ∈ l, Refines W (f i) (F i))
    (hs : ∀ z : List GaussianInt, z.Sublist (l.map fun i => (F i).1) → mag z.prod < 2^W) :
    Refines W (bitProd W (l.map f)) (chargedProd (l.map F)) := by
  induction l with
  | nil => simp [Refines, bitProd, chargedProd]
  | cons i l ih =>
    let z := bitProd W (l.map f)
    let Z := chargedProd (l.map F)
    have h := hf i List.mem_cons_self
    have hz : Refines W z Z := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
      (fun v hv => hs v (List.Sublist.cons _ hv))
    have hleft : mag (f i).1 < 2^W := by
      rw [h.1]
      simpa using hs [(F i).1] (List.singleton_sublist.mpr (by simp))
    have hright : mag z.1 < 2^W := by
      rw [hz.1]
      unfold Z
      rw [chargedProd_value, List.map_map]
      exact hs _ (List.Sublist.cons _ (List.Sublist.refl _))
    let t := Bit.gmul W (f i).1 z.1
    have ht : t.1 = (f i).1*z.1 ∧ t.2 ≤ opCost W := Bit.gmul_spec hleft hright
    change t.1 = (F i).1 * Z.1 ∧ (f i).2 + t.2 + z.2 ≤ ((F i).2 + 1 + Z.2) * opCost W
    constructor
    · rw [ht.1, h.1, hz.1]
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add h.2 ht.2) hz.2

theorem bitProd_ofFn {n : ℕ} (f F : Fin n → GaussianInt × ℕ)
    (hf : ∀ i, Refines W (f i) (F i))
    (hs : ∀ z : List GaussianInt, z.Sublist (List.ofFn fun i => (F i).1) → mag z.prod < 2^W) :
    Refines W (bitProd W (List.ofFn f)) (chargedProd (List.ofFn F)) := by
  have aux := bitProd_refines (W := W) (List.ofFn (id : Fin n → Fin n)) f F
    (fun i _ => hf i) (by simpa only [List.map_ofFn, Function.comp_id] using hs)
  simpa only [List.map_ofFn, Function.comp_id] using aux

end Paper.TensorCost
