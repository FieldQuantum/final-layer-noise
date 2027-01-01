import Paper.ReviewIteratePorts
import Paper.ReviewIterateCompress

/-!
# Four binary indices per crossing gate

We restrict a complete right-column history to the incoming and outgoing
ket-bra pairs at its exposed gates. Arbitrary numbering of those tuples
gives a single, fixed-size array index across the entire sweep. Unused
array positions need no special treatment by the contraction theorem.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Ports
open Finset FinalLayer Paper.TensorChain Paper.Circuit
open scoped Classical
noncomputable section
variable {L d χ : ℕ} (ls : Exact.Physical L d)

abbrev Packet (c : ℕ) := ↥(slots ls c) → (Qubit × Qubit) × (Qubit × Qubit)

theorem card_packet (c : ℕ) :
    Fintype.card (Packet ls c) = 2 ^ (4 * (slots ls c).card) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,pow_mul]
  rfl

def Fits (χ : ℕ) := ∀ c, c+1 < L → 4 * (slots ls c).card ≤ χ

theorem room (h : Fits ls χ) {c : ℕ} (hc : c+1 < L) : Fintype.card (Packet ls c) ≤ 2^χ := by
  rw [card_packet]
  exact Nat.pow_le_pow_right (by decide) (h c hc)

variable (w : ℕ) (i : Site L)

def expose (c : ℕ) (b : Fin (dim w d i)) : Packet ls c := fun p =>
  let x := readWire w d i b p.val.2
  (x p.val.1.castSucc, x p.val.1.succ)

def code (h : Fits ls χ) : Compress.Projection (dim w d i) (2^χ)
  | 0, _ => ⟨0,by positivity⟩
  | c+1, b =>
    if hc : c+1 < L then
      Fin.castLE (room ls h hc) (Fintype.equivFin _ (expose ls w i c b))
    else ⟨0,by positivity⟩

theorem right_pin (h : Fits ls χ) (b : Fin (dim w d i)) :
    code ls w i h L b = ⟨0,by positivity⟩ := by
  cases L with
  | zero => rfl
  | succ L => simp [code]

theorem readable (h : Fits ls χ) {c : ℕ} {a b : Fin (dim w d i)}
    (he : code ls w i h (c+1) a = code ls w i h (c+1) b) (t : Fin d) (r : Fin L)
    (hp : (t,r) ∈ slots ls c) :
    readWire w d i a r t.castSucc = readWire w d i b r t.castSucc ∧
    readWire w d i a r t.succ = readWire w d i b r t.succ := by
  have hc : c+1 < L := by
    by_contra! hn
    rw [empty ls hn] at hp
    simp at hp
  rw [code,code,dif_pos hc,dif_pos hc] at he
  have he' : expose ls w i c a = expose ls w i c b :=
    (Fintype.equivFin _).injective (Fin.ext (congrArg (fun x : Fin (2^χ) => x.val) he))
  exact Prod.mk.inj (congrFun he' ⟨(t,r),hp⟩)

end
end Paper.ReviewIterate.Ports
