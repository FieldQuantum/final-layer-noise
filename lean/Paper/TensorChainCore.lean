import Paper.Contraction
import Mathlib.Algebra.BigOperators.Fin

/-!
# A finite column sweep on a clipped strip

A bond stores both copies of every wire in one column at times 0 through d.
The right exterior bond is fixed to one word and has no multiplicity. The left
exterior vector is constant. The column digits use explicit mixed-radix
equivalences, so reading a digit does not enumerate permutations or histories.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.Contraction

section Sweep
variable {R : Type*} [CommSemiring R]

/-- One kernel per column. The final vector pins the extra right-hand word. -/
def transfer (D L : ℕ) (M : ℕ → Fin D → Fin D → R) : R × ℕ :=
  contract (D := fun _ => D) (fun _ => 1) M L (fun k => if k.val = 0 then 1 else 0)

theorem transfer_cost (D L : ℕ) (M : ℕ → Fin D → Fin D → R) :
    (transfer D L M).2 = 2 * (L * (D * D) + D) := by
  simp [transfer, contract_cost]

private theorem weight_eq_prod {D : ℕ} (M : ℕ → Fin D → Fin D → R)
    (L : ℕ) (p : Fin (L+1) → Fin D) :
    weight (D := fun _ => D) (fun _ => 1) M L (Fin.init p) (p (Fin.last L)) =
      ∏ j : Fin L, M j.val (p j.castSucc) (p j.succ) := by
  induction L with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight, ih (Fin.init p), Fin.prod_univ_castSucc]
    rfl

/-- Extend the path by one fixed word for the last kernel's second argument. -/
def pad {D L : ℕ} (hD : 0 < D) (p : Fin L → Fin D) : Fin (L+1) → Fin D :=
  Fin.snoc (α := fun _ => Fin D) p ⟨0, hD⟩

@[simp] theorem pad_castSucc {D L : ℕ} (hD : 0 < D) (p : Fin L → Fin D) (j : Fin L) :
    pad hD p j.castSucc = p j := Fin.snoc_castSucc _ _ _

/-- Exact product along each assignment to physical columns. -/
theorem transfer_eq_sum {D : ℕ} (hD : 0 < D) (L : ℕ) (M : ℕ → Fin D → Fin D → R) :
    (transfer D L M).1 =
      ∑ p : Fin L → Fin D, ∏ j : Fin L, M j.val (p j) (pad hD p j.succ) := by
  rw [transfer, contract_eq_sum, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (L+1) => Fin D)),
    Fintype.sum_prod_type]
  rw [sum_eq_single (⟨0,hD⟩ : Fin D)]
  · apply sum_congr rfl
    intro p _
    rw [weight_eq_prod]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, mul_one]
    rfl
  · intro k _ hk
    have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [Fin.snocEquiv_apply, hk']
  · exact fun h => (h (mem_univ _)).elim
end Sweep

variable {L : ℕ}

/-- First row of the causal strip, clipped at the upper boundary. -/
def base (w d : ℕ) (i : Site L) : ℕ := i.1.val - (w + d)

/-- Height, clipped at the lower boundary too. -/
def height (w d : ℕ) (i : Site L) : ℕ :=
  min L (i.1.val + d + 1) - base w d i

theorem height_le (w d : ℕ) (i : Site L) : height w d i ≤ w + 2 * d + 1 := by
  unfold height base
  omega

/-- An actual row address is in the clipped interval. -/
def inside (w d : ℕ) (i : Site L) (r : Fin L) : Prop :=
  base w d i ≤ r.val ∧ r.val - base w d i < height w d i

instance (w d : ℕ) (i : Site L) (r : Fin L) : Decidable (inside w d i r) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem inside_of_ball {w d : ℕ} {i v : Site L}
    (hv : v ∈ Paper.LightCone.ball (insert i (Paper.Sampler.windowOf w i)) d) :
    inside w d i v.1 := by
  have h := (Paper.MainTheorems.backward_cone_strip_height (w := w) (d := d) i).1 v hv
  unfold inside height base
  omega

/-- Two bits per site and time, one per copy. -/
abbrev WireValues (d : ℕ) := Fin (d+1) → Qubit × Qubit

def dim (w d : ℕ) (i : Site L) : ℕ := (4 ^ (d+1)) ^ height w d i

theorem dim_pos (w d : ℕ) (i : Site L) : 0 < dim w d i := by
  unfold dim
  positivity

theorem dim_bound (w d : ℕ) (i : Site L) :
    dim w d i ≤ 4 ^ ((d+1) * (w + 2 * d + 1)) := by
  rw [dim, pow_mul]
  exact Nat.pow_le_pow_right (by positivity) (height_le _ _ _)

/-- Decode one column by extracting row digits, then time digits. -/
def digits (w d : ℕ) (i : Site L) :
    Fin (dim w d i) ≃ (Fin (height w d i) → WireValues d) :=
  (finFunctionFinEquiv (m := 4 ^ (d+1)) (n := height w d i)).symm.trans
    (Equiv.piCongrRight fun _ =>
      (finFunctionFinEquiv (m := 4) (n := d+1)).symm.trans
        (Equiv.piCongrRight fun _ => (finProdFinEquiv (m := 2) (n := 2)).symm))

/-- Read one wire, returning all zeros for a row outside the strip. -/
def readWire (w d : ℕ) (i : Site L) (k : Fin (dim w d i)) (r : Fin L) : WireValues d :=
  if h : inside w d i r then digits w d i k ⟨r.val - base w d i, h.2⟩ else 0

/-- Recover all site histories from a path through the column tables. -/
def unpack (w d : ℕ) (i : Site L) (p : Fin L → Fin (dim w d i)) (v : Site L) :
    WireValues d :=
  readWire w d i (p v.2) v.1

private def row (w d : ℕ) (i : Site L) (j : Fin (height w d i)) : Fin L :=
  ⟨base w d i + j.val, by have := j.isLt; unfold height at this; omega⟩

private def pack (w d : ℕ) (i : Site L) (h : Site L → WireValues d)
    (c : Fin L) : Fin (dim w d i) :=
  (digits w d i).symm (fun j => h (row w d i j, c))

private theorem pack_unpack (w d : ℕ) (i : Site L) (p : Fin L → Fin (dim w d i)) :
    pack w d i (unpack w d i p) = p := by
  funext c
  apply (digits w d i).injective
  rw [pack, Equiv.apply_symm_apply]
  funext j
  have hr : inside w d i (row w d i j) := by
    simp only [inside, row]
    omega
  rw [unpack, readWire, dif_pos hr]
  simp [row]

private theorem unpack_pack (w d : ℕ) (i : Site L) (h : Site L → WireValues d)
    (hh : ∀ v, ¬inside w d i v.1 → h v = 0) :
    unpack w d i (pack w d i h) = h := by
  funext v
  by_cases hv : inside w d i v.1
  · rw [unpack, readWire, dif_pos hv, pack, Equiv.apply_symm_apply]
    have hr : row w d i ⟨v.1.val - base w d i, hv.2⟩ = v.1 :=
      Fin.ext (Nat.add_sub_of_le hv.1)
    rw [hr]
  · rw [unpack, readWire, dif_neg hv, hh v hv]

/-- The sum over column words counts every supported physical history once.
No factor of two is lost on idle wires outside the strip. -/
theorem sum_unpack {R : Type*} [AddCommMonoid R] (w d : ℕ) (i : Site L)
    (f : (Site L → WireValues d) → R)
    (hf : ∀ h v, ¬inside w d i v.1 → h v ≠ 0 → f h = 0) :
    (∑ p, f (unpack w d i p)) = ∑ h, f h := by
  apply Fintype.sum_of_injective (unpack w d i) (Function.LeftInverse.injective
    (show Function.LeftInverse (pack w d i) (unpack w d i) from pack_unpack w d i))
    _ _ _ (fun _ => rfl)
  intro h hn
  by_contra hne
  apply hn
  exact ⟨pack w d i h, unpack_pack w d i h fun v hv => by
    by_contra hv'
    exact hne (hf h v hv hv')⟩

end Paper.TensorChain
