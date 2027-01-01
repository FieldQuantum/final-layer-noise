import Paper.ObservableCostDyadic

/-!
# Evaluating a product of bounded local eigenvalues

Each local value service can return an arbitrary encoded dyadic.
After adaptation, the product is accumulated by signed binary
multiplication with a common denominator per factor.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset Paper.TensorCost Paper.ObservableCost

variable {n k W B p : ℕ}

/-- Public lengths for requesting p bits of absolute product accuracy. -/
def productWidth (n k : ℕ) := (n+1)*(k+1)

def productSetup (n p : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let u := n + p + 3
  let a := Bit.add u p n
  let b := Bit.add u n 1
  let c := Bit.add u a.1 1
  let e := Bit.mul u n a.1
  let w := Bit.mul u b.1 c.1
  ((a.1,e.1,w.1), a.2 + b.2 + c.2 + e.2 + w.2 + 128*(u+1))

def productSetupCost (n p : ℕ) := 1024 * ((n+p+3)+1)^2

theorem productSetup_spec (n p : ℕ) :
    (productSetup n p).1 = (p+n,n*(p+n),productWidth n (p+n)) ∧
    (productSetup n p).2 ≤ productSetupCost n p := by
  let u := n + p + 3
  have hu : u = n + p + 3 := rfl
  have hp := Nat.lt_two_pow_self (n := u)
  have hn : n < 2^u := by omega
  have hk : p+n < 2^u := by omega
  obtain ⟨ea,ca⟩ := Bit.add_spec (show p < 2^u by omega) hn
  obtain ⟨eb,cb⟩ := Bit.add_spec hn (show 1 < 2^u by omega)
  obtain ⟨ec,cc⟩ := Bit.add_spec hk (show 1 < 2^u by omega)
  obtain ⟨ee,ce⟩ := Bit.mul_spec hn hk
  obtain ⟨ew,cw⟩ := Bit.mul_spec (show n+1 < 2^u by omega) (show p+n+1 < 2^u by omega)
  simp only [productSetup, ← hu, ea, eb, ec, ee, ew, productWidth, true_and]
  change _ ≤ 1024 * (u+1)^2
  nlinarith only [ca,cb,cc,ce,cw]

def wordProduct (W : ℕ) : (n : ℕ) → (Fin n → ℤ × ℕ) → ℤ × ℕ
  | 0, _ => (1,0)
  | j+1, r =>
    let a := wordProduct W j (fun i => r i.castSucc)
    let x := r (Fin.last j)
    let z := Bit.imul W a.1 x.1
    (z.1,a.2 + x.2 + z.2 + 64*(W+1))

def wordStep (B W : ℕ) := B + 512*(W+1)^2

theorem wordProduct_spec (hw : n*(k+1) < W) (r : Fin n → ℤ × ℕ)
    (hm : ∀ i, (r i).1.natAbs ≤ 2^(k+1)) (hc : ∀ i, (r i).2 ≤ B) :
    let z := wordProduct W n r
    z.1 = ∏ i, (r i).1 ∧ z.1.natAbs ≤ 2^(n*(k+1)) ∧ z.2 ≤ n * wordStep B W := by
  induction n with
  | zero => simp [wordProduct]
  | succ j ih =>
    rw [Nat.succ_mul] at hw
    let a := wordProduct W j (fun i => r i.castSucc)
    let x := r (Fin.last j)
    let z := Bit.imul W a.1 x.1
    obtain ⟨ea,ha,ca⟩ := ih (by omega) (fun i => r i.castSucc)
      (fun i => hm _) (fun i => hc _)
    have hx : x.1.natAbs ≤ 2^(k+1) := hm _
    have ha' : a.1.natAbs < 2^W := ha.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hx' : x.1.natAbs < 2^W := hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    obtain ⟨ez,cz⟩ := Bit.imul_spec ha' hx'
    change z.1 = _ ∧ z.1.natAbs ≤ _ ∧ a.2 + x.2 + z.2 + 64*(W+1) ≤ _
    refine ⟨?_,?_,?_⟩
    · change a.1 = _ at ea
      rw [ez,ea,Fin.prod_univ_castSucc]
    · rw [ez,Int.natAbs_mul,Nat.succ_mul,pow_add]
      exact Nat.mul_le_mul ha hx
    · rw [Nat.succ_mul j]
      change a.2 ≤ j * wordStep B W at ca
      have cx : x.2 ≤ B := hc _
      have hz : z.2 + 64*(W+1) ≤ 512*(W+1)^2 := by
        change z.2 ≤ 256*(W+1)^2 at cz
        nlinarith only [cz]
      unfold wordStep at ca ⊢
      omega

variable {I : Type*} (e : Fin n ≃ I)

/-- The label at each position selects the eigenvalue of the corresponding
local matrix. The ordering e fixes the wiring independently of the record. -/
def productOracle (B : ℕ) (g : I → ℕ → Bool → OracleInput.Dyad × ℕ)
    (p : ℕ) (x : I → Bool) : OracleInput.Dyad × ℕ :=
  let a := productSetup n p
  let z := wordProduct a.1.2.2 n (fun i => response B a.1.1 (g (e i)) (x (e i)))
  ((z.1,a.1.2.1),a.2 + z.2 + 64*(a.1.2.2+1))

def productBudget (B n p : ℕ) :=
  let w := productWidth n (p+n)
  productSetupCost n p + n * wordStep (responseBudget B (p+n)) w + 64*(w+1)

theorem productWidth_le (B n p : ℕ) :
    productWidth n (p+n) ≤ productBudget B n p := by
  unfold productBudget
  dsimp only
  omega

variable {g : I → ℕ → Bool → OracleInput.Dyad × ℕ} {f : I → Bool → ℝ}

theorem productOracle_spec (hf : ∀ i j, |f i j| ≤ 1)
    (hg : ∀ i, ResponseFits (f i) (g i) B (p+n)) (x : I → Bool) :
    let z := productOracle e B g p x
    z.1 = (∏ i : Fin n, (response B (p+n) (g (e i)) (x (e i))).1, n * (p+n)) ∧
    OracleInput.Encoded (productBudget B n p) z.1 ∧ z.2 ≤ productBudget B n p := by
  let k := p+n
  let W := productWidth n k
  let r := fun i => response B k (g (e i)) (x (e i))
  have hw : n*(k+1) < W := by
    unfold W productWidth
    rw [Nat.succ_mul]
    omega
  obtain ⟨ea,ca⟩ := productSetup_spec n p
  obtain ⟨ez,hz,cz⟩ := wordProduct_spec hw r (fun i => (hg _).magnitude (hf _) _)
    (fun i => (hg _).cost _)
  simp only [productOracle,ea]
  have hw' : W ≤ productBudget B n p := productWidth_le B n p
  refine ⟨Prod.ext ez rfl, ⟨?_,?_⟩, ?_⟩
  · exact hz.trans_lt (Nat.pow_lt_pow_right (by decide) (hw.trans_le hw'))
  · have ht : n*k ≤ productBudget B n p :=
      ((Nat.mul_le_mul_left n (Nat.le_succ k)).trans hw.le).trans hw'
    exact ht.trans_lt Nat.lt_two_pow_self
  · exact Nat.add_le_add (Nat.add_le_add ca cz) le_rfl

end Paper.ObservableProgram
