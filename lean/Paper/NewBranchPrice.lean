import Paper.NewBranchWords

/-!
# Exact separation of the signed-word query bill

Changing the prices of the fetched words leaves every sample unchanged.
The difference of the charged times is precisely the tariff sum for 32
scalar entries per gate occurrence and one for the noise rate.
-/
set_option autoImplicit false
namespace Paper.NewBranch
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OperationalCost (core load_eq run asTape)
open Paper.OracleInput (bits gateBits Header header)
open Paper.RouteCostModel (Call Component call_count digits full_charge)

variable {σ : ℕ → Fin 4} {L d : ℕ}

def queryBill (T j M : ℕ) (σ : ℕ → Fin 4) (L d : ℕ) : ℕ :=
  32 * (edges σ L d).length * (T * (L*L + (gateBits L d M + 2) + 1)^j) +
    T * (L*L + (bits (L*L) M + 1) + 1)^j

private theorem bill_eq (T j M : ℕ) (σ : ℕ → Fin 4) (L d : ℕ) :
    (∑ i : Call σ L d, T * (L*L + (digits M i + 1) + 1)^j) = queryBill T j M σ L d := by
  rw [Fintype.sum_option]
  simp only [digits, sum_const, card_univ, (call_count σ L d).1, smul_eq_mul, queryBill]
  exact Nat.add_comm _ _

theorem word_charge (T j M : ℕ) (y : Words σ L d) (i : Call σ L d) :
    (RouteCostModel.read (table (pack T j M y)) M i).2 =
      T * (L*L + (digits M i + 1) + 1)^j +
        (RouteCostModel.read (table (pack 0 0 M y)) M i).2 := by
  rcases i with (_|⟨⟨k,a,b⟩,t⟩) <;>
    simp [RouteCostModel.read, RouteCostModel.reply, Reply.read, table, pack, word,
      Nat.add_assoc]

theorem input_price (T j K M : ℕ) (y : Words σ L d) :
    let a := table (pack T j M y)
    let b := table (pack 0 0 M y)
    a.gateTime (header L d K M).r (header L d K M).gateRequest + (a.control K M).2.2.2 =
      queryBill T j M σ L d +
        (b.gateTime (header L d K M).r (header L d K M).gateRequest + (b.control K M).2.2.2) := by
  intro a b
  have ha := full_charge a K M
  have hb := full_charge b K M
  rw [Service.header_eq] at ha hb
  rw [← ha, ← hb, ← bill_eq, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => word_charge T j M y i

/-- The integer sample can be evaluated on pre-encoded data. Oracle
billing then adds a deterministic quantity to its charge. -/
theorem same_sample (T j K M : ℕ) (y : Words σ L d) (s : Tape L M) :
    let base := sample K M (pack 0 0 M y) s
    sample K M (pack T j M y) s = (base.1, queryBill T j M σ L d + base.2) := by
  let a := table (pack T j M y)
  let b := table (pack 0 0 M y)
  have hc : (a.control K M).2.1 = (b.control K M).2.1 := rfl
  have hs : (a.control K M).2.2.1 = (b.control K M).2.2.1 := rfl
  let q := header L d K M
  let t (o : Service σ L d) := core o q q.history (o.control K M).2.1 s
  have form (o : Service σ L d) :
      run o K M none s = ((t o).1,(o.control K M).2.2.1 +
        2*q.n*q.b + (o.control K M).2.2.2 + (t o).2) := by
    have hx (r : Header) (hr : r = header L d K M) :
        let u := o.control K M
        let y := core o r r.history u.2.1 (asTape r hr s)
        (y.1,u.2.2.1 + 2*r.n*r.b + u.2.2.2 + y.2) =
          ((t o).1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + (t o).2) := by
      subst r
      rfl
    exact hx _ (o.header_eq K M)
  have hh : (t a).1 = (t b).1 ∧ (a.control K M).2.2.2 + (t a).2 =
      queryBill T j M σ L d + ((b.control K M).2.2.2 + (t b).2) := by
    have he : a.gates q.r q.gateRequest = b.gates q.r q.gateRequest := rfl
    simp only [t,core,load_eq,hc,he,true_and]
    have hp : a.gateTime q.r q.gateRequest +
        (a.control K M).2.2.2 = queryBill T j M σ L d +
        (b.gateTime q.r q.gateRequest + (b.control K M).2.2.2) :=
      input_price T j K M y
    omega
  intro base
  change run a K M none s = ((run b K M none s).1,queryBill T j M σ L d +
    (run b K M none s).2)
  rw [form a,form b,hh.1,hs]
  simp only [Prod.mk.injEq, true_and]
  omega

/-- The per-circuit TV error is independent of the oracle tariff even
for a table with no approximation guarantee. -/
theorem same_error {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (T j K M : ℕ)
    (X : Ensemble σ L d) (y : Words σ L d) :
    discrepancy h0 h1 K M X (pack T j M y) =
      discrepancy h0 h1 K M X (pack 0 0 M y) := by
  have h : (fun s : Tape L M => (sample K M (pack T j M y) s).1) =
      fun s : Tape L M => (sample K M (pack 0 0 M y) s).1 := by
    funext s
    rw [same_sample]
  unfold discrepancy
  rw [h]

end Paper.NewBranch
