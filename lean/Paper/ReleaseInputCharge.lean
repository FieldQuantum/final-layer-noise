import Paper.ReleaseSampling
import Paper.NewBranchPrice

/-!
# The finite-input charge in the sampling theorems

The total charge covers every bit of the tolerance prefix, the two signed
tables and the three independent random tapes, including the fair selector.
The exact tariff identity separates the cost of obtaining the scalar answers
from the work on pre-encoded data. Charging the ticket sweep a second read
of the auxiliary gate entries is conservative even when those entries are
cached. The ticket itself does not require a third noise query.

The same polynomial as in the sampling theorem bounds both input size and
work for every physical noise rate. The separate quadratic bound in
`ReleaseLayout` uses feasibility of the requested accuracy.
-/
set_option autoImplicit false

namespace Paper.ReleaseEncoding
open Paper.ReleaseUniform Paper.CyclePrecision Paper.NewBranch
open Paper.AccuracyInput (Represents first_exists scan bump)
open Paper.CycleCircuit (edges)
open Paper.DepthGeometry (Cyclic)
open Paper.OracleInput (gateBits randomBits configure configure_spec header)
open Paper.RouteCostModel (Call Component digits full_charge gate_charge call_count)
open Paper.UniformAccuracy (FullTape blend)

variable {σ : ℕ → Fin 4} {L d M K A k T j q : ℕ} {b : ℕ → Bool} {ε R B : ℝ}

private theorem scan_floor (h : ∃ i, b i = true) (n i : ℕ) (hi : i ≤ Nat.find h)
    (he : i + n = Nat.find h) : n+1 ≤ (scan b h i hi).2 := by
  induction n generalizing i with
  | zero =>
    have ht : b i = true := by
      rw [show i = Nat.find h by omega]
      exact Nat.find_spec h
    rw [scan, dif_pos ht]
    dsimp only
    omega
  | succ n ih =>
    have ht := Nat.find_min h (m := i) (by omega)
    have hh : (bump i).1 + n = Nat.find h := by
      rw [(AccuracyInput.bump_spec i).1]
      omega
    have hh' := ih (bump i).1 (by omega) hh
    rw [scan, dif_neg ht]
    dsimp only
    omega

private theorem cells_floor (k : ℕ) (h : ∃ i, b i = true) :
    cells k h ≤ (plan k b h).testCost + (plan k b h).scanCost := by
  have hs := scan_floor h (Nat.find h) 0 (Nat.zero_le _) (Nat.zero_add _)
  simp only [cells,plan,AccuracyInput.read,NewMain.prefix_cost]
  omega

private theorem coded_fees (T j K : ℕ) (y : Codes σ L d M) (s : Tape L M) :
    ReleaseEncoding.length σ L d M + randomBits (L*L) M ≤
      (NewBranch.sample K M (pack T j M (integers y)) s).2 := by
  let o := table (pack T j M (integers y))
  have hm : ReleaseEncoding.length σ L d M ≤ ∑ i : Call σ L d, (RouteCostModel.read o M i).2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    change digits M i + 1 + 3 ≤ (RouteCostModel.read o M i).2
    have h : RouteCostModel.reply o M i = pack T j M (integers y) i := by
      cases i <;> rfl
    rw [RouteCostModel.read,h]
    simp only [Reply.read,pack,word]
    omega
  rw [full_charge o K M] at hm
  have hr : randomBits (L*L) M = 2*(o.control K M).1.n*(o.control K M).1.b := by
    rw [Service.header_eq]
    rfl
  change _ ≤ (OperationalCost.run o K M none s).2
  rw [hr]
  simp only [OperationalCost.run,OperationalCost.core,OperationalCost.load_eq]
  omega

private theorem ticket_fees (K A : ℕ) (o : Service σ L d) (s : Tape L M) :
    randomBits (L*L) M ≤ (NewSquareTicket.run o K M A s).2 := by
  have hr : randomBits (L*L) M = 2*(configure L d K M).1.n*(configure L d K M).1.b := by
    rw [(configure_spec _ _ _ _).1]
    rfl
  rw [hr]
  simp only [NewSquareTicket.run]
  omega

/-- The lower bound uses no approximation, schedule or rate assumption.
It also applies to pre-encoded words when T = 0. -/
theorem all_bits (T j K A k : ℕ) (h : ∃ i, b i = true)
    (y : Tables σ L d (plan k b h).M) (s : FullTape L (plan k b h).M) :
    count σ L d (cells k h) (plan k b h).M ≤ (ReleaseEncoding.sample T j K A (plan k b h) y s).2 := by
  have hu := cells_floor k h
  have hv := coded_fees T j K y.1 s.1
  have hw := coded_fees T j K y.2 s.2.2.1
  have hx := ticket_fees K A (table (pack T j 4 (integers y.2))) s.2.2.2
  simp only [NewBranch.sample] at hv hw
  simp only [count,tapeBits,ReleaseEncoding.sample,ReleaseEncoding.load,
    ReleaseUniform.run,blend,NewBranch.sample]
  omega

/-- Additional scalar tariff of the auxiliary ticket sweep at M = 4. -/
def auxiliaryBill (T j : ℕ) (σ : ℕ → Fin 4) (L d : ℕ) : ℕ :=
  32 * (edges σ L d).length * (T * (L*L + (gateBits L d 4 + 2) + 1)^j)

private theorem ticket_tariff (T j K A : ℕ) (v : Words σ L d) (s : Tape L 4) :
    let a := table (pack T j 4 v)
    let b := table (pack 0 0 4 v)
    let t := NewSquareTicket.run b K 4 A s
    NewSquareTicket.run a K 4 A s = (t.1, auxiliaryBill T j σ L d + t.2) := by
  intro a b t
  let q := (configure L d K 4).1
  have he : a.gates q.r q.gateRequest = b.gates q.r q.gateRequest := rfl
  have hb : a.gateTime q.r q.gateRequest =
      auxiliaryBill T j σ L d + b.gateTime q.r q.gateRequest := by
    have h : q = header L d K 4 := (configure_spec _ _ _ _).1
    rw [h]
    change a.gateTime (gateBits L d 4) (gateBits L d 4 + 2) =
      _ + b.gateTime (gateBits L d 4) (gateBits L d 4 + 2)
    rw [← gate_charge a 4, ← gate_charge b 4]
    have eq (i : Component σ L d) :
        (RouteCostModel.read a 4 (some i)).2 = T*(L*L+(gateBits L d 4+2)+1)^j +
          (RouteCostModel.read b 4 (some i)).2 := word_charge T j 4 v (some i)
    simp only [eq, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      (call_count σ L d).1,auxiliaryBill]
  unfold q at he hb
  simp only [t,NewSquareTicket.run,OperationalCost.core,OperationalCost.load_eq,he,hb,
    Prod.mk.injEq,true_and]
  omega

/-- The output on each tape is independent of the billing parameters.
There are two complete calls to the tables and one extra pass over the
gate entries in the second table. -/
theorem tariff (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    let b := ReleaseEncoding.sample 0 0 K A p y s
    let bill := queryBill T j p.M σ L d + queryBill T j 4 σ L d + auxiliaryBill T j σ L d
    ReleaseEncoding.sample T j K A p y s = (b.1,bill+b.2) := by
  have hg := same_sample T j K 4 (integers y.2) s.2.2.1
  unfold NewBranch.sample at hg
  simp only [ReleaseEncoding.sample,ReleaseEncoding.load,ReleaseUniform.run,blend,
    same_sample T j,hg,ticket_tariff T j,Prod.mk.injEq,true_and]
  omega

/-- No noise floor is needed. The prefix here is the same finite input
used by the sampling theorem. The size bound is independent of the data,
and the charge bound applies to every valid input and every tape. -/
theorem Sampling.charges (H : Sampling d K A k R T j B q)
    (he : 0 < ε) (hu : ε ≤ 1) (hb : Represents b ε) :
    let h := first_exists hb he
    let m := cells k h
    let w := fun i : Fin m => b i.val
    ∃ hw : ∃ i, pad w i = true,
    let p := prepare k w hw
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
    let n := L*L
    (count σ L d m p.M : ℝ) ≤ B*(↑n/ε)^q ∧
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      ∀ (X : Ensemble σ L d) (y : Tables σ L d p.M), Sound X γ y →
        ∀ s : FullTape L p.M, ((sample T j K A p y s).2 : ℝ) ≤ B*(↑n/ε)^q := by
  intro h m w
  obtain ⟨hw,Hw⟩ := (H ε he hu).2 b hb
  obtain ⟨_,_,hp⟩ := finite_control k he hb
  refine ⟨hw,?_⟩
  intro p σ hσ L hL n
  refine ⟨?_,fun γ h₀ h₁ => (Hw hσ L hL γ h₀ h₁).2.2.1⟩
  have hbits : ∀ y : Tables σ L d p.M, ∀ s : FullTape L p.M,
      count σ L d m p.M ≤ (sample T j K A p y s).2 := by
    unfold p
    rw [hp]
    exact all_bits T j K A k h
  -- Choose any valid table and tape to bound a size independent of their contents.
  obtain ⟨_,⟨z,_,hz⟩,ht,_⟩ := Hw hσ L hL 0 le_rfl zero_le_one
  let s : FullTape L p.M := Classical.arbitrary _
  exact (Nat.cast_le.mpr (hbits (z 1) s)).trans (ht 1 _ (hz 1) s)

end Paper.ReleaseEncoding
