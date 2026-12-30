import Paper.OracleInputSetup
import Paper.CyclePrecisionResult

/-!
# Dyadic access with self-delimiting answers

Each elementary query returns a signed binary dyadic, a bound on the
lengths of its two fields, and a time charge. The field length can be
read from the framing of a sequential answer. Only that length and the
dyadic affect the sampler. The time charge and the polynomial bounding
it are used solely in the proof.

The entry service takes a gate occurrence, two basis indices, a component
selector (true for imaginary part), and the requested number of digits.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset FinalLayer Paper.Circuit Paper.GatePrecision Paper.OracleInput
open Paper.CycleCircuit Paper.CycleColumns Paper.TensorCost

structure Reply where
  data : Dyad
  digits : ℕ
  charge : ℕ

structure Reply.Certified (x : Reply) (p B : ℕ) (y : ℝ) : Prop where
  valid : Valid p y x.data
  encoded : Encoded x.digits x.data
  written : x.digits ≤ x.charge
  time : x.charge ≤ B

variable {σ : ℕ → Fin 4} {L d K M A B p r T j : ℕ} {x : Reply} {y γ : ℝ}

theorem Reply.Certified.within (h : x.Certified p B y) (hb : B ≤ A) :
    x.Certified p A y := ⟨h.valid,h.encoded,h.written,h.time.trans hb⟩

theorem Reply.Certified.lengths (h : x.Certified p B y) : Encoded B x.data := by
  have hpow := Nat.pow_le_pow_right (show 0 < 2 by decide) (h.written.trans h.time)
  exact ⟨h.encoded.1.trans_le hpow,h.encoded.2.trans_le hpow⟩

/-- Use the actual returned field length. -/
def Reply.read (x : Reply) (r : ℕ) : ℤ × ℕ :=
  let t := adapt x.digits r x.data
  (t.1,x.charge+t.2)

theorem Reply.Certified.read_spec (h : x.Certified p B y) (r : ℕ) :
    (x.read r).1 = (adapt B r x.data).1 ∧ (x.read r).2 ≤ B+adaptCost B r := by
  have hh : adaptCost x.digits r ≤ adaptCost B r := by
    unfold adaptCost adaptWidth
    have := h.written.trans h.time
    gcongr
  simp only [Reply.read]
  exact ⟨(adapt_spec h.encoded r).1.trans (adapt_spec h.lengths r).1.symm,
    Nat.add_le_add h.time ((adapt_spec h.encoded r).2.trans hh)⟩

structure Service (σ : ℕ → Fin 4) (L d : ℕ) where
  entry : Index σ L d → EdgeSpace → EdgeSpace → Bool → ℕ → Reply
  rate : ℕ → Reply

/-- The two component services may be implemented by a single complex
entry service. Its time bound is then charged twice. -/
structure Service.Model (o : Service σ L d) (U : Gates σ L d) (γ : ℝ) (T j : ℕ) : Prop where
  re : ∀ k a b p, (o.entry k a b false p).Certified p
    (T*((L*L)+p+1)^j) ((U k).val a b).re
  im : ∀ k a b p, (o.entry k a b true p).Certified p
    (T*((L*L)+p+1)^j) ((U k).val a b).im
  noise : ∀ p, (o.rate p).Certified p (T*((L*L)+p+1)^j) γ

namespace Service
variable {o : Service σ L d} {U : Gates σ L d}

/-- Transcript used to state the law. The executable path instead
adapts each entry as it places the corresponding code into the cache. -/
def transcript (o : Service σ L d) (M : ℕ) : Raw σ L d :=
  let p := gateBits L d M+2
  fun k a b => ((o.entry k a b false p).data,(o.entry k a b true p).data)

def scalar (o : Service σ L d) (M : ℕ) : Dyad := (o.rate (bits (L*L) M+1)).data

theorem Model.rate_bound (h : o.Model U γ T j) (M : ℕ) :
    (o.rate (bits (L*L) M+1)).Certified (bits (L*L) M+1) (allowance d T j (L*L) M) γ :=
  (h.noise _).within (allowance_le (noise_request d (L*L) M))

theorem Model.re_bound (h : o.Model U γ T j) (M : ℕ) (k : Index σ L d)
    (a b : EdgeSpace) :
    (o.entry k a b false (gateBits L d M+2)).Certified (gateBits L d M+2)
      (allowance d T j (L*L) M) ((U k).val a b).re :=
  h.re _ _ _ _

theorem Model.im_bound (h : o.Model U γ T j) (M : ℕ) (k : Index σ L d)
    (a b : EdgeSpace) :
    (o.entry k a b true (gateBits L d M+2)).Certified (gateBits L d M+2)
      (allowance d T j (L*L) M) ((U k).val a b).im :=
  h.im _ _ _ _

theorem Model.supplied (h : o.Model U γ T j) (M : ℕ) :
    Supplied U γ (allowance d T j (L*L) M) M (o.transcript M) (o.scalar M) :=
  ⟨fun k a b => ⟨(h.re_bound M k a b).valid, (h.im_bound M k a b).valid⟩,
   fun k a b => ⟨(h.re_bound M k a b).lengths, (h.im_bound M k a b).lengths⟩,
   (h.rate_bound M).valid,(h.rate_bound M).lengths⟩

def gates (o : Service σ L d) (r p : ℕ) : Input σ L d := fun k a b =>
  let re := (o.entry k a b false p).read (r+1)
  let im := (o.entry k a b true p).read (r+1)
  (re.1,im.1)

def gateTime (o : Service σ L d) (r p : ℕ) : ℕ :=
  ∑ i : Index σ L d × EdgeSpace × EdgeSpace,
    (((o.entry i.1 i.2.1 i.2.2 false p).read (r+1)).2 +
    ((o.entry i.1 i.2.1 i.2.2 true p).read (r+1)).2)

theorem Model.gates_eq (h : o.Model U γ T j) (M : ℕ) :
    let r := gateBits L d M
    o.gates r (r+2) = wire (allowance d T j (L*L) M) M (o.transcript M) := by
  intro r
  funext k a b
  simp only [gates,wire,gateReply,transcript,r,
    ((h.re_bound M k a b).read_spec (gateBits L d M+1)).1,
    ((h.im_bound M k a b).read_spec (gateBits L d M+1)).1]

theorem Model.gateTime_le (h : o.Model U γ T j) (M : ℕ) :
    let r := gateBits L d M
    o.gateTime r (r+2) ≤ replyBudget (allowance d T j (L*L) M) r d (L*L) := by
  intro r
  unfold gateTime replyBudget
  apply (sum_le_sum (s := univ) fun i _ => Nat.add_le_add
    ((h.re_bound M i.1 i.2.1 i.2.2).read_spec (r+1)).2
    ((h.im_bound M i.1 i.2.1 i.2.2).read_spec (r+1)).2).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (input_count σ L d)

end Service
end Paper.CyclePrecision
