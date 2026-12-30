import Paper.EffectCost
import Paper.CyclePrecisionServices

/-!
# Access to gate entries and arbitrary local binary effects

Each component is a self-delimiting dyadic response. Only the returned
field lengths and words affect subsequent operations. The service charges
are used for the time analysis, independently of the executable sampler.
-/

set_option autoImplicit false
namespace Paper.EffectSampler
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision Paper.CycleCircuit
open Paper.CyclePrecision (Reply Raw Input)
open Paper.OracleInput (bits gateBits adapt adaptCost adapt_spec EncodedCode replyBudget)

variable {σ : ℕ → Fin 4} {L d K m A B p T j : ℕ}
  {U : Gates σ L d} {M : Site L → QubitChannel}
  {z : Raw σ L d} {a : Effects L}

/-- The same transcript gives the same bits for every legal choice of a
common input width, including the single-site branch. -/
theorem program_eq_of_encoded (ha : ∀ k, EncodedCode A (z k))
    (hb : ∀ k, EncodedCode B (z k)) (hc : ∀ i, RawEffect.Encodes A (a i))
    (hd : ∀ i, RawEffect.Encodes B (a i)) (K m : ℕ) (s : Tape L m) :
    (program A K m z a s).1 = (program B K m z a s).1 := by
  by_cases h : L = 1
  · subst L
    change (EffectOne.machine A _ a s).1 = (EffectOne.machine B _ a s).1
    simp only [EffectOne.machine,
      (adapt_spec (hc (0,0)).1 _).1,(adapt_spec (hd (0,0)).1 _).1]
  have eg : gateData A m z = gateData B m z := by
    funext k
    exact ((ha k).gateReply_eq _).trans ((hb k).gateReply_eq _).symm
  have ee : measurements A m a = measurements B m a := by
    funext i
    exact (RawEffect.read_spec (hc i) _).1.trans (RawEffect.read_spec (hd i) _).1.symm
  simp only [program,dif_neg h,assembly,eg,ee]

theorem law_eq_of_encoded (ha : ∀ k, EncodedCode A (z k))
    (hb : ∀ k, EncodedCode B (z k)) (hc : ∀ i, RawEffect.Encodes A (a i))
    (hd : ∀ i, RawEffect.Encodes B (a i)) (K m : ℕ) :
    law A K m z a = law B K m z a := by
  unfold law
  rw [funext (program_eq_of_encoded ha hb hc hd K m)]

/-- A batch of four component queries, with separate charges. -/
structure SiteReply where
  tl : Reply
  br : Reply
  re : Reply
  im : Reply

namespace SiteReply

def data (x : SiteReply) : RawEffect := ⟨x.tl.data,x.br.data,x.re.data,x.im.data⟩

structure Certified (x : SiteReply) (p B : ℕ) (N : QubitChannel) : Prop where
  tl : x.tl.Certified p B (effect0 N 0 0).re
  br : x.br.Certified p B (effect0 N 1 1).re
  re : x.re.Certified p B (effect0 N 0 1).re
  im : x.im.Certified p B (effect0 N 0 1).im

variable {x : SiteReply} {N : QubitChannel}

theorem Certified.within (h : x.Certified p B N) (hA : B ≤ A) :
    x.Certified p A N :=
  ⟨h.tl.within hA,h.br.within hA,h.re.within hA,h.im.within hA⟩

theorem Certified.answers (h : x.Certified p B N) : RawEffect.Answers p N x.data :=
  ⟨h.tl.valid,h.br.valid,h.re.valid,h.im.valid⟩

theorem Certified.sizes (h : x.Certified p B N) : RawEffect.Encodes B x.data :=
  ⟨h.tl.lengths,h.br.lengths,h.re.lengths,h.im.lengths⟩

def read (x : SiteReply) (b : ℕ) : Code × ℕ :=
  let a := x.tl.read b
  let c := x.br.read b
  let r := x.re.read b
  let y := x.im.read b
  (⟨a.1,c.1,r.1,y.1⟩,a.2+c.2+r.2+y.2)

theorem Certified.read_spec (h : x.Certified p B N) (b : ℕ) :
    (x.read b).1 = (RawEffect.read B b x.data).1 ∧
    (x.read b).2 ≤ RawEffect.budget B b := by
  obtain ⟨ea,ca⟩ := h.tl.read_spec b
  obtain ⟨ec,cc⟩ := h.br.read_spec b
  obtain ⟨er,cr⟩ := h.re.read_spec b
  obtain ⟨ey,cy⟩ := h.im.read_spec b
  simp only [read,RawEffect.read,RawEffect.budget,data,ea,ec,er,ey,true_and]
  omega

end SiteReply

structure Service (σ : ℕ → Fin 4) (L d : ℕ) where
  entry : Index σ L d → EdgeSpace → EdgeSpace → Bool → ℕ → Reply
  readout : Site L → ℕ → SiteReply

structure Service.Model (o : Service σ L d) (U : Gates σ L d) (M : Site L → QubitChannel)
    (T j : ℕ) : Prop where
  re : ∀ k a b p, (o.entry k a b false p).Certified p
    (T*(L*L+p+1)^j) ((U k).val a b).re
  im : ∀ k a b p, (o.entry k a b true p).Certified p
    (T*(L*L+p+1)^j) ((U k).val a b).im
  effect : ∀ i p, (o.readout i p).Certified p (T*(L*L+p+1)^j) (M i)

namespace Service
variable {o : Service σ L d}

def transcript (o : Service σ L d) (m : ℕ) : Raw σ L d :=
  let p := gateBits L d (512*m)+10+2
  fun k a b => ((o.entry k a b false p).data,(o.entry k a b true p).data)

def effects (o : Service σ L d) (m : ℕ) : Effects L :=
  fun i => (o.readout i (bits (L*L) (512*m)+1)).data

theorem Model.re_bound (h : o.Model U M T j) (m : ℕ) (k : Index σ L d) (a b : EdgeSpace) :
    let p := gateBits L d (512*m)+10+2
    (o.entry k a b false p).Certified p (allowance d T j (L*L) m) ((U k).val a b).re :=
  h.re k a b _

theorem Model.im_bound (h : o.Model U M T j) (m : ℕ) (k : Index σ L d) (a b : EdgeSpace) :
    let p := gateBits L d (512*m)+10+2
    (o.entry k a b true p).Certified p (allowance d T j (L*L) m) ((U k).val a b).im :=
  h.im k a b _

theorem Model.effect_bound (h : o.Model U M T j) (m : ℕ) (i : Site L) :
    let p := bits (L*L) (512*m)+1
    (o.readout i p).Certified p (allowance d T j (L*L) m) (M i) :=
  (h.effect i _).within (allowance_mono (effect_request d (L*L) m))

theorem Model.supplied (h : o.Model U M T j) (m : ℕ) :
    Supplied U M (allowance d T j (L*L) m) m (o.transcript m) (o.effects m) :=
  ⟨fun k a b => ⟨(h.re_bound m k a b).valid,(h.im_bound m k a b).valid⟩,
   fun k a b => ⟨(h.re_bound m k a b).lengths,(h.im_bound m k a b).lengths⟩,
   fun i => (h.effect_bound m i).answers,fun i => (h.effect_bound m i).sizes⟩

def gates (o : Service σ L d) (r p : ℕ) : Input σ L d := fun k a b =>
  let re := (o.entry k a b false p).read (r+1)
  let im := (o.entry k a b true p).read (r+1)
  (re.1,im.1)

def gateTime (o : Service σ L d) (r p : ℕ) : ℕ :=
  ∑ i : Index σ L d × EdgeSpace × EdgeSpace,
    (((o.entry i.1 i.2.1 i.2.2 false p).read (r+1)).2 +
     ((o.entry i.1 i.2.1 i.2.2 true p).read (r+1)).2)

def codes (o : Service σ L d) (b p : ℕ) : Site L → Code :=
  fun i => ((o.readout i p).read b).1

def effectTime (o : Service σ L d) (b p : ℕ) : ℕ :=
  ∑ i, ((o.readout i p).read b).2

theorem Model.gates_eq (h : o.Model U M T j) (m : ℕ) :
    let r := gateBits L d (512*m)+10
    o.gates r (r+2) = gateData (allowance d T j (L*L) m) m (o.transcript m) := by
  intro r
  funext k a b
  simp only [gates,gateData,OracleInput.gateReply,transcript,r,
    ((h.re_bound m k a b).read_spec (gateBits L d (512*m)+10+1)).1,
    ((h.im_bound m k a b).read_spec (gateBits L d (512*m)+10+1)).1]

theorem Model.gateTime_le (h : o.Model U M T j) (m : ℕ) :
    let r := gateBits L d (512*m)+10
    o.gateTime r (r+2) ≤ replyBudget (allowance d T j (L*L) m) r d (L*L) := by
  intro r
  unfold gateTime replyBudget
  apply (sum_le_sum (s := univ) fun i _ => Nat.add_le_add
    ((h.re_bound m i.1 i.2.1 i.2.2).read_spec (r+1)).2
    ((h.im_bound m i.1 i.2.1 i.2.2).read_spec (r+1)).2).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (CyclePrecision.input_count σ L d)

theorem Model.codes_eq (h : o.Model U M T j) (m : ℕ) :
    let b := bits (L*L) (512*m)
    o.codes b (b+1) = measurements (allowance d T j (L*L) m) m (o.effects m) := by
  intro b
  funext i
  exact ((h.effect_bound m i).read_spec b).1

theorem Model.effectTime_le (h : o.Model U M T j) (m : ℕ) :
    let b := bits (L*L) (512*m)
    o.effectTime b (b+1) ≤ L*L*RawEffect.budget (allowance d T j (L*L) m) b := by
  intro b
  unfold effectTime
  apply (sum_le_sum (s := univ) fun i _ => ((h.effect_bound m i).read_spec b).2).trans_eq
  simp [Site]

end Service
end Paper.EffectSampler
