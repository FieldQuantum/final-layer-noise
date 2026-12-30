import Paper.EffectService

/-!
# Shared binary tables for a product-effect service

Materialize the integer inputs before any gate rotation. After constructing
the rotated circuit and the label intervals, discard the input arrays.
The resulting sampler state does not refer to the service or any exact
matrices. A batch of samples can share this state, with exactly the same
outputs as separate calls and no larger total bit charge.
-/

set_option autoImplicit false
namespace Paper.EffectSampler.Service
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.CycleCircuit
open Paper.CyclePrecision (Input)
open Paper.CycleEffectTable (MatrixCache gateInput gateCharge)
open Paper.EffectPrecision (Code)
open Paper.ReadoutSeeds (Seed Table)
open Paper.LabelWords (Label)
open Paper.TensorCost (digitsIn binaryLabels)
open Paper.DepthGeometry (Cyclic)

variable {σ : ℕ → Fin 4} {L d b T j n : ℕ}
  {o : Service σ L d} {U : Gates σ L d} {M : Site L → QubitChannel}

def gateArray (o : Service σ L d) (r p : ℕ) : MatrixCache σ L d :=
  _root_.Vector.ofFn fun k => _root_.Vector.ofFn fun i : Fin 4 =>
    _root_.Vector.ofFn fun j : Fin 4 =>
      let a := finProdFinEquiv.symm i
      let c := finProdFinEquiv.symm j
      let x := (o.entry k a c false p).read (r+1)
      let y := (o.entry k a c true p).read (r+1)
      ((x.1,y.1),x.2+y.2)

theorem gateArray_spec (o : Service σ L d) (r p : ℕ) :
    gateInput (o.gateArray r p) = o.gates r p ∧
    gateCharge (o.gateArray r p) = o.gateTime r p := by
  constructor
  · funext k a c
    simp [gateInput,CycleEffectTable.entry,gateArray,gates]
  · simp only [gateCharge,CycleEffectTable.entry,gateArray,gateTime,Fintype.sum_prod_type,
      Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

abbrev CodeArray (L : ℕ) := _root_.Vector (Code × ℕ) (L*L)

def codeArray (o : Service σ L d) (b p : ℕ) : CodeArray L :=
  _root_.Vector.ofFn fun j => (o.readout (Sampler.rowMajor L j) p).read b

def lookup (v : CodeArray L) (i : Site L) := v[((Sampler.rowMajor L).symm i).val]

def load (o : Service σ L d) (q : Params) : ((Site L → Code) × Input σ L d) × ℕ :=
  let g := o.gateArray q.gateRound q.gateRequest
  let h := o.codeArray q.b q.effectRequest
  ((fun i => (lookup h i).1,gateInput g),gateCharge g + ∑ i, (lookup h i).2)

theorem load_spec (o : Service σ L d) (q : Params) :
    o.load q = ((o.codes q.b q.effectRequest,o.gates q.gateRound q.gateRequest),
      o.gateTime q.gateRound q.gateRequest + o.effectTime q.b q.effectRequest) := by
  simp [load,lookup,codeArray,(o.gateArray_spec _ _).1,(o.gateArray_spec _ _).2,effectTime]
  rfl

abbrev Payload (L : ℕ) :=
  (Site L → Code) ⊕ (Table L × (Site L → Label → ℕ))

def compile (q : Params) (H : Site L → Code) (z : Input σ L d) : Payload L × ℕ :=
  if q.single then (.inl H,0)
  else
    let t := CycleEffectTable.machine q.b q.r H z
    (.inr t.1,t.2)

def resume (d : ℕ) (q : Params) (t : Payload L) (s : Seed L b) : (Site L → Bool) × ℕ :=
  match t with
  | .inl H => one q.b H s
  | .inr p =>
    let y := binaryLabels (digitsIn L d q.r b) p.1 q.history p.2 s
    (y.1,y.2+2*(L*L)*b)

theorem compile_spec (q : Params) (H : Site L → Code) (z : Input σ L d) (s : Seed L b)
    (hb : q.b = b) :
    let t := compile q H z
    let x := resume d q t.1 s
    (x.1,t.2+x.2) = if q.single then one q.b H s
      else EffectTableSampler.sample q.r q.history H z s := by
  subst b
  by_cases h : q.single = true
  · simp only [compile,h,ite_true,resume,zero_add]
  · simp only [compile,if_neg h,resume,EffectTableSampler.sample,add_assoc]

def prepare (o : Service σ L d) (K m : ℕ) : (Params × Payload L) × ℕ :=
  let c := control L d K m
  let z := o.load c.1
  let t := compile c.1 z.1.1 z.1.2
  ((c.1,t.1),c.2 + z.2 + t.2)

def cached (o : Service σ L d) (K m : ℕ) (s : Tape L m) : (Site L → Bool) × ℕ :=
  let p := o.prepare K m
  let y := resume d p.1.1 p.1.2 s
  (y.1,p.2+y.2)

theorem cached_eq (o : Service σ L d) (K m : ℕ) (s : Tape L m) :
    o.cached K m s = (o.draw K m s,o.time K m s) := by
  let q := (control L d K m).1
  have hb : q.b = OracleInput.bits (L*L) (512*m) := by rw [show q = _ from control_eq _ _ _ _]; rfl
  have he := compile_spec q (o.codes q.b q.effectRequest) (o.gates q.gateRound q.gateRequest) s hb
  change _ = o.invoke K m s at he
  simp only [cached,prepare,load_spec,draw,time,← he,q,add_assoc]

theorem cached_law (o : Service σ L d) (K m : ℕ) :
    LabelWords.empirical (fun s : Tape L m => (o.cached K m s).1) = o.distribution K m := by
  simp only [cached_eq,distribution]

/-- Reuse the processed table across an arbitrary number of tapes. -/
def batch (o : Service σ L d) (K m : ℕ) (s : Fin n → Tape L m) :
    (Fin n → Site L → Bool) × ℕ :=
  let p := o.prepare K m
  let v := _root_.Vector.ofFn fun i => resume d p.1.1 p.1.2 (s i)
  (fun i => v[i.val].1,p.2 + ∑ i : Fin n, v[i.val].2)

theorem batch_eq (o : Service σ L d) (K m : ℕ) (s : Fin n → Tape L m) :
    (o.batch K m s).1 = fun i => o.draw K m (s i) := by
  funext i
  simp only [batch,Vector.getElem_ofFn]
  simpa only [cached] using congrArg Prod.fst (o.cached_eq K m (s i))

theorem batch_charge (o : Service σ L d) (K m : ℕ) (s : Fin n → Tape L m) (hn : 1 ≤ n) :
    (o.batch K m s).2 ≤ ∑ i, o.time K m (s i) := by
  have he (i : Fin n) : o.time K m (s i) = (o.cached K m (s i)).2 :=
    (congrArg Prod.snd (o.cached_eq K m (s i))).symm
  simp only [he,cached,batch,Vector.getElem_ofFn,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hn) _

theorem Model.batch_cost (h : o.Model U M T j) (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d)
    (K m : ℕ) (s : Fin n → Tape L m) (hn : 1 ≤ n) :
    (o.batch K m s).2 ≤ n * budget d K (allowance d T j (L*L) m) (L*L) m := by
  apply (o.batch_charge K m s hn).trans
  exact (sum_le_sum (s := univ) fun i _ => h.time_le hσ hL hd K m (s i)).trans_eq (by simp)

end Paper.EffectSampler.Service
