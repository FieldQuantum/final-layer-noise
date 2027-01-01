import Paper.EffectServiceDepolarizingReply
import Paper.EffectServiceResult

/-!
# Gate, basis and rate service for product-basis depolarizing sampling

The component oracle for effects is implemented here. There is no
separate assumption of efficient access to rotated effects. Neither the
adapter nor the sampler takes an upper bound for service times.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.CycleCircuit Paper.CycleColumns
open Paper.CyclePrecision (Reply Raw)
open Paper.OracleInput (Dyad bits gateBits)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (Tape)

structure Access (σ : ℕ → Fin 4) (L d : ℕ) where
  circuit : CyclePrecision.Service σ L d
  basis : Site L → BasisService

namespace Access
variable {σ : ℕ → Fin 4} {L d T j B q : ℕ} {γ : ℝ} {V : Site L → Gate Qubit}
  {U : Gates σ L d} {o : Access σ L d}

structure Model (o : Access σ L d) (U : Gates σ L d) (γ : ℝ)
    (V : Site L → Gate Qubit) (T j : ℕ) : Prop where
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  circuit : o.circuit.Model U γ T j
  re : ∀ i x p, (o.basis i x false p).Certified p (T*(L*L+p+1)^j) ((V i).val 0 x).re
  im : ∀ i x p, (o.basis i x true p).Certified p (T*(L*L+p+1)^j) ((V i).val 0 x).im

def adapter (o : Access σ L d) : EffectSampler.Service σ L d :=
  ⟨o.circuit.entry,fun i k => serve k o.circuit.rate (o.basis i)⟩

def draw (o : Access σ L d) (K m : ℕ) (s : Tape L m) : Site L → Bool :=
  o.adapter.draw K m s

def time (o : Access σ L d) (K m : ℕ) (s : Tape L m) : ℕ :=
  o.adapter.time K m s

noncomputable def distribution (o : Access σ L d) (K m : ℕ) : EffectSampler.Samples L :=
  o.adapter.distribution K m

def rateData (o : Access σ L d) (m : ℕ) : Dyad :=
  (o.circuit.rate (request (precision (L*L) m))).data

def basisData (o : Access σ L d) (m : ℕ) (i : Site L) : RawBasis :=
  words (o.basis i) (request (precision (L*L) m))

def effects (o : Access σ L d) (m : ℕ) : EffectSampler.Effects L :=
  fun i => data (precision (L*L) m) (o.rateData m) (o.basisData m i)

def overhead (T j n k : ℕ) : ℕ :=
  T*(n+k+1)^j + siteBudget (T*(n+request k+1)^j) k

theorem overhead_polynomial (T j : ℕ) : PolynomialIn (overhead T j) := by
  open PolynomialIn in
  exact ((const T).mul (((sites.add accuracy).add (const 1)).pow j)).add
    (siteBudget_polynomial
      ((const T).mul (((sites.add (request_polynomial accuracy)).add (const 1)).pow j)) accuracy)

theorem Model.for_service (h : o.Model U γ V T j)
    (hb : ∀ n k, overhead T j n k ≤ B*(n+k+1)^q) :
    o.adapter.Model U (fun i => rotateChannel (depolarizingChannel γ h.nonneg h.le_one) (V i))
      B q := by
  constructor
  · intro k a b p
    exact (h.circuit.re k a b p).within ((Nat.le_add_right _ _).trans (hb _ _))
  · intro k a b p
    exact (h.circuit.im k a b p).within ((Nat.le_add_right _ _).trans (hb _ _))
  · intro i k
    exact (serve_spec h.nonneg h.le_one (h.circuit.noise (request k))
      (fun x => h.re i x _) (fun x => h.im i x _)).2.within
      ((Nat.le_add_left _ _).trans (hb _ _))

theorem Model.effects_eq (h : o.Model U γ V T j) (m : ℕ) :
    o.adapter.effects m = o.effects m := by
  funext i
  exact (serve_spec h.nonneg h.le_one (h.circuit.noise (request (precision (L*L) m)))
    (fun x => h.re i x _) (fun x => h.im i x _)).1

theorem Model.supplied (h : o.Model U γ V T j) (m : ℕ) :
    Supplied U γ V (EffectSampler.allowance d T j (L*L) m) m (o.adapter.transcript m)
      (o.rateData m) (o.basisData m) := by
  let p := request (precision (L*L) m)
  have hp : T*(L*L+p+1)^j ≤ EffectSampler.allowance d T j (L*L) m :=
    EffectSampler.allowance_mono (request_le_gate L d m)
  exact ⟨h.nonneg,h.le_one,
    fun k x y => ⟨(h.circuit.re k x y _).valid,(h.circuit.im k x y _).valid⟩,
    fun k x y => ⟨(h.circuit.re k x y _).lengths,(h.circuit.im k x y _).lengths⟩,
    (h.circuit.noise p).valid,fun i x => ⟨(h.re i x p).valid,(h.im i x p).valid⟩,
    ((h.circuit.noise p).within hp).lengths,fun i x =>
      ⟨((h.re i x p).within hp).lengths,((h.im i x p).within hp).lengths⟩⟩

theorem Model.table_eq (h : o.Model U γ V T j) (m : ℕ) :
    o.adapter.effects m = (table (EffectSampler.allowance d T j (L*L) m)
      (precision (L*L) m) (o.rateData m) (o.basisData m)).1 := by
  rw [h.effects_eq m]
  have hs := h.supplied m
  funext i
  simpa [effects,table,cache,lookup] using
    (read_eq h.nonneg h.le_one hs.rate (hs.basis i) hs.rate_size (hs.basis_size i)).1.symm

/-- Seedwise equality with the program using a padded raw input table. -/
theorem Model.draw_eq (h : o.Model U γ V T j) (K m : ℕ) (s : Tape L m) :
    o.draw K m s = (program (EffectSampler.allowance d T j (L*L) m) K m
      (o.adapter.transcript m) (o.rateData m) (o.basisData m) s).1 := by
  obtain ⟨B,q,hb⟩ := overhead_polynomial T j
  have hs := (h.supplied m).supplied
  rw [program_eq,← h.table_eq m]
  exact (h.for_service hb).draw_eq_of_encoded K m hs.words
    (by rw [h.table_eq m]; exact hs.sizes) s

theorem Model.distribution_eq (h : o.Model U γ V T j) (K m : ℕ) :
    o.distribution K m = LabelWords.empirical (fun s : Tape L m =>
      (program (EffectSampler.allowance d T j (L*L) m) K m
        (o.adapter.transcript m) (o.rateData m) (o.basisData m) s).1) := by
  rw [← funext (h.draw_eq K m)]
  rfl

theorem polynomial (d K T j : ℕ) (hd : 4 ≤ d) :
    ∃ C e : ℕ, ∀ (σ : ℕ → Fin 4), Cyclic σ → ∀ (L m : ℕ), 1 ≤ L →
      ∀ (U : Gates σ L d) (γ : ℝ) (V : Site L → Gate Qubit) (o : Access σ L d),
      o.Model U γ V T j → ∀ s : Tape L m, o.time K m s ≤ C*(L*L+m+1)^e := by
  obtain ⟨B,q,hb⟩ := overhead_polynomial T j
  obtain ⟨C,e,hc⟩ := EffectSampler.Service.polynomial d K B q hd
  exact ⟨C,e,fun σ hσ L m hL U _ _ o h s => hc σ hσ L m hL U _ o.adapter
    (h.for_service hb) s⟩

end Access
end Paper.EffectTableDepolarizing
