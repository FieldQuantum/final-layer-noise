import Paper.EffectServiceInput
import Paper.EffectTableDepolarizingCost

/-!
# Self-delimiting effect replies for depolarization in a product basis

A site query computes all four entries from the rate and the real and
imaginary parts of the first row of the basis. Component replies may
have unrelated binary field lengths. The computed charge covers setup,
the five service calls, their conversions, the integer arithmetic, and
a copy of the result. It is safe to charge it separately per component.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.CyclePrecision (Reply)
open Paper.EffectSampler (SiteReply)
open Paper.EffectPrecision (Code RawEffect)
open Paper.OracleInput (Dyad quantize adaptCost adapt_spec)
open Paper.CycleColumns (PolynomialIn)

abbrev BasisService := Qubit → Bool → ℕ → Reply

def words (v : BasisService) (p : ℕ) : RawBasis :=
  fun i => ((v i false p).data,(v i true p).data)

structure Settings where
  b : ℕ
  ask : ℕ
  digits : ℕ

def settings (k : ℕ) : Settings × ℕ :=
  let w := k+8
  let b := TensorCost.Bit.add w k 4
  let p := TensorCost.Bit.add w b.1 1
  let t := TensorCost.Bit.add w b.1 2
  let u := TensorCost.Bit.shl w t.1 2
  let a := TensorCost.Bit.add w u.1 5
  (⟨b.1,p.1,a.1⟩,b.2+p.2+t.2+u.2+a.2+256*(w+1))

theorem settings_spec (k : ℕ) :
    (settings k).1 = ⟨k+4,request k,outputWidth k⟩ ∧
    (settings k).2 ≤ 1024*(k+10) := by
  let w := k+8
  have hw : (k+6)*4 < 2^w := by
    rw [show w = k+6+2 by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by decide : 0 < 4)
  obtain ⟨eb,cb⟩ := TensorCost.Bit.add_spec (show k < 2^w by omega) (show 4 < 2^w by omega)
  obtain ⟨ep,cp⟩ := TensorCost.Bit.add_spec (show k+4 < 2^w by omega) (show 1 < 2^w by omega)
  obtain ⟨et,ct⟩ := TensorCost.Bit.add_spec (show k+4 < 2^w by omega) (show 2 < 2^w by omega)
  obtain ⟨eu,cu⟩ := TensorCost.Bit.shl_spec (show k+6 < 2^w by omega) 2
  obtain ⟨ea,ca⟩ := TensorCost.Bit.add_spec hw (show 5 < 2^w by omega)
  rw [show (2:ℕ)^2 = 4 by decide] at eu
  rw [show k+4+2 = k+6 by omega] at et
  simp only [settings,show k+8 = w from rfl,eb,ep,et,eu,ea,outputWidth,request,
    show (k+6)*4+5 = 4*(k+6)+5 by omega,true_and]
  omega

def package (a : RawEffect) (w t : ℕ) : SiteReply :=
  ⟨⟨a.tl,w,t⟩,⟨a.br,w,t⟩,⟨a.re,w,t⟩,⟨a.im,w,t⟩⟩

theorem package_spec {a : RawEffect} {k w t B : ℕ} {N : QubitChannel}
    (hv : RawEffect.Answers k N a) (hw : RawEffect.Encodes w a) (ht : w ≤ t) (hb : t ≤ B) :
    (package a w t).Certified k B N :=
  ⟨⟨hv.1,hw.1,ht,hb⟩,⟨hv.2.1,hw.2.1,ht,hb⟩,⟨hv.2.2.1,hw.2.2.1,ht,hb⟩,
    ⟨hv.2.2.2,hw.2.2.2,ht,hb⟩⟩

def serve (k : ℕ) (q : ℕ → Reply) (v : BasisService) : SiteReply :=
  let t := settings k
  let p := t.1.ask
  let b := t.1.b
  let g := (q p).read b
  let x := (v 0 false p).read b
  let y := (v 0 true p).read b
  let z := (v 1 false p).read b
  let u := (v 1 true p).read b
  let a := assembleBits b g.1 x.1 y.1 z.1 u.1
  let c := t.2 + (g.2+x.2+y.2+z.2+u.2) + a.2 + 8*t.1.digits
  package a.1 t.1.digits c

def siteBudget (A k : ℕ) : ℕ := 1024*(k+10) + budget A k + 8*outputWidth k

private theorem adapts {x : Reply} {p k A : ℕ} {u : ℝ} (h : x.Certified p A u) :
    (x.read k).1 = quantize k x.data :=
  (h.read_spec k).1.trans (adapt_spec h.lengths k).1

private theorem fits {x : Reply} {k A : ℕ} {u : ℝ} (h : x.Certified (request k) A u)
    (hu : |u| ≤ 2) : (quantize (k+4) x.data).natAbs < 2^(k+4+2) :=
  Code.bound_word hu (OracleInput.Valid.quantized (p := k+4) h.valid)

private theorem package_budget {a : RawEffect} {k A t g x y z u c : ℕ} {N : QubitChannel}
    (hv : RawEffect.Answers k N a) (hw : RawEffect.Encodes (outputWidth k) a)
    (ht : t ≤ 1024*(k+10)) (hg : g ≤ A+adaptCost A (k+4))
    (hx : x ≤ A+adaptCost A (k+4)) (hy : y ≤ A+adaptCost A (k+4))
    (hz : z ≤ A+adaptCost A (k+4)) (hu : u ≤ A+adaptCost A (k+4))
    (hc : c ≤ 131072*(k+4+5)^2) :
    (package a (outputWidth k) (t+(g+x+y+z+u)+c+8*outputWidth k)).Certified k (siteBudget A k) N := by
  apply package_spec hv hw (by omega)
  rw [show k+4+5 = k+9 by omega] at hc
  unfold siteBudget budget
  omega

theorem serve_spec {k A : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {q : ℕ → Reply} {v : BasisService} {V : Gate Qubit}
    (hg : (q (request k)).Certified (request k) A γ)
    (hr : ∀ i, (v i false (request k)).Certified (request k) A (V.val 0 i).re)
    (hi : ∀ i, (v i true (request k)).Certified (request k) A (V.val 0 i).im) :
    (serve k q v).data = data k (q (request k)).data (words v (request k)) ∧
    (serve k q v).Certified k (siteBudget A k)
      (rotateChannel (depolarizingChannel γ h0 h1) V) := by
  have hn (i : Qubit) : ‖V.val 0 i‖ ≤ 2 :=
    (HaarMeasure.unitary_entry_norm_le_one V 0 i).trans (by norm_num)
  have ha : BasisAnswers (request k) V (words v (request k)) :=
    fun i => ⟨(hr i).valid,(hi i).valid⟩
  obtain ⟨e,hx,c⟩ := assembleBits_spec
    (fits hg (by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num)))
    (fits (hr 0) ((Complex.abs_re_le_norm _).trans (hn 0)))
    (fits (hi 0) ((Complex.abs_im_le_norm _).trans (hn 0)))
    (fits (hr 1) ((Complex.abs_re_le_norm _).trans (hn 1)))
    (fits (hi 1) ((Complex.abs_im_le_norm _).trans (hn 1)))
  obtain ⟨es,cs⟩ := settings_spec k
  simp only [serve,es,adapts hg,adapts (hr 0),adapts (hi 0),adapts (hr 1),adapts (hi 1),e]
  have hv := data_answers h0 h1 hg.valid ha
  have cg := (hg.read_spec (k+4)).2
  have cx := ((hr 0).read_spec (k+4)).2
  have cy := ((hi 0).read_spec (k+4)).2
  have cz := ((hr 1).read_spec (k+4)).2
  have cu := ((hi 1).read_spec (k+4)).2
  exact ⟨rfl,package_budget hv hx cs cg cx cy cz cu c⟩

theorem siteBudget_polynomial {f g : ℕ → ℕ → ℕ} (hf : PolynomialIn f) (hg : PolynomialIn g) :
    PolynomialIn (fun n k => siteBudget (f n k) (g n k)) := by
  open Paper.CycleColumns.PolynomialIn in
  exact (((const 1024).mul (hg.add (const 10))).add (budget_polynomial hf hg)).add
    ((const 8).mul (((const 4).mul (hg.add (const 6))).add (const 5)))

end Paper.EffectTableDepolarizing
