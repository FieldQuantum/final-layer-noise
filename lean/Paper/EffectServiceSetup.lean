import Paper.OracleInputSetup

/-!
# Binary computation of the product-effect query parameters

The extra nine accuracy bits come from a left shift of the input inverse
tolerance. The integer operation widths depend only on public parameters.
-/

set_option autoImplicit false
namespace Paper.EffectSampler.Service
open Paper.OracleInput Paper.TensorCost

structure Params where
  b : ℕ
  r : ℕ
  history : ℕ
  gateRound : ℕ
  gateRequest : ℕ
  effectRequest : ℕ
  single : Bool

def params (L d K m : ℕ) : Params :=
  let b := bits (L*L) (512*m)
  let r := gateBits L d (512*m)
  ⟨b,r,rows L K (512*m),r+10,r+10+2,b+1,decide (L = 1)⟩

def control (L d K m : ℕ) : Params × ℕ :=
  let a := Bit.shl (bootWidth L d K m) m 9
  let w := bootWidth L d K a.1
  let u := configure L d K a.1
  let g := Bit.add w u.1.r 10
  let p := Bit.add w g.1 2
  let l := Bit.le w L 1
  let h := Bit.le w 1 L
  (⟨u.1.b,u.1.r,u.1.history,g.1,p.1,u.1.noiseRequest,l.1 && h.1⟩,
   a.2+u.2+g.2+p.2+l.2+h.2+opCost w)

theorem control_tight (L d K m : ℕ) :
    (control L d K m).1 = params L d K m ∧
    (control L d K m).2 ≤ 64*opCost (bootWidth L d K (512*m)) := by
  let w := bootWidth L d K (512*m)
  obtain ⟨ea,ca⟩ := Bit.shl_spec (boot_fits L d K m).inverse 9
  rw [show (2:ℕ)^9 = 512 by decide,Nat.mul_comm m] at ea
  obtain ⟨eu,cu⟩ := configure_spec L d K (512*m)
  have f := boot_fits L d K (512*m)
  have hr : gateBits L d (512*m) + 12 < 2^w := f.request
  have hl : 16 < 2^w := f.literal
  obtain ⟨eg,cg⟩ := Bit.add_spec (show gateBits L d (512*m) < 2^w by omega)
    (show 10 < 2^w by omega)
  obtain ⟨ep,cp⟩ := Bit.add_spec (show gateBits L d (512*m)+10 < 2^w by omega)
    (show 2 < 2^w by omega)
  obtain ⟨el,cl⟩ := Bit.le_spec (show L < 2^w from f.side) (show 1 < 2^w by omega)
  obtain ⟨eh,ch⟩ := Bit.le_spec (show 1 < 2^w by omega) f.side
  have hs : (decide (L ≤ 1) && decide (1 ≤ L)) = decide (L = 1) := by
    rcases lt_trichotomy L 1 with h|h|h
    · simp [not_le.mpr h,h.ne]
    · simp [h]
    · simp [not_le.mpr h,h.ne']
  simp only [control,ea,eu,header,show bootWidth L d K (512*m) = w from rfl,eg,ep,el,eh,
    hs,params,true_and]
  have hw : bootWidth L d K m ≤ w :=
    OracleInput.bootWidth_mono L d K (show m ≤ 512*m by omega)
  have hq : w+1 ≤ (w+1)^2 := Nat.le_self_pow (by decide) _
  change (configure L d K (512*m)).2 ≤ 20*opCost w at cu
  unfold opCost at cu ⊢
  omega

theorem control_spec (L d K m A : ℕ) :
    (control L d K m).1 = params L d K m ∧
    (control L d K m).2 ≤ setupBudget d K A (L*L) (512*m) := by
  refine ⟨(control_tight L d K m).1,(control_tight L d K m).2.trans ?_⟩
  have hw := bootWidth_le L d K (512*m) A
  unfold setupBudget opCost
  gcongr

theorem control_eq (L d K m : ℕ) :
    (control L d K m).1 = params L d K m :=
  (control_spec L d K m 0).1

end Paper.EffectSampler.Service
