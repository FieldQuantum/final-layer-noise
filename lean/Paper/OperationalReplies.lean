import Paper.CyclePrecisionWitness
import Paper.ReviewDeletionProposition
import Paper.ReviewBlockorderAccess

/-! # A common measurable input family for all four services -/
set_option autoImplicit false
namespace Paper.OperationalReplies
open FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.SpecialUnitary
open MeasureTheory Paper.OracleInput
open Paper.CyclePrecision (Reply Ensemble)
open Paper.EffectSampler (SiteReply)
open Paper.EffectTableDepolarizing (Access)
open Paper.EffectSampler.Service (entrySelection entry_re entry_im rounded rounded_certified
  siteSelection site_certified)
open Paper.ReviewBlockorder (action action_effect Known)
noncomputable section

theorem coherent {a b : Reply} {x : ℝ} {p q A B : ℕ}
    (ha : a.Certified p A x) (hb : b.Certified q B x) :
    |value a.data - value b.data| ≤ 1 / 2^p + 1 / 2^q := by
  apply (abs_sub_le _ x _).trans
  rw [abs_sub_comm _ x]
  exact add_le_add ha.valid hb.valid

theorem loosen {y : ℝ} {p n : ℕ} {r : Reply}
    (h : r.Certified (p+1) (16*(n+(p+1)+1)^1) y) :
    r.Certified p (32*(n+p+1)^1) y := by
  refine ⟨h.valid.trans ?_,h.encoded,h.written,h.time.trans (by simp only [pow_one]; omega)⟩
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

def complexWord (a b : Reply) : ℂ := ⟨value a.data,value b.data⟩

theorem complex_bound {z : ℂ} {p A : ℕ} {re im : Reply}
    (hr : re.Certified (p+1) A z.re) (hi : im.Certified (p+1) A z.im) :
    ‖z - complexWord re im‖ ≤ 1 / 2^p := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add hr.valid hi.valid).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

def circuit {σ : ℕ → Fin 4} {L d : ℕ} (S : Ensemble σ L d) (γ : ℝ) :
    Paper.CyclePrecision.Service σ L d :=
  ⟨fun k u v b p => entrySelection (embed S) k u v b (p+1), fun p => rounded (p+1) γ⟩

theorem common (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (N : Site L → QubitChannel) (V : Site L → Gate Qubit) (M : QubitChannel)
    (f : (Site L → Bool) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ (b : Ensemble σ L d → Access σ L d)
      (e : Ensemble σ L d → Paper.EffectSampler.Service σ L d)
      (a : ℕ → SiteReply) (g : Paper.ArticleEvaluator.Evaluation (Site L → Bool)),
    Paper.ArticleEvaluator.Model g (L*L) 32 1 f ∧
    Paper.CyclePrecision.Service.Regular (fun S => (b S).circuit) ∧
    Paper.CyclePrecision.Service.RegularEntries (fun S => (b S).circuit) ∧
    Access.Regular b ∧ Paper.EffectSampler.Service.Regular e ∧
    (∀ S X m, (e S).effects m = (e X).effects m) ∧
    ∀ S, (b S).circuit.Model (embed S) γ 32 1 ∧
      (b S).circuit.Entries (embed S) 32 1 ∧
      (b S).Model (embed S) γ V 32 1 ∧
      (e S).entry = (b S).circuit.entry ∧
      (e S).Model (embed S) N 32 1 ∧
      Known (action M) (embed S) 32 1 (e S).entry a ∧
      (∀ k u v p, ‖(embed S k).val u v -
        complexWord ((e S).entry k u v false p) ((e S).entry k u v true p)‖ ≤ 1/2^p) ∧
      (∀ i p, ‖effect0 (N i) 0 1 -
        complexWord ((e S).readout i p).re ((e S).readout i p).im‖ ≤ 1/2^p) ∧
      (∀ i u p, ‖(V i).val 0 u -
        complexWord ((b S).basis i u false p) ((b S).basis i u true p)‖ ≤ 1/2^p) := by
  let b : Ensemble σ L d → Access σ L d := fun S =>
    ⟨circuit S γ, fun i u w p => (Access.selection (embed S) γ V).basis i u w (p+1)⟩
  let e : Ensemble σ L d → Paper.EffectSampler.Service σ L d := fun S =>
    ⟨(circuit S γ).entry, fun i p => siteSelection (N i) (p+1)⟩
  have hreg := Paper.CyclePrecision.Service.selection_regular (σ := σ) (d := d) (L := L) γ
  have hg : Paper.CyclePrecision.Service.RegularEntries (fun S => (b S).circuit) :=
    fun k x y q p => hreg.entries k x y q (p+1)
  refine ⟨b,e,fun p => siteSelection M (p+1),fun p x => rounded (p+1) (f x),
    fun p x => loosen (rounded_certified _ _ ((hf x).trans (by norm_num))),
    ⟨hg,fun _ => measurable_const⟩,hg,⟨⟨hg⟩,fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,
    ⟨hg⟩,fun _ _ _ => rfl,?_⟩
  intro S
  have h := Access.selection_model (embed S) h0 h1 V
  have hu : (b S).circuit.Model (embed S) γ 32 1 :=
    ⟨fun k x y p => loosen (h.circuit.re k x y (p+1)),
     fun k x y p => loosen (h.circuit.im k x y (p+1)),
     fun p => loosen (h.circuit.noise (p+1))⟩
  have ha (R : QubitChannel) (p : ℕ) := site_certified R (L*L) (p+1)
  refine ⟨hu,hu.entries,⟨h0,h1,hu,fun i u p => loosen (h.re i u (p+1)),
    fun i u p => loosen (h.im i u (p+1))⟩,rfl,
    ⟨hu.re,hu.im,fun i p => ⟨loosen (ha (N i) p).tl,loosen (ha (N i) p).br,
      loosen (ha (N i) p).re,loosen (ha (N i) p).im⟩⟩,?_,
    fun k u v p => complex_bound (h.circuit.re k u v (p+1)) (h.circuit.im k u v (p+1)),
    fun i p => complex_bound (ha (N i) p).re (ha (N i) p).im,
    fun i u p => complex_bound (h.re i u (p+1)) (h.im i u (p+1))⟩
  refine ⟨hu.re,hu.im,?_,?_,?_,?_⟩
  all_goals intro p; rw [action_effect]
  · exact loosen (ha M p).tl
  · exact loosen (ha M p).br
  · exact loosen (ha M p).re
  · exact loosen (ha M p).im

end
end Paper.OperationalReplies
