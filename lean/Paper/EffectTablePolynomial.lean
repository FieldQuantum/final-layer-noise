import Paper.EffectTable
import Paper.CycleColumnsPolynomial

/-!
# Uniform polynomial bounds for effect and gate preprocessing

The two precision functions can be chosen independently. The polynomial
depends on these choices and on the fixed depth. It is uniform in the
circuits, channels, approximation errors and all comparison outcomes.
-/

set_option autoImplicit false
namespace Paper.EffectTable
open Paper.CycleColumns PolynomialIn Paper.Circuit

variable {B R : ℕ → ℕ → ℕ}

theorem rotation_polynomial (d : ℕ) (hr : PolynomialIn R) :
    PolynomialIn (fun n M => RotationTable.bitBudget (R n M) n (d*n)) := by
  have hm := (const d).mul sites
  have hu := (const 4096).mul (((((const 3).mul hr).add (const 42)).add (const 1)).pow 2)
  have hs := (const 2).mul (((((const 32).mul sites).add (const 9)).mul hm).add (const 1))
  exact (hm.mul (const 16)).mul (((const 170).mul hu).add hs)

theorem control_polynomial (d : ℕ) :
    PolynomialIn (fun n _ => OracleInput.stageBudget n d + access d n) := by
  have h2 := sites.mul sites
  have hm := (const d).mul h2
  have ha := (const 1).add ((const 32).mul (hm.add (const d)))
  have hb := (const 256).mul ((((h2.add (const 1)).mul (const (d+1)))).add hm)
  have hc := ((const (4096*(d+1))).mul (sites.add (const 1))).mul
    (((const d).mul sites).add (const 1))
  exact (ha.add hb).add hc

theorem budget_polynomial (d : ℕ) (hb : PolynomialIn B) (hr : PolynomialIn R) :
    PolynomialIn (fun n M => budget d (B n M) (R n M) n) := by
  have hp := sites.mul ((const 1048576).mul
    (((hb.add (hr.add (const 10))).add (const 20)).pow 2))
  have hl := (sites.add (const 1)).mul ((const 32768).mul ((hb.add (const 5)).pow 2))
  have hw := (const 16384).mul (((wordWidth d hr hb).add (const 1)).pow 2)
  exact ((hp.add hl).add (rotation_polynomial d hr)).add ((control_polynomial d).mul hw)

theorem machine_polynomial (d : ℕ) (hd : 2 ≤ d)
    (hb : PolynomialIn B) (hr : PolynomialIn R) :
    ∃ C k : ℕ, ∀ (L S : ℕ), 2 ≤ L →
      ∀ (H : Site L → EffectPrecision.Code) (M : Site L → ChannelsConcrete.QubitChannel)
        (U : FinitePrecision.Gates L d) (z : OracleInput.Input L d),
        (∀ i, (H i).Valid (M i) (B (L*L) S)) →
        OracleInput.Answers U (R (L*L) S + 10) z →
        (machine (B (L*L) S) (R (L*L) S) H z).2 ≤ C*(L*L+S+1)^k := by
  obtain ⟨C,k,h⟩ := budget_polynomial d hb hr
  exact ⟨C,k,fun _ _ hL _ _ _ _ hH hz => (machine_cost hL hd hH hz).trans (h _ _)⟩

end Paper.EffectTable
