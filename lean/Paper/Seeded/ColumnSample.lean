import Paper.Seeded.ColumnSweep
import Paper.Seeded.ColumnReadout
import Paper.Seeded.ColumnNoise
import Paper.Seeded.ColumnPrecision

/-!
# Finite sampler of the depolarized output

The input to 'simulate' consists of a list of integer layers, the depth
and window, one signed dyadic rate numerator and three uniform seed arrays.
The word length is a parameter. The code has no access to true probabilities,
matrices of complex numbers or global configurations.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnSample
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.FinitePrecision
open Paper.Seeded.ColumnInput Paper.Seeded.ColumnSweep Paper.Seeded.ColumnSchedule Paper.Seeded.ColumnReadout
open Paper.Seeded.ColumnNoise Paper.Seeded.ColumnPrecision

variable {L d w p b : ℕ} {G : Layers L} {E : Encoder}

/-- Includes an n-by-n complement scan per output bit even if the
retained set is rebuilt at every call to the fill routine. -/
def overhead (L d b : ℕ) :=
  let n := L*L
  40*(d*n+1) + 3*n*b + n*(n*n+8*n+16) + 16

def wordBound (L d w b : ℕ) := overhead L d b + L*L * targetOps L d w

/-- The same trace supplies the output and the counters. No enumeration
of random seeds or of all possible measurement strings occurs here. -/
def simulate (G : Layers L) (d w : ℕ) (z : ℤ) (a : Seeds L b) : Trace L :=
  let S := mask (clip b z) a.1
  let T := univ \ S
  let t := visit G d w T (fun i => a.2.1 i.val) (L*L)
  let y := complete (2^(b-1)) S (fun i => t.val i.val) a.2.2
  ⟨y, overhead L d b + t.ops, max (max z.natAbs (2^b)) t.peak⟩

theorem simulate_eq (G : Layers L) (d w : ℕ) (z : ℤ) (a : Seeds L b) :
    (simulate G d w z a).val =
      sample (clip b z) (2^(b-1)) (retained G d w b) a.1 a.2.1 a.2.2 := rfl

theorem valid (hE : Close p E) (U : Gates L d) (w : ℕ) :
    Valid (coded E U) d w (p+2) := by
  obtain ⟨hl,hm⟩ := ColumnPrecision.input_shape E U
  exact ⟨hl,hm,fun T i => ⟨cone_fits E U T w i, cone_small hE U _ i, cone_length E U T w i⟩⟩

theorem resource (h : Valid G d w p) (z : ℤ) (hz : z.natAbs ≤ 2^b+1) (a : Seeds L b) :
    let t := simulate G d w z a
    t.ops ≤ wordBound L d w b ∧ t.peak ≤ 2^(scale L p (slots d w)+1+b) := by
  let T := univ \ mask (clip b z) a.1
  have ht := visit_bound h (T := T) (fun i => a.2.1 i.val) (L*L)
  have hb : 2^b + 1 ≤ (2:ℕ)^(scale L p (slots d w)+1+b) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ _ by omega))
    rw [pow_succ]
    have := Nat.one_le_pow b 2 (by decide)
    omega
  exact ⟨Nat.add_le_add_left ht.1 _, max_le (max_le (hz.trans hb)
    ((Nat.le_succ _).trans hb)) ht.2⟩

/-- Only the analysis of the sampler uses a distribution. -/
noncomputable def distribution (G : Layers L) (d w b : ℕ) (z : ℤ) :=
  prob (fun a : Seeds L b => (simulate G d w z a).val)

theorem law (hE : Close p E) (U : Gates L d) (w m : ℕ) (hb : 1 ≤ b) (z : ℤ) :
    distribution (coded E U) d w b z =
    fill ((clip b z : ℝ)/2^b) (1/2) (fun T => (ColumnPrecision.rule E U m b).law T w) := by
  have he (T : Finset (Site L)) :
      retained (coded E U) d w b T = ColumnPrecision.output E U T w b := by
    funext seed i
    simp only [ColumnSweep.retained, visit_eq (valid hE U w) seed le_rfl, ColumnPrecision.output]
  have hq : (fun T => prob (retained (coded E U) d w b T)) =
      (fun T => (ColumnPrecision.rule E U m b).law T w) := by
    funext T y
    rw [he]
    exact ColumnPrecision.output_law E U T w m b y
  unfold distribution
  simp_rw [simulate_eq]
  rw [ColumnReadout.law (clip_le b z) (fair_le b), fair hb, hq]

end Paper.Seeded.ColumnSample
