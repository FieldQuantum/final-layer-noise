import Paper.RouteLogBits
import Paper.ReviewTensorBudget
import Paper.CyclePrecisionRetain

/-!
# Counting local binary draws on the Boolean tape

Signed scalar answers are adapted and clipped before comparison. For
conditional draws the two nonnegative joint numerators use a common
scale. No pointwise accuracy is required of a rare conditional.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.LabelWords (empirical)
open Paper.OracleInput (Dyad Valid Encoded adapt adapt_spec clip clip_le clip_error
  quantize bits gateBits rule rule_prob estimate)
open Paper.FinitePrecision (down normalize normalize_spec weighted_rounding)
open Paper.TensorCost (bitTarget digitsIn toss toss_eq)

variable {b c A m n L d w : ℕ} {ε : ℝ}

private theorem bit_distance (x y : ℝ) : tv (bit x) (bit y) = |x-y| := by
  rw [tv_bit,show 2*x-1-(2*y-1) = 2*(x-y) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A valid signed dyadic reply can have an arbitrary exponent and can
lie outside [0,1]. Both outcome probabilities are obtained from one block. -/
theorem clipped_draw {x : Dyad} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hv : Valid (b+1) p x) (hx : Encoded A x) :
    let t := clip b (adapt A b x).1
    let P := empirical (fun r : Block b => decide (t ≤ (word b r).val))
    t ≤ 2^b ∧ P = bit ((t:ℝ)/2^b) ∧ tv (bit p) P ≤ 1/2^b := by
  intro t P
  have ht : t ≤ 2^b := clip_le _ _
  have he : P = bit ((t:ℝ)/2^b) := threshold_law ht
  refine ⟨ht,he,?_⟩
  rw [he,bit_distance]
  unfold t
  rw [(adapt_spec hx b).1]
  exact clip_error hp.1 hp.2 hv.quantized

/-- False occupies the lower dyadic interval. Its complement includes
the threshold itself, even when the threshold is zero. -/
theorem draw_interval (b : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    down b p ∈ Set.Icc (0:ℝ) 1 ∧
    down b p ≤ p ∧ p < down b p + 1/2^b ∧
    1-p ≤ 1-down b p ∧ 1-down b p < 1-p + 1/2^b := by
  obtain ⟨h₀,h₁,_⟩ := FinitePrecision.down_bounds b hp.1
  have hu : p < down b p + 1/2^b := by
    rw [down,← add_div,lt_div_iff₀ (by positivity)]
    exact Nat.lt_floor_add_one _
  exact ⟨⟨h₀,h₁.trans hp.2⟩,h₁,hu,sub_le_sub_left h₁ _,by linarith⟩

/-- Clipping the common-scale signed integer pair is an integer operation. -/
def signedToss (u v : ℤ) (r : Block b) : Bool :=
  toss b u.toNat v.toNat (word b r)

theorem empty_pair {u v : ℤ} (hu : u ≤ 0) (hv : v ≤ 0) (r : Block (b+1)) :
    signedToss u v r = r (Fin.last b) := by
  rw [signedToss,toss_eq,Int.toNat_of_nonpos hu,Int.toNat_of_nonpos hv]
  exact half_word r

private theorem clipped_fraction (u : ℤ) {D : ℝ} (hD : 0 < D) :
    max 0 ((u:ℝ)/D) = (u.toNat:ℝ)/D := by
  rcases le_total u 0 with h|h
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hD.le),
      Int.toNat_of_nonpos h,Nat.cast_zero,zero_div]
  · rw [max_eq_right (div_nonneg (by exact_mod_cast h) hD.le)]
    exact congrArg (fun x : ℝ => x / D)
      (show (u:ℝ) = u.toNat by exact_mod_cast (Int.toNat_of_nonneg h).symm)

theorem signed_law (b : ℕ) (u v : ℤ) {D : ℝ} (hD : 0 < D) :
    empirical (signedToss (b := b) u v) =
      bit (down b (normalize ((u:ℝ)/D) ((v:ℝ)/D))) := by
  have he : normalize ((u:ℝ)/D) ((v:ℝ)/D) =
      normalize ((u.toNat:ℝ)/D) ((v.toNat:ℝ)/D) := by
    unfold FinitePrecision.normalize
    rw [clipped_fraction u hD,clipped_fraction v hD,
      max_eq_right (div_nonneg (Nat.cast_nonneg u.toNat) hD.le),
      max_eq_right (div_nonneg (Nat.cast_nonneg v.toNat) hD.le)]
  rw [he,down,← OracleInput.tickets_eq b _ _ hD]
  unfold signedToss
  simp_rw [toss_eq]
  exact threshold_law (OracleInput.tickets_le _ _ _)

/-- Arbitrary signed encodings of the joint masses, with separate binary
exponents. The guard bit is used only when reading the answers. -/
theorem signed_precision {a c r : ℝ} {u v : Dyad}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : (a+c)*r = a)
    (hu : Valid (m+1) a u) (hv : Valid (m+1) c v)
    (hU : Encoded A u) (hV : Encoded A v) (b : ℕ) :
    let P := empirical (signedToss (b := b) (adapt A m u).1 (adapt A m v).1)
    (a+c) * tv (bit r) P ≤ 1/2^m + (a+c)*(1/2^b) := by
  dsimp only
  rw [(adapt_spec hU m).1,(adapt_spec hV m).1,
    signed_law _ _ _ (by positivity : (0:ℝ)<2^m),bit_distance]
  exact weighted_rounding ha hc hr hu.quantized hv.quantized b

variable {σ : ℕ → Fin 4} {U : Gates σ L d} {z : CyclePrecision.Raw σ L d}

/-- The counted output of the actual binary column contraction for a
single target and any prefix. Both encoded gate components may be in
noncanonical dyadic form. -/
theorem target_law (hz : CyclePrecision.Available U A m z)
    (T : Finset (Site L)) (hw : w ≤ L) (i : Site L) (x : Site L → Bool) :
    let b := bits (L*L) m
    let r := gateBits L d m
    let ls := (CyclePrecision.stage (CyclePrecision.wire A m z)).1
    let P := empirical (fun s : Block b =>
      (bitTarget (digitsIn L d r b) ls T w i x (word b s)).1)
    P = bit ((rule ls b).prob (retainedWindow T w i) i x) := by
  intro b r ls P
  have ha := CyclePrecision.stage_accurate hz.answers
  unfold P ls r
  simp only [fun s : Block b => (CycleColumns.binary_draw ha T hw i x (word b s)).1,
    ReadoutSeeds.context_eq,IntegerQuery.draw]
  exact threshold_law (OracleInput.tickets_le _ _ _)

/-- Single-target TV charges at the precision scheduled in S2. The
contraction error is weighted by the true record and the grid error
holds for every input, including a zero-mass record. -/
theorem target_precision (hL : 0 < L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hz : CyclePrecision.Available U A m z)
    (T : Finset (Site L)) (hw : w ≤ L) (i : Site L) (x : Site L → Bool) :
    let n := L*L
    let b := bits n m
    let r := gateBits L d m
    let ls := (CyclePrecision.stage (CyclePrecision.wire A m z)).1
    let B := retainedWindow T w i
    let p := born σ L d U
    let q := normalize (estimate ls r B i x false) (estimate ls r B i x true)
    let P := empirical (fun s : Block b =>
      (bitTarget (digitsIn L d r b) ls T w i x (word b s)).1)
    P = bit (down b q) ∧ tv (bit q) P ≤ ε/(8*n) ∧
    marginalOn p B x * tv (bit (condFalseOn p B i x)) P ≤
      ε/(8*n*2^n) + marginalOn p B x * (ε/(8*n)) := by
  intro n b r ls B p q P
  have hn : 0 < n := Nat.mul_pos hL hL
  have ht : P = bit ((rule ls b).prob B i x) := target_law hz T hw i x
  have hq : P = bit (down b q) := ht.trans (congrArg bit (rule_prob ls b r B i x))
  refine ⟨hq,?_,?_⟩
  · rw [hq]
    exact (ReviewTensor.transition_grid hn he hm _ _).2.2
  · rw [ht,bit_distance]
    have h := CyclePrecision.rule_accuracy (m := n+b)
      (CyclePrecision.stage_accurate hz.answers) b B i x
    have hp : 0 ≤ marginalOn p B x := sum_nonneg fun y _ => born_nonneg _ _ _ U y
    exact h.trans (add_le_add (ReviewTensor.joint_grid hn he hm)
      (mul_le_mul_of_nonneg_left ((ReviewTensor.grid_error hn he hm).trans
        (div_le_div_of_nonneg_left he.le (by positivity) (by linarith))) hp))

end Paper.RouteLogBits
