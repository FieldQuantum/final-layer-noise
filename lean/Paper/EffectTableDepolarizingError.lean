import Paper.EffectTableDepolarizingData

/-!
# Accuracy of the depolarizing effect oracle

No unitarity is required of the rounded entries. Perturbing the two
products in a real component costs at most six grid units. The change
of rate and the scalar diagonal together cost at most nine more units.
-/

set_option autoImplicit false
namespace Paper.EffectTableDepolarizing
open FinalLayer (Gate Qubit)
open Paper.Circuit Paper.ChannelsConcrete Paper.BasisTrace
open Paper.EffectPrecision Paper.OracleInput Paper.HaarMeasure

structure Approx (δ x y : ℝ) : Prop where
  small : |x| ≤ 1
  close : |x-y| ≤ δ

variable {δ g u a b c d x y z t : ℝ}

theorem Approx.neg (h : Approx δ a x) : Approx δ (-a) (-x) :=
  ⟨by rw [abs_neg]; exact h.small,by rw [neg_sub_neg,abs_sub_comm]; exact h.close⟩

theorem Approx.bound (h : Approx δ a x) (hd : δ ≤ 1) : |x| ≤ 2 := by
  have e := abs_sub_le x a 0
  rw [sub_zero,sub_zero,abs_sub_comm x] at e
  exact e.trans ((add_le_add (h.close.trans hd) h.small).trans_eq (by norm_num))

theorem Approx.product (ha : Approx δ a x) (hc : Approx δ c z) (hd : δ ≤ 1) :
    |a*c - x*z| ≤ 3*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ha.close
  rw [show a*c - x*z = (a-x)*c + x*(c-z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha.close hc.small (abs_nonneg _) hδ)
    (mul_le_mul (ha.bound hd) hc.close (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem affine_error (diag : Bool) (h0 : 0 ≤ g) (h1 : g ≤ 1)
    (hg : |g-u| ≤ δ) (hd : δ ≤ 1)
    (ha : Approx δ a x) (hb : Approx δ b y) (hc : Approx δ c z) (he : Approx δ d t) :
    |affine diag g a b c d - affine diag u x y z t| ≤ 16*δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hg
  have hs : |a*c+b*d - (x*z+y*t)| ≤ 6*δ := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ha.product hc hd)
      (hb.product he hd)).trans_eq (by ring))
  have hr : |x*z+y*t| ≤ 8 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (ha.bound hd) (hc.bound hd) (abs_nonneg _) (by norm_num))
      (mul_le_mul (hb.bound hd) (he.bound hd) (abs_nonneg _) (by norm_num))).trans_eq
        (by norm_num)
  have hq : |1-g| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have hi : |(1-g)*(a*c+b*d) - (1-u)*(x*z+y*t)| ≤ 14*δ := by
    rw [show (1-g)*(a*c+b*d) - (1-u)*(x*z+y*t) =
      (1-g)*(a*c+b*d - (x*z+y*t)) + (u-g)*(x*z+y*t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_sub_comm u g]
    exact (add_le_add (mul_le_mul hq hs (abs_nonneg _) (by norm_num))
      (mul_le_mul hg hr (abs_nonneg _) hδ)).trans_eq (by ring)
  have hf : |(if diag then g/2 else 0) - (if diag then u/2 else 0)| ≤ δ := by
    cases diag
    · simpa using hδ
    · simp only [if_true,← sub_div,abs_div]
      norm_num
      linarith
  unfold affine
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hi hf).trans (by linarith))

variable {k : ℕ} {γ : ℝ} {V : Gate Qubit} {q : Dyad} {v : RawBasis}

theorem component_approx (hv : BasisAnswers (request k) V v) (j : Qubit) :
    Approx (1/2^(k+4)) (V.val 0 j).re (scaled (k+4) (quantize (k+4) (v j).1)) ∧
    Approx (1/2^(k+4)) (V.val 0 j).im (scaled (k+4) (quantize (k+4) (v j).2)) := by
  have h := unitary_entry_norm_le_one V 0 j
  exact ⟨⟨(Complex.abs_re_le_norm _).trans h,Valid.quantized (p := k+4) (hv j).1⟩,
    ⟨(Complex.abs_im_le_norm _).trans h,Valid.quantized (p := k+4) (hv j).2⟩⟩

theorem coordinate_valid (diag : Bool) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hg : Valid (request k) γ q) {i j l m : ℤ}
    (ha : Approx (1/2^(k+4)) a (scaled (k+4) i))
    (hb : Approx (1/2^(k+4)) b (scaled (k+4) j))
    (hc : Approx (1/2^(k+4)) c (scaled (k+4) l))
    (he : Approx (1/2^(k+4)) d (scaled (k+4) m)) :
    Valid k (affine diag γ a b c d)
      (coordinate (k+4) diag (quantize (k+4) q) i j l m) := by
  have hd : 1/(2:ℝ)^(k+4) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  unfold Valid
  rw [value_coordinate]
  refine (affine_error diag h0 h1 (Valid.quantized (p := k+4) hg) hd ha hb hc he).trans_eq ?_
  rw [pow_add]
  field_simp
  ring

theorem data_answers (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hg : Valid (request k) γ q) (hv : BasisAnswers (request k) V v) :
    RawEffect.Answers k (rotateChannel (depolarizingChannel γ h0 h1) V) (data k q v) := by
  obtain ⟨ha,hb⟩ := component_approx hv 0
  obtain ⟨hc,hd⟩ := component_approx hv 1
  obtain ⟨haa,hbb,hre,him⟩ := effect_coordinates h0 h1 V
  unfold RawEffect.Answers
  rw [haa,hbb,hre,him]
  refine ⟨coordinate_valid true h0 h1 hg ha hb ha hb,
    coordinate_valid true h0 h1 hg hc hd hc hd,
    coordinate_valid false h0 h1 hg ha hb hc hd,?_⟩
  have hn : Approx (1/2^(k+4)) (-(V.val 0 0).im) (scaled (k+4) (-quantize (k+4) (v 0).2)) :=
    by simpa only [scaled,Int.cast_neg,neg_div] using hb.neg
  exact coordinate_valid false h0 h1 hg ha hn hd hc

end Paper.EffectTableDepolarizing
