import Paper.NewBranch

/-!
# Signed fixed-point input, including pre-encoded words

For comparison with the fixed-point interface, a caller can supply a
single signed numerator for each requested precision. Only an absolute
error bound is needed. In particular, rounding down is not required.

The price of a word is its query tariff plus 8(p+2) for the framed
fields. The latter is retained even for a pre-encoded input with zero
oracle tariff. The program does not use the exact real input values.
-/
set_option autoImplicit false
namespace Paper.NewBranch
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents first_exists)
open Paper.RouteCostModel (Call digits exactValue reply)

variable {σ : ℕ → Fin 4} {d K L M T j : ℕ} {ε γ Z : ℝ}

abbrev Words (σ : ℕ → Fin 4) (L d : ℕ) := Call σ L d → ℤ

def Within (U : Gates σ L d) (γ : ℝ) (M : ℕ) (y : Words σ L d) : Prop :=
  ∀ i : Call σ L d, let p := digits M i + 1
  |exactValue U γ i - (y i : ℝ) / 2^p| ≤ 1 / 2^p

def word (n T j p : ℕ) (y : ℤ) : Reply :=
  ⟨(y,p),p+2,T*(n+p+1)^j + 8*(p+2)⟩

def pack (T j M : ℕ) (y : Words σ L d) : Batch σ L d :=
  fun i => word (L*L) T j (digits M i+1) (y i)

theorem exact_bound (U : Gates σ L d) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (i : Call σ L d) : |exactValue U γ i| ≤ 1 := by
  rcases i with (_|⟨⟨k,a,b⟩,_|_⟩)
  · exact (abs_of_nonneg h0).le.trans h1
  · exact (Complex.abs_re_le_norm _).trans (HaarMeasure.unitary_entry_norm_le_one _ _ _)
  · exact (Complex.abs_im_le_norm _).trans (HaarMeasure.unitary_entry_norm_le_one _ _ _)

theorem signed_bits {p : ℕ} {x : ℝ} {y : ℤ}
    (hx : |x| ≤ 1) (hy : |x - (y : ℝ) / 2^p| ≤ 1 / 2^p) :
    Encoded (p+2) (y,p) := by
  have hp : (0:ℝ) < 2^p := by positivity
  have hv : |(y : ℝ) / 2^p| ≤ 1 / 2^p + 1 := by
    rw [abs_sub_comm] at hy
    have ht := abs_sub_le ((y:ℝ) / 2^p) x 0
    rw [sub_zero, sub_zero] at ht
    exact ht.trans (add_le_add hy hx)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne',
    one_mul, ← Int.cast_abs, ← Int.cast_natAbs] at hv
  have hu : y.natAbs ≤ 1 + 2^p := by exact_mod_cast hv
  constructor
  · change y.natAbs < 2^(p+2)
    rw [pow_add]
    have : 0 < 2^p := by positivity
    omega
  · exact (Nat.lt_two_pow_self (n := p)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem pack_accept (T j : ℕ) {U : Gates σ L d} {y : Words σ L d}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hy : Within U γ M y) :
    Accept U γ M (T+16) (j+1) (pack T j M y) := by
  intro i
  let p := digits M i + 1
  refine ⟨hy i,signed_bits (exact_bound U h0 h1 i) (hy i),?_,?_⟩
  · change p+2 ≤ T*(L*L+p+1)^j + 8*(p+2)
    omega
  · change T*(L*L+p+1)^j + 8*(p+2) ≤ (T+16)*(L*L+p+1)^(j+1)
    rw [Nat.add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.le_succ _))) ?_
    have h : L*L+p+1 ≤ (L*L+p+1)^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero j) _
    omega

theorem pack_regular (T j M : ℕ) {y : Ensemble σ L d → Words σ L d}
    (hy : ∀ i, Measurable fun X => y X i) :
    Regular fun X => pack T j M (y X) :=
  fun i => (hy i).prodMk measurable_const

theorem words_exist (σ : ℕ → Fin 4) (L d M : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∃ y : Ensemble σ L d → Words σ L d, (∀ i, Measurable fun X => y X i) ∧
    ∀ X, Within (embed X) γ M (y X) := by
  let z (X : Ensemble σ L d) := reply (Service.selection (embed X) γ) M
  have hz : Regular z := extract_regular (Service.selection_regular γ) M
  refine ⟨fun X i => (z X i).data.1, fun i => (hz i).fst, ?_⟩
  intro X i
  have ha := (extract (Service.selection_model (embed X) h0 h1) M i).valid
  have hp : (z X i).data.2 = digits M i + 1 := by
    rcases i with (_|⟨⟨k,a,b⟩,_|_⟩) <;> rfl
  change |exactValue (embed X) γ i - ((z X i).data.1 : ℝ) / 2^(z X i).data.2| ≤
    1 / 2^(digits M i + 1) at ha
  rwa [hp] at ha

/-- Pre-encoded numerators use T = 0. The same family of digit tables
is used in the sampled law and charged on every tape. -/
theorem signed_words {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
    ∀ (ε : ℝ) (he : 0 < ε), ε ≤ 1 →
    ∀ (b : ℕ → Bool) (hb : Represents b ε),
    let R := AccuracyInput.read b (first_exists hb he)
    let M := R.1
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ : ℝ), 1 ≤ L → ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1),
    let n := L*L
    let μ := productHaar (Index σ L d)
    (∃ y : Ensemble σ L d → Words σ L d, (∀ i, Measurable fun X => y X i) ∧
      ∀ X, Within (embed X) γ M (y X)) ∧
    (∀ (X : Ensemble σ L d) (y : Words σ L d), Within (embed X) γ M y →
      ∀ s : Tape L M, (R.2 : ℝ) + ((sample K M (pack T j M y) s).2 : ℝ) ≤
        C * (↑n/ε)^q) ∧
    (Sufficient Z n γ ε →
      ∀ y : Ensemble σ L d → Words σ L d, (∀ i, Measurable fun X => y X i) →
      (∀ X, Within (embed X) γ M (y X)) →
      let f := fun X => discrepancy h0 h1 K M X (pack T j M (y X))
      Integrable f μ ∧ (∫ X, f X ∂μ) ≤ ε) := by
  obtain ⟨K,Z,hK,hZ,h⟩ := polynomial_time hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j
  obtain ⟨C,hC,q,ha,_⟩ := h (T+16) (j+1)
  refine ⟨C,hC,q,?_⟩
  intro ε he hu b hb R M σ hσ L γ hL h0 h1 n μ
  obtain ⟨_,_,_,ht,hm⟩ := (ha ε he hu).2 b hb hσ L γ hL h0 h1
  exact ⟨words_exist σ L d M h0 h1,
    fun X y hy => ht X _ (pack_accept T j h0 h1 hy),
    fun hr y hy hy' => (hm hr).2.2 _ (pack_regular T j M hy)
      (fun X => pack_accept T j h0 h1 (hy' X))⟩

end Paper.NewBranch
