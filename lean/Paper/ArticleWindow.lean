import Paper.LiteralScale
import Paper.ArticleSampling
import Paper.CyclePrecisionRetain

/-!
# The literal ceiling window in Supplement S1

These functions accept a supplied integer width. They apply at the exact
ceiling in S1 and throughout the interval up to the computable integer
rule used in the uniform oracle program. Uncertain ties in the real
logarithm therefore do not require extra input precision.
-/
set_option autoImplicit false
namespace Paper.ArticleWindow
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.CycleColumns Paper.TensorCost
open Paper.OracleInput (bits gateBits rows rows_le WidthConstant scale replyCost
  Dyad randomBits totalBudget setupBudget adaptCost adapt replyCost_le adapt_spec)
open Paper.SpecialUnitary (embed productHaar)
variable {σ : ℕ → Fin 4} {L d K w A m : ℕ} {C c ε γ : ℝ}
  {U : Gates σ L d} {z : Raw σ L d} {a : Dyad}

noncomputable def cutoff (L : ℕ) (C c ε : ℝ) :=
  AdaptiveWindow.window L (log (4*C*↑(L*L)/ε)/c)

theorem cutoff_le (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m) :
    cutoff L C c ε ≤ rows L K m := by
  have hw := Nat.ceil_le.mpr (OracleInput.log_width h.large h.pos hK (Nat.mul_pos hL hL) he hm)
  unfold cutoff AdaptiveWindow.window rows
  dsimp only
  split_ifs <;> omega

theorem sample_budget (d : ℕ) (hw : w ≤ rows L K m) :
    sampleBudget (stripDim L d w) L d (gateBits L d m) (bits (L*L) m) ≤
      costAt d K (L*L) m := by
  apply le_trans _ (costAt_bound L d K m)
  unfold sampleBudget stripDim
  gcongr
  norm_num

def retained (A m w : ℕ) (z : Raw σ L d) (T : Finset (Site L)) (s : KeptTape T m) :
    (↥T → Bool) × ℕ :=
  let b := bits (L*L) m
  let W := digitsIn L d (gateBits L d m) b
  let p := stage (wire A m z)
  let y := bitRetain W p.1 T w b s
  (y.1,p.2 * opCost W + y.2)

def filled (A m w : ℕ) (z : Raw σ L d) (a : Dyad) (s : Tape L m) :
    (Site L → Bool) × ℕ :=
  bitFromInput (gateBits L d m) (wire A m z) w (ticketsFor L A m a)
    (2^bits (L*L) m/2) s

def inputCost (A K m : ℕ) (z : Raw σ L d) :=
  setupBudget d K A (L*L) m + randomBits (L*L) m + replyCost A (gateBits L d m) z

theorem retained_cost (hu : Available U A m z) (hw : w ≤ rows L K m)
    (T : Finset (Site L)) (s : KeptTape T m) :
    inputCost A K m z + (retained A m w z T s).2 ≤ totalBudget d K A (L*L) m :=
  Nat.add_le_add
    ((Nat.add_le_add le_rfl (replyCost_le hu.lengths (input_count σ L d)
      (gateBits L d m))).trans (Nat.le_add_right _ _))
    ((stage_and_retain hu.answers T (hw.trans (rows_le _ _ _)) s).trans (sample_budget d hw))

theorem filled_cost (hu : Supplied U γ A m z a) (hw : w ≤ rows L K m) (s : Tape L m) :
    inputCost A K m z + (A + (adapt A (bits (L*L) m) a).2) + (filled A m w z a s).2 ≤
      totalBudget d K A (L*L) m :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (replyCost_le hu.lengths (input_count σ L d) (gateBits L d m)))
    (Nat.add_le_add_left (adapt_spec hu.scalar _).2 A))
    ((bitFromInput_cost hu.answers (hw.trans (rows_le _ _ _))
      (OracleInput.clip_le _ _) (Nat.div_le_self _ 2) s).trans (sample_budget d hw))

noncomputable section

def before (A m w : ℕ) (z : Raw σ L d) (T : Finset (Site L)) :=
  LabelWords.empirical (fun s : KeptTape T m => (retained A m w z T s).1)

def after (A m w : ℕ) (z : Raw σ L d) (a : Dyad) :=
  LabelWords.empirical (fun s : Tape L m => (filled A m w z a s).1)

theorem before_eq (hu : Available U A m z) (hw : w ≤ L) (T : Finset (Site L)) :
    before A m w z T = (OracleInput.rule (stage (wire A m z)).1 (bits (L*L) m)).law T w :=
  funext (fun x => binary_retain_law (stage_accurate hu.answers) T hw _ x)

def retainedErrorAt (γ : ℝ) (A m w : ℕ) (U : Gates σ L d) (z : Raw σ L d) :=
  ∑ S : Finset (Site L), maskWeight γ S *
    tv (marginalDist (born σ L d U) (univ \ S)) (before A m w z (univ \ S))

theorem before_le (hu : Available U A m z) (hw : w ≤ L) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    retainedErrorAt γ A m w U z ≤
      retainedTV σ L d w γ U + ↑(L*L) * (2 / (2:ℝ)^bits (L*L) m) := by
  unfold retainedErrorAt
  simp_rw [before_eq hu hw]
  exact retained_tv_average (stage_accurate hu.answers) w h0 h1

theorem after_eq (hu : Supplied U γ A m z a) (hw : w ≤ L) :
    after A m w z a =
      OracleInput.law (build (wire A m z)) w (bits (L*L) m)
        (ticketsFor L A m a) (2^bits (L*L) m/2) :=
  funext (fun x => bitFromInput_law hu.answers hw
    (OracleInput.clip_le _ _) (Nat.div_le_self _ 2) x)

theorem after_le (hu : Supplied U γ A m z a) (hw : w ≤ L) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    tv (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d U)) (after A m w z a) ≤
      retainedTV σ L d w γ U + ↑(L*L) * (3 / (2:ℝ)^bits (L*L) m) := by
  rw [SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture, after_eq hu hw,hu.ticket_eq]
  exact pointwise_fair (build_accurate hu.answers) _ h0 h1 (OracleInput.bits_pos _ _)
    hu.noise.quantized

theorem interpolation (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (he : 0 < ε) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hz : log (4*C/ε)/c ≤ ↑(L*L)*γ)
    (hw : cutoff L C c ε ≤ w) (hshort : w ≤ L/4 ∨ w = L) :
    retainedError σ L d w γ ≤ ε/2 := by
  rcases hshort with hs|rfl
  · have hh : ⌈log (4*C*↑(L*L)/ε)/c⌉₊ ≤ w := by
      unfold cutoff AdaptiveWindow.window at hw
      split at hw
      · exact hw
      · omega
    exact (h.short _ _ _ hL hs h0 h1).trans (BandAudit.precision
      (Nat.cast_pos.mpr (Nat.mul_pos hL hL)) h.pos (zero_lt_one.trans_le h.large) he
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hh)) hz)
  · rw [retainedError_full]
    positivity

def bound (σ : ℕ → Fin 4) (L d w m : ℕ) (γ : ℝ) (S : Ensemble σ L d) : ℝ :=
  retainedTV σ L d w γ (embed S) + ↑(L*L)*(8 / (2:ℝ)^bits (L*L) m)

theorem bound_mean (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hz : log (4*C/ε)/c ≤ ↑(L*L)*γ)
    (hw : cutoff L C c ε ≤ w) (hshort : w ≤ L/4 ∨ w = L) :
    Integrable (bound σ L d w m γ) (productHaar (Index σ L d)) ∧
    (∫ S, bound σ L d w m γ S ∂productHaar (Index σ L d)) ≤ ε := by
  have hb := OracleInput.coin_budget (L*L) he hm
  have hi := interpolation h hL he h0 h1 hz hw hshort
  obtain ⟨hf,ht⟩ := ideal_transfer σ L d w γ
  refine ⟨hf.add (integrable_const _), ?_⟩
  unfold bound
  rw [integral_add hf (integrable_const _), ht, integral_const]
  simp [-Nat.cast_mul]
  linarith only [hi,hb]

/-- One bound for the average over independent masks with the original
rate and for the actual output with a finite-bit simulated mask. -/
def Guarantee (σ : ℕ → Fin 4) (L d K w m : ℕ) (γ ε : ℝ)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : Prop :=
  let F := bound σ L d w m γ
  let μ := productHaar (Index σ L d)
  Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
  ∀ S A z,
    (Available (embed S) A m z →
      retainedErrorAt γ A m w (embed S) z ≤ F S ∧ ∀ T (s : KeptTape T m),
        inputCost A K m z + (retained A m w z T s).2 ≤ totalBudget d K A (L*L) m) ∧
    (∀ a, Supplied (embed S) γ A m z a →
      tv (noisyBorn (depolarizingChannel γ h0 h1) (state σ L d (embed S)))
        (after A m w z a) ≤ F S ∧ ∀ s,
      inputCost A K m z + (A + (adapt A (bits (L*L) m) a).2) + (filled A m w z a s).2 ≤
        totalBudget d K A (L*L) m)

theorem admissible (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hz : log (4*C/ε)/c ≤ ↑(L*L)*γ)
    (hw : cutoff L C c ε ≤ w) (hshort : w ≤ L/4 ∨ w = L) (hu : w ≤ rows L K m) :
    Guarantee σ L d K w m γ ε h0 h1 := by
  obtain ⟨hi,ht⟩ := bound_mean h hL he hm h0 h1 hz hw hshort
  have hl := hu.trans (rows_le _ _ _)
  refine ⟨hi,ht,fun S _ _ => ⟨fun hv => ⟨?_,retained_cost hv hu⟩,
    fun _ hv => ⟨?_,filled_cost hv hu⟩⟩⟩
  · exact (before_le hv hl h0 h1).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
        (by positivity)) (by positivity)))
  · exact (after_le hv hl h0 h1).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
        (by positivity)) (by positivity)))

/-- The printed ceiling and the computable integer window use the same
error allowance and polynomial. -/
theorem explicit (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      (∀ α : ℕ → ℕ → ℕ, PolynomialIn α →
        PolynomialIn (fun n m => totalBudget d K (α n m) n m)) ∧
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L m : ℕ} {ε γ : ℝ}, 1 ≤ L → 0 < ε → 1 ≤ ε*m →
      ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      cutoff L C c ε ≤ rows L K m ∧
      Guarantee σ L d K (cutoff L C c ε) m γ ε h0 h1 ∧
      Guarantee σ L d K (rows L K m) m γ ε h0 h1 := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant hc C
  refine ⟨C,c,K,hC,hc,hk,fun _ h => OracleInput.total_polynomial d K h,?_⟩
  intro σ hσ L m ε γ hL he hm h0 h1 hz
  have hw := cutoff_le (H hσ) hK hL he hm
  refine ⟨hw,admissible (H hσ) hL he hm h0 h1 hz le_rfl ?_ hw,
    admissible (H hσ) hL he hm h0 h1 hz hw ?_ le_rfl⟩
  · unfold cutoff AdaptiveWindow.window
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  · unfold rows
    dsimp only
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl

end
end Paper.ArticleWindow
