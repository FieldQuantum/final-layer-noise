import Paper.DepthProofRun

/-!
# Exact law of the matching update

A fair coin can be indexed by a gate or by its location in a perpendicular
connector. The proof below applies to both representations. An involution
flips just the requested bit. Dummy bits for missing gates are allowed.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Paper.DepthGeometry Paper.SwapScheduleConcrete Real Finset
open scoped Classical
noncomputable section

structure FairCoins {Ω : Type*} [Fintype Ω] (es : List Edge)
    (w : Ω → ℝ) (coin : Ω → Edge → Bool) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  normal : ∑ k, w k = 1
  toggle : ∀ e ∈ es, ∃ s : Equiv.Perm Ω, (∀ k, w (s k) = w k) ∧
    (∀ k, coin (s k) e = !(coin k e)) ∧
    (∀ k, ∀ f ∈ es, f ≠ e → coin (s k) f = coin k f)

def loss (m : ℕ) := exp (-(log (5/4) * (m:ℝ)))

theorem loss_zero : loss 0 = 1 := by simp [loss]

theorem loss_step (m : ℕ) : loss (m+1) = 4/5 * loss m := by
  unfold loss
  rw [Nat.cast_succ, mul_add, mul_one, add_comm, neg_add, exp_add,
    exp_neg, exp_log (by norm_num : (0:ℝ) < 5/4)]
  norm_num

theorem loss_pos (m : ℕ) : 0 < loss m := exp_pos _

namespace FairCoins
variable {W : Labels} {m : Fin 4} {e : Edge} {es : List Edge}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {coin : Ω → Edge → Bool}

theorem tail (h : FairCoins (e :: es) w coin) : FairCoins es w coin := by
  refine ⟨h.nonneg, h.normal, ?_⟩
  intro f hf
  obtain ⟨s,hw,he,hf'⟩ := h.toggle f (List.mem_cons_of_mem e hf)
  exact ⟨s,hw,he,fun k g hg => hf' k g (List.mem_cons_of_mem e hg)⟩

private theorem sum_flip (h : FairCoins (e :: es) w coin) (hn : e ∉ es)
    (S : Labels) (f : TestFn) (a : ℝ)
    (he : ¬(e.1 ∈ S ↔ e.2 ∈ S)) :
    ∑ k, w k * (4/5*a) * f (run (e :: es) (coin k) S) =
      2/5 * ((∑ k, w k * a * f (run es (coin k) (white e S))) +
        ∑ k, w k * a * f (run es (coin k) (black e S))) := by
  obtain ⟨s,hw,hc,hf⟩ := h.toggle e List.mem_cons_self
  let g k := w k * (4/5*a) * f (run (e :: es) (coin k) S)
  have hsum : ∑ k, g k = 1/2 * ((∑ k, g k) + ∑ k, g (s k)) := by
    rw [Equiv.sum_comp s g]
    ring
  change (∑ k, g k) = _
  rw [hsum, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  have hc' : ∀ p ∈ es, coin (s k) p = coin k p :=
    fun p hp => hf k p (List.mem_cons_of_mem e hp) (fun he => hn (he ▸ hp))
  unfold g
  rw [run, run, hw, hc, run_congr hc']
  cases hk : coin k e <;> simp [turn,he] <;> ring


theorem eval (h : FairCoins es w coin) (hs : Serial W m es) (f : TestFn) (S : Labels) :
    evalList es f S = ∑ k, w k * loss (charge es S) * f (run es (coin k) S) := by
  induction es generalizing S with
  | nil =>
    simp only [run, evalList]
    rw [← sum_mul, ← sum_mul, h.normal, show charge [] S = 0 by simp [charge,badEdges],
      loss_zero, one_mul, one_mul]
  | cons e es ih =>
    rw [evalList, gateStep, hs.charge_cons]
    by_cases he : e.1 ∈ S ↔ e.2 ∈ S
    · rw [if_pos he, if_pos he, Nat.add_zero, ih h.tail hs.tail]
      simp only [run, turn, if_pos he]
    · have hw : charge es (white e S) = charge es S := by
        simpa only [turn, if_neg he, Bool.false_eq_true, ↓reduceIte] using
          hs.charge_tail S false
      have hb : charge es (black e S) = charge es S := by
        simpa only [turn, if_neg he, ↓reduceIte] using hs.charge_tail S true
      rw [if_neg he, if_neg he, loss_step, h.sum_flip (List.nodup_cons.mp hs.unique).1 S f _ he,
        ih h.tail hs.tail, ih h.tail hs.tail, hw, hb]

theorem mass (h : FairCoins es w coin) (hs : Serial W m es) (S : Labels) :
    evalList es (fun _ => 1) S = loss (charge es S) := by
  rw [h.eval hs]
  simp only [mul_one, ← sum_mul, h.normal, one_mul]


/-- The arbitrary dummy variables used in a reindexing cancel exactly. -/
theorem same {Γ : Type*} [Fintype Γ] {v : Γ → ℝ} {coin' : Γ → Edge → Bool}
    (h : FairCoins es w coin) (h' : FairCoins es v coin') (hs : Serial W m es)
    (f : TestFn) (S : Labels) :
    ∑ k, w k * f (run es (coin k) S) = ∑ j, v j * f (run es (coin' j) S) := by
  apply mul_right_cancel₀ (loss_pos (charge es S)).ne'
  rw [sum_mul, sum_mul]
  have he := (h.eval hs f S).symm.trans (h'.eval hs f S)
  simp only [mul_right_comm _ (loss _) _] at he
  exact he

end FairCoins

def bitFlip {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Bool) where
  toFun t := Function.update t i (!t i)
  invFun t := Function.update t i (!t i)
  left_inv t := by simp
  right_inv t := by simp

theorem bitFlip_self {ι : Type*} [DecidableEq ι] (i : ι) (t : ι → Bool) :
    bitFlip i t i = !t i := by simp [bitFlip]

theorem bitFlip_other {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) (t : ι → Bool) :
    bitFlip i t j = t j := Function.update_of_ne h _ _


abbrev Coins (es : List Edge) := ↥es.toFinset → Bool

def coinWeight (es : List Edge) (_ : Coins es) : ℝ := (1/2)^es.toFinset.card

def coinAt (es : List Edge) (c : Coins es) (e : Edge) : Bool :=
  if h : e ∈ es.toFinset then c ⟨e,h⟩ else false

theorem uniform_bits {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n) :
    ∑ _ : ι → Bool, (1/2:ℝ)^n = 1 := by
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, hn,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

theorem fair (es : List Edge) : FairCoins es (coinWeight es) (coinAt es) := by
  refine ⟨fun _ => by unfold coinWeight; positivity, uniform_bits (ι := ↥es.toFinset) _ (Fintype.card_coe es.toFinset), ?_⟩
  intro e he
  have he' := List.mem_toFinset.mpr he
  refine ⟨bitFlip ⟨e,he'⟩, fun _ => rfl, ?_, ?_⟩
  · intro k
    simp only [coinAt, dif_pos he', bitFlip_self]
  · intro k f hf hne
    have hf' := List.mem_toFinset.mpr hf
    simp only [coinAt, dif_pos hf']
    exact bitFlip_other (fun h => hne (congrArg Subtype.val h)) _

theorem IsLayer.mass {W : Labels} {m : Fin 4} {es : List Edge} (h : IsLayer W m es)
    (S : Labels) : evalList es (fun _ => 1) S = loss (charge es S) :=
  (fair es).mass h.serial S

end
end Paper.DepthProof
