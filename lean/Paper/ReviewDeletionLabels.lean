import Paper.ReviewDeletionPrecision
import Paper.LabelCountsBounds

/-!
# Coupling the exact S7 labels to the binary label tape

The coupling is on all labels at once. Its two marginals are
independent site products, and its disagreement probability is the
total variation distance of the two product laws.
-/
set_option autoImplicit false
namespace Paper.LabelWords
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Heterogeneous
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem maximal_coupling (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) :
    ∃ c : X → X → ℝ, (∀ x y, 0 ≤ c x y) ∧
      (∀ x, ∑ y, c x y = p x) ∧ (∀ y, ∑ x, c x y = q y) ∧
      (∑ x, ∑ y, if x = y then 0 else c x y) = tv p q := by
  let r := fun x => min (p x) (q x)
  let d := tv p q
  have hd : d = 1 - ∑ x, r x := by
    have he (x : X) : |p x - q x| = p x + q x - 2*r x := by
      unfold r
      rw [min_def]
      split
      next h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      next h => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
    simp only [d,tv,he,sum_sub_distrib,sum_add_distrib,←mul_sum,hP,hQ]
    ring
  let a := fun x => p x - r x
  let b := fun y => q y - r y
  have ha (x) : 0 ≤ a x := sub_nonneg.mpr (min_le_left _ _)
  have hb (x) : 0 ≤ b x := sub_nonneg.mpr (min_le_right _ _)
  have sa : ∑ x, a x = d := by rw [hd]; simp only [a,sum_sub_distrib,hP]
  have sb : ∑ x, b x = d := by rw [hd]; simp only [b,sum_sub_distrib,hQ]
  have h0 : 0 ≤ d := sa ▸ (sum_nonneg fun x _ => ha x)
  have cancel (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (sv : ∑ x, v x = d) (x : X) :
      v x * d / d = v x := by
    rcases h0.eq_or_lt with h|h
    · have hle := (single_le_sum (f := v) (fun i _ => hv i) (mem_univ x)).trans_eq sv
      rw [le_antisymm (hle.trans h.ge) (hv x),zero_mul,zero_div]
    · exact mul_div_cancel_right₀ _ h.ne'
  let c := fun x y => (if x = y then r x else 0) + a x * b y / d
  have h1 (x : X) : ∑ y, c x y = p x := by
    simp only [c,sum_add_distrib,←sum_div,←mul_sum,sb,cancel a ha sa x]
    simp [a]
  have h2 (y : X) : ∑ x, c x y = q y := by
    simp only [c,sum_add_distrib,←sum_div,←sum_mul,sa,mul_comm d,cancel b hb sb y]
    simp [b]
  have diag (x : X) : c x x = r x := by
    have hz : a x * b x = 0 := by
      unfold a b r
      rcases le_total (p x) (q x) with h|h
      · simp [min_eq_left h]
      · simp [min_eq_right h]
    simp [c,hz]
  refine ⟨c, fun x y => add_nonneg ?_ (div_nonneg (mul_nonneg (ha x) (hb y)) h0), h1,h2,?_⟩
  · split
    · exact le_min (hp _) (hq _)
    · exact le_rfl
  · have hh (x y : X) : (if x = y then 0 else c x y) =
        c x y - (if x = y then r x else 0) := by
      split
      · subst y; simp [diag]
      · simp
    simp only [hh,sum_sub_distrib,h1,Finset.sum_ite_eq,mem_univ,if_true,hP]
    exact hd.symm

open Paper.EffectPrecision Paper.OracleInput

theorem five_coupling {L m : ℕ} [Nonempty (Site L)] {ε : ℝ} (he : 0 < ε)
    (hm : 1 ≤ ε*m) (N : Site L → QubitChannel) (H : Site L → Code)
    (h : ∀ i, (H i).Valid (N i) (bits (L*L) (512*m))) :
    let b := bits (L*L) (512*m)
    let p := fun i => labelWeight (EffectSampler.common N) (gammaEff (N i)) (fillBias (N i))
    let q := weight b (LabelCounts.counts b (fun i => (H i).high) (fun i => (H i).low))
    ∃ c : (Site L → Label) → (Site L → Label) → ℝ, (∀ x y, 0 ≤ c x y) ∧
      (∀ x, ∑ y, c x y = joint p x) ∧ (∀ y, ∑ x, c x y = joint q y) ∧
      (∑ x, ∑ y, if x = y then 0 else c x y) ≤ ε/16 := by
  intro b p q
  have hspec (i : Site L) := label_spec (EffectSampler.common_bounds N).1
    (EffectSampler.common_le N i) (channel_bounds (N i)).1.2 (channel_bounds (N i)).2
  have hp (i t) : 0 ≤ p i t := (hspec i).1 t
  have hq (i t) : 0 ≤ q i t := weight_nonneg b _ i t
  have hP (i) : ∑ t, p i t = 1 := (hspec i).2.1
  have hQ (i) : ∑ t, q i t = 1 :=
    weight_sum _ (LabelCounts.counts_sum b _ _ (fun j => (H j).low_le_high)) i
  obtain ⟨c,hc,hx,hy,hxy⟩ := maximal_coupling (joint p) (joint q)
    (fun x => prod_nonneg fun i _ => hp i (x i)) (fun y => prod_nonneg fun i _ => hq i (y i))
    (joint_sum p hP) (joint_sum q hQ)
  refine ⟨c,hc,hx,hy,hxy.le.trans ((joint_tv p q hp hq hP hQ).trans ?_)⟩
  refine (LabelCounts.counts_sum_tv N b _ _ (fun i => (H i).low_le_high)
    (fun i => (h i).spectrum.1) (fun i => (h i).spectrum.2)).trans ?_
  rw [show Fintype.card (Site L) = L*L by simp [Site]]
  exact (split_budgets (n := L*L) he hm).2.1

theorem mask_marginal {V : Type} [Fintype V] [DecidableEq V]
    {g : ℝ} {γ q : V → ℝ} (hle : ∀ i, g ≤ γ i) (hg : ∀ i, γ i ≤ 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (S : Finset V) :
    (∑ labels ∈ univ.filter (fun labels => commonSet labels = S),
      joint (fun i => labelWeight g (γ i) (q i)) labels) = maskWeight g S := by
  let z : ↥(univ \ S) → Bool := fun _ => false
  have h := congrArg (fun F : (V → Bool) → ℝ => ∑ y, F y)
    (funext (labels_at_mask hle hg q S z))
  dsimp only at h
  rw [sum_comm, ← Finset.mul_sum,(post_stochastic hle hg hq S).2 z,mul_one] at h
  simpa [← Finset.mul_sum] using h

theorem conditional_extra {g γ q : ℝ} (hg : 0 ≤ g) (h1 : g < 1) (hl : g ≤ γ) (hγ : γ ≤ 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    let p := labelWeight g γ q
    let survival := p none + ∑ b, p (some (false,b))
    survival = 1-g ∧ 0 < survival ∧ (∑ b, p (some (false,b))) / survival = extra g γ := by
  intro p survival
  have he : (∑ b, p (some (false,b))) = γ-g := (label_spec hg hl hγ hq).2.2.2
  have hs : survival = 1-g := by
    unfold survival
    rw [he]
    change 1-γ + (γ-g) = _
    ring
  rw [hs,he]
  exact ⟨rfl,sub_pos.mpr h1,rfl⟩

end
end Paper.LabelWords
