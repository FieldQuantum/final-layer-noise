import Paper.RoutePrior
import Paper.RoutePriorSphere
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The powerset expansion for the arXiv S4 loss iteration

Each block carries its own uniform law on sites. A subset records
precisely the blocks that were completely summed out in the comparisons.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer
open Paper.Circuit Paper.RoutePrior
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d M m : ℕ} {σ : ℕ → Fin 4} {r η : ℝ}
variable {B Y E : Finset (Site L)} {i : Site L}

private theorem split_sum (f : Finset (Fin (m+1)) → ℝ) :
    ∑ I, f I =
      (∑ I : Finset (Fin m), f (I.image Fin.succ)) +
      ∑ I : Finset (Fin m), f (insert 0 (I.image Fin.succ)) := by
  let s : Finset (Fin (m+1)) := univ.image Fin.succ
  have hn : 0 ∉ s := by simp [s]
  have he : (univ : Finset (Fin (m+1))) = insert 0 s := by
    ext x
    simp [s, Fin.exists_succ_eq]
  have hinj : Function.Injective (fun I : Finset (Fin m) => I.image Fin.succ) :=
    image_injective (Fin.succ_injective _)
  have hs : s.powerset = univ.image (fun I : Finset (Fin m) => I.image Fin.succ) := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · refine image_subset_iff.mpr fun I _ => mem_powerset.mpr ?_
      exact image_mono _ (subset_univ _)
    · rw [card_image_of_injective _ hinj,card_powerset]
      unfold s
      rw [card_image_of_injective _ (Fin.succ_injective _)]
      exact le_of_eq ((card_powerset (univ : Finset (Fin m))).symm.trans
        (congrArg card powerset_univ))
  rw [← powerset_univ,he,sum_powerset_insert hn,hs,sum_image hinj.injOn,sum_image hinj.injOn]

/-- SM 1686–1691 with arbitrary fixed prior losses E. -/
theorem powerset (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hu : CompactRate M r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (V : Fin m → Finset (Site L))
    (hV : ∀ j, V j ⊆ Y \ E) (hpos : ∀ j, 0 < (V j).card)
    (hM : ∀ j, (V j).card ≤ M) (hdis : ∀ j k, j ≠ k → Disjoint (V j) (V k)) :
    let f := F σ d W B Y i
    average f E V ≤ ∑ I : Finset (Fin m),
      (1-η)^(m-I.card) * (η/r)^I.card * f (E ∪ I.biUnion V) := by
  intro f
  induction m generalizing E with
  | zero =>
    rw [average_zero]
    have hs : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext I
      simp only [mem_univ,mem_singleton,true_iff]
      exact Subsingleton.elim _ _
    rw [hs,sum_singleton]
    simp
  | succ m ih =>
    have hd₀ (k : Fin m) := hdis 0 k.succ (Fin.succ_ne_zero _).symm
    have hdis' (j k : Fin m) (h : j ≠ k) : Disjoint (rest V j) (rest V k) :=
      hdis _ _ (fun he => h (Fin.succ_injective _ he))
    have hv (j : Fin m) : rest V j ⊆ Y \ (E ∪ V 0) := by
      intro x hx
      obtain ⟨hy,he⟩ := mem_sdiff.mp (hV _ hx)
      exact mem_sdiff.mpr ⟨hy,fun hh => (mem_union.mp hh).elim he fun hh' =>
        disjoint_left.mp (hd₀ j) hh' hx⟩
    have h₀ := ih (E := E) (rest V) (fun j => hV j.succ)
      (fun j => hpos j.succ) (fun j => hM j.succ) hdis'
    have h₁ := ih (E := E ∪ V 0) (rest V) hv
      (fun j => hpos j.succ) (fun j => hM j.succ) hdis'
    have hstep := average_step (V := V) hσ hL hd hu W hBY hi (hV 0) (hpos 0) (hM 0) hd₀
    refine (hstep.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hη'))
      (mul_le_mul_of_nonneg_left h₁ (div_nonneg hη hr.le)))).trans_eq ?_
    rw [split_sum (m := m), mul_sum,mul_sum]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun I _ => ?_
      have hI : I.card ≤ m := by simpa using card_le_univ I
      rw [card_image_of_injective _ (Fin.succ_injective _),image_biUnion,
          show m+1-I.card = m-I.card+1 by omega, pow_succ]
      unfold rest
      ring
    · refine sum_congr rfl fun I _ => ?_
      have hn : 0 ∉ I.image Fin.succ := by simp
      rw [card_insert_of_not_mem hn,card_image_of_injective _ (Fin.succ_injective _),
        biUnion_insert,image_biUnion,Nat.succ_sub_succ_eq_sub,pow_succ,union_assoc]
      unfold rest
      ring

/-- Each of the two envelope terms has its own binomial sum. -/
theorem binomial (a b q A H : ℝ) (m : ℕ) :
    (∑ I : Finset (Fin m), a^(m-I.card) * b^I.card * (H * (A + q^I.card))) =
      H * (A*(a+b)^m + (a+b*q)^m) := by
  have hv (v : ℝ) :
      (∑ I : Finset (Fin m), v^I.card * a^(m-I.card)) = (a+v)^m := by
    simpa only [powerset_univ,card_univ,Fintype.card_fin,add_comm v a]
      using sum_pow_mul_eq_add_pow v a (univ : Finset (Fin m))
  rw [← hv b,← hv (b*q),mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [mul_pow]
  ring

/-- SM Eq. two given the prescribed whole-block estimates. -/
theorem two (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBY : Disjoint B Y) (hi : i ∉ Y)
    (hu : CompactRate M r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (V : Fin m → Finset (Site L))
    (hV : ∀ j, V j ⊆ Y \ E) (hpos : ∀ j, 0 < (V j).card)
    (hM : ∀ j, (V j).card ≤ M) (hdis : ∀ j k, j ≠ k → Disjoint (V j) (V k))
    {A H q : ℝ}
    (hwhole : ∀ I : Finset (Fin m), F σ d W B Y i (E ∪ I.biUnion V) ≤ H*(A+q^I.card)) :
    average (F σ d W B Y i) E V ≤
      H * (A*(1-η + η/r)^m + (1-η + η/r*q)^m) := by
  refine (powerset hσ hL hd W hBY hi hu hr hη hη' V hV hpos hM hdis).trans ?_
  rw [← binomial]
  exact sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hwhole I)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hη') _) (pow_nonneg (div_nonneg hη hr.le) _))

end
end Paper.NewBand
