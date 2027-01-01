import Paper.ReleaseRowsGeometry
import Paper.LiteralScaleMask
import Paper.MaskAverageLaw

/-!
# The physical mask, retained window and conditional row law

At one retained target the observed set B consists only of retained
sites in its physical window. Conditioning on this information leaves
future sites free. We first identify joint masses, then divide only
for observations of positive mass. The distribution is computed before
the number of selected witnesses is capped.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows
open Finset FinalLayer
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.BandFlags
open Paper.SingleSiteConcrete (maskWeightOn patternWeight chosenBlocks succRows)
open Paper.MainTheorems (maskWeight_split maskWeightOn_sum_one)
noncomputable section

variable {L N D w : ℕ} {G : Partition L N D} {i : Site L} {γ : ℝ}
  {B : Finset (Site L)}

/-- Restrict the full mask to X. The complementary mask is summed
without further constraints, including when the fixed slice has mass 0. -/
theorem slice {X R : Finset (Site L)} (hR : R ⊆ X) (γ : ℝ)
    (f : Finset (Site L) → ℝ) :
    (∑ S : Finset (Site L), if S ∩ X = R then maskWeight γ S * f S else 0) =
      maskWeightOn X γ R * ∑ T ∈ (univ \ X).powerset,
        maskWeightOn (univ \ X) γ T * f (T ∪ R) := by
  have aux := maskWeight_split X γ (fun S => if S ∩ X = R then f S else 0)
  simp only [mul_ite,mul_zero] at aux
  rw [aux,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have he (P : Finset (Site L)) (hP : P ∈ X.powerset) : (T ∪ P) ∩ X = P := by
    ext x
    have ht : x ∈ T → x ∉ X := fun hx => (mem_sdiff.mp (mem_powerset.mp hT hx)).2
    have hp : x ∈ P → x ∈ X := fun hx => mem_powerset.mp hP hx
    simp only [mem_union,mem_inter]
    tauto
  rw [sum_eq_single_of_mem R (mem_powerset.mpr hR),he R (mem_powerset.mpr hR),
    if_pos rfl,mul_left_comm]
  intro P hP hne
  rw [he P hP,if_neg hne]

/-- Joint flag statistic at any fixed restriction of the exterior mask.
This applies both to all of the exterior (SM S4) and to the smaller
observation consisting of the target and its physical window (Methods). -/
theorem slice_flags (J : Picks G w i) {X R : Finset (Site L)} (hR : R ⊆ X)
    (hX : Disjoint X (oldOf w i)) (γ : ℝ)
    (g : (Fin (count G w i) × Fin N → Bool) → ℝ) :
    (∑ S : Finset (Site L), if S ∩ X = R then
      maskWeight γ S * g (flags (rep J) S) else 0) =
      maskWeightOn X γ R * ∑ pat, patternWeight γ pat * g pat := by
  have hn (p) : rep J p ∉ X := fun hx =>
    disjoint_left.mp hX hx (blocks_old G w i p (J p).property)
  have hu (T : Finset (Site L)) : flags (rep J) (T ∪ R) = flags (rep J) T := by
    funext p
    have hr : rep J p ∉ R := fun hx => hn p (hR hx)
    simp [flags,hr]
  rw [slice hR γ (fun S => g (flags (rep J) S))]
  simp_rw [hu]
  rw [maskWeightOn_flags γ (univ \ X) (rep J)
    (fun p => mem_sdiff.mpr ⟨mem_univ _,hn p⟩) (rep_injective J) g]

/-- Joint expectation on the exact event described in the main text.
S is the set of losses and B is the set of retained window sites. -/
def joint (γ : ℝ) (w : ℕ) (i : Site L) (B : Finset (Site L))
    (f : Finset (Site L) → ℝ) : ℝ :=
  ∑ S : Finset (Site L), if i ∉ S ∧ retainedWindow (univ \ S) w i = B then
    maskWeight γ S * f S else 0

theorem observation_iff (hB : B ⊆ windowOf w i) (S : Finset (Site L)) :
    i ∉ S ∧ retainedWindow (univ \ S) w i = B ↔
      S ∩ insert i (windowOf w i) = windowOf w i \ B := by
  have hi : i ∉ windowOf w i := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i h)
  constructor
  · rintro ⟨hs,rfl⟩
    ext x
    by_cases hx : x = i
    · simp [hx,hs,hi]
    · simp [hx,retainedWindow]
      tauto
  · intro h
    constructor
    · intro hs
      have hm : i ∈ S ∩ insert i (windowOf w i) := mem_inter.mpr ⟨hs,mem_insert_self _ _⟩
      rw [h] at hm
      exact hi (mem_sdiff.mp hm).1
    · ext x
      have hs := Finset.ext_iff.mp h x
      have hb : x ∈ B → x ∈ windowOf w i := fun hx => hB hx
      simp only [retainedWindow,mem_sdiff,mem_inter,mem_insert,mem_univ,true_and] at hs ⊢
      tauto

/-- The denominator of the conditional expectation is itself obtained
by summing over the entire mask space. -/
theorem observation_mass (hB : B ⊆ windowOf w i) (γ : ℝ) :
    joint γ w i B (fun _ => 1) =
      γ^(windowOf w i \ B).card * (1-γ)^(B.card+1) := by
  have hi : i ∉ windowOf w i := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i h)
  have hs : windowOf w i \ B ⊆ insert i (windowOf w i) :=
    sdiff_subset.trans (subset_insert _ _)
  unfold joint
  simp_rw [observation_iff hB]
  rw [slice hs γ (fun _ => 1)]
  simp only [mul_one,maskWeightOn_sum_one]
  rw [maskWeightOn,if_pos hs,card_insert_of_not_mem hi]
  have hc := card_le_card hB
  rw [card_sdiff hB,show (windowOf w i).card+1 - ((windowOf w i).card - B.card) = B.card+1 by omega]

/-- Positive precisely on the compatible windows. At zero loss the
only compatible window is the full one. At unit loss no target survives. -/
theorem observation_pos (hB : B ⊆ windowOf w i) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    0 < joint γ w i B (fun _ => 1) ↔ γ < 1 ∧ (0 < γ ∨ B = windowOf w i) := by
  rw [observation_mass hB]
  rcases h₁.eq_or_lt with h | h
  · simp [h]
  have hp := sub_pos.mpr h
  rcases h₀.eq_or_lt with he | he
  · subst γ
    by_cases hb : B = windowOf w i
    · simp [hb]
    · have hn : (windowOf w i \ B).card ≠ 0 := by
        intro H
        exact hb (Subset.antisymm hB (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp H)))
      simp [zero_pow hn,hb]
  · exact iff_of_true (mul_pos (pow_pos he _) (pow_pos hp _)) ⟨h,Or.inl he⟩

theorem joint_flags (J : Picks G w i) (hB : B ⊆ windowOf w i) (γ : ℝ)
    (g : (Fin (count G w i) × Fin N → Bool) → ℝ) :
    joint γ w i B (fun S => g (flags (rep J) S)) =
      joint γ w i B (fun _ => 1) * ∑ pat, patternWeight γ pat * g pat := by
  have hd : Disjoint (insert i (windowOf w i)) (oldOf w i) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_insert.mp hx with rfl | hw
    · exact not_mem_pastOf _ (mem_sdiff.mp hy).1
    · exact (mem_sdiff.mp hy).2 hw
  have hs : windowOf w i \ B ⊆ insert i (windowOf w i) :=
    sdiff_subset.trans (subset_insert _ _)
  unfold joint
  simp_rw [observation_iff hB]
  rw [slice_flags J hs hd γ g,slice hs γ (fun _ => 1)]
  simp only [mul_one,maskWeightOn_sum_one]

/-- Independent uniform draws in the product of actual blocks, followed
by conditioning the loss mask on the retained target and its window. -/
def conditional (G : Partition L N D) (γ : ℝ) (w : ℕ) (i : Site L)
    (B : Finset (Site L)) (f : Picks G w i → Finset (Site L) → ℝ) : ℝ :=
  ((∑ J, joint γ w i B (f J)) / Fintype.card (Picks G w i)) /
    joint γ w i B (fun _ => 1)

/-- Full product law. Tests may depend on all positions as well as
all flags, so position-dependent selection remains visible. -/
theorem conditional_flags (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1))
    (f : Picks G w i → (Fin (count G w i) × Fin N → Bool) → ℝ) :
    conditional G γ w i B (fun J S => f J (flags (rep J) S)) =
      (∑ J, ∑ pat, patternWeight γ pat * f J pat) / Fintype.card (Picks G w i) := by
  unfold conditional
  simp_rw [fun J => joint_flags J hB γ (f J)]
  rw [← mul_sum,mul_div_assoc,mul_div_cancel_left₀ _ hm.ne']

/-- The indicators of all eligible rows are independent with identical
success probability, with their identities preserved. -/
theorem conditional_rows (G : Partition L N D) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (g : Finset (Fin (count G w i)) → ℝ) :
    conditional G γ w i B (fun J S => g (succRows (flags (rep J) S))) =
      ∑ A : Finset (Fin (count G w i)), maskWeight (1-(1-γ)^N) A * g A := by
  rw [conditional_flags G hB hm (fun _ pat => g (succRows pat))]
  have hn : (Fintype.card (Picks G w i) : ℝ) ≠ 0 := by
    haveI := picks_nonempty G w i
    exact_mod_cast Fintype.card_ne_zero
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hn,LiteralScale.row_law]

end
end Paper.ReleaseRows
