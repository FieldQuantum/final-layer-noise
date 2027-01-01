import Paper.BandFlags
import Paper.WholeCostPhysical

/-!
# S4. Whole losses, centered records, and the two-bit examples

The probability bound is stated for any finite disjoint family of blocks.
Its exact mass formula and union bound include the two endpoint rates.
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset FinalLayer Paper.Sampler Paper.Empirical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {γ : ℝ}

theorem block_mass (γ : ℝ) (U : Finset V) :
    (∑ S : Finset V, if U ⊆ S then maskWeight γ S else 0) = γ ^ U.card := by
  have he (S : Finset V) :
      BandFlags.flags (fun x : ↥U => x.val) S = (fun _ => true) ↔ U ⊆ S := by
    simp [funext_iff, BandFlags.flags, Finset.subset_iff]
  simpa only [he,if_true,prod_const,card_univ,Fintype.card_coe] using
    BandFlags.maskWeight_flags γ (fun x : ↥U => x.val) Subtype.val_injective (fun _ => true)

variable {I : Type} {F : Finset I} {U : I → Finset V}

theorem whole_loss (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hd : Set.PairwiseDisjoint ↑F U) (hu : ∀ i ∈ F, 2 ≤ (U i).card) :
    (∑ S : Finset V, if ∃ i ∈ F, U i ⊆ S then maskWeight γ S else 0) ≤
      Fintype.card V * γ^2 := by
  have hm (S : Finset V) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)
  have ht : F.card ≤ Fintype.card V := by
    have hle := card_le_univ (F.biUnion U)
    rw [card_biUnion hd] at hle
    exact (show F.card ≤ ∑ i ∈ F, (U i).card by
      simpa using sum_le_sum (s := F) (f := fun _ => 1) (g := fun i => (U i).card)
        (fun i hi => (show 1 ≤ (U i).card from (by decide : 1 ≤ 2).trans (hu i hi)))).trans hle
  calc
    _ ≤ ∑ S : Finset V, ∑ i ∈ F, if U i ⊆ S then maskWeight γ S else 0 := by
      refine sum_le_sum fun S _ => ?_
      split
      · next h =>
          obtain ⟨i,hi,hs⟩ := h
          exact (show maskWeight γ S = if U i ⊆ S then maskWeight γ S else 0 by
            rw [if_pos hs]).trans_le (single_le_sum
              (f := fun j => if U j ⊆ S then maskWeight γ S else 0)
              (fun _ _ => ite_nonneg (hm S) le_rfl) hi)
      · exact sum_nonneg (fun _ _ => ite_nonneg (hm S) le_rfl)
    _ = ∑ i ∈ F, γ ^ (U i).card := by rw [sum_comm]; simp_rw [block_mass]
    _ ≤ ∑ _i ∈ F, γ ^ 2 := sum_le_sum fun i hi => pow_le_pow_of_le_one h₀ h₁ (hu i hi)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)

theorem fixed_budget {K : ℝ} (hn : 0 < Fintype.card V) (hK : 0 ≤ K)
    (hk : K ≤ Fintype.card V)
    (hd : Set.PairwiseDisjoint ↑F U) (hu : ∀ i ∈ F, 2 ≤ (U i).card) :
    (∑ S : Finset V, if ∃ i ∈ F, U i ⊆ S then maskWeight (K / Fintype.card V) S else 0) ≤
      K^2 / Fintype.card V := by
  have h : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  refine (whole_loss (div_nonneg hK h.le) ((div_le_one h).mpr hk) hd hu).trans_eq ?_
  field_simp
  ring

variable {p : (V → Bool) → ℝ} {B Y : Finset V}

theorem spin_zero (i : V) {x : V → Bool} (hz : marginalOn p B x = 0) :
    condSpinOn p B i x = 0 := by
  norm_num [condSpinOn,condFalseOn,hz]

theorem signed_record (hp : ∀ x, 0 ≤ p x) (hBY : Disjoint B Y)
    (i : V) (b : ↥B → Bool) (y : ↥Y → Bool) :
    let z := padPair B Y b y
    let q := marginalOn p (B ∪ Y) z
    residualTable p B Y i b y =
      -2*q*(condBitOn p (B ∪ Y) i z true - condBitOn p B i z true) ∧
    residualTable p B Y i b y =
      q*(condSpinOn p (B ∪ Y) i z - condSpinOn p B i z) := by
  have he := WholeCost.signed_entry hp hBY i b y
  rw [bit_residual_eq] at he
  dsimp only at he ⊢
  rw [bit_spin,bit_spin]
  constructor <;> linarith only [he]

theorem after_loss (hp : ∀ x, 0 ≤ p x) (hBY : Disjoint B Y)
    (E : Finset V) (i : V) (b : ↥B → Bool) (y : ↥(Y \ E) → Bool) :
    let z := padPair B (Y \ E) b y
    sumOut E (residualTable p B Y i) b y = marginalOn p (B ∪ (Y \ E)) z *
      (condSpinOn p (B ∪ (Y \ E)) i z - condSpinOn p B i z) := by
  rw [sumOut_residualTable]
  exact (signed_record hp (hBY.mono_right sdiff_subset) i b y).2

theorem row_centered (hp : ∀ x, 0 ≤ p x) (hBY : Disjoint B Y)
    (i : V) (b : ↥B → Bool) :
    (∑ y, residualTable p B Y i b y) = 0 := by
  have h := after_loss hp hBY Y i b (fun _ => false)
  have hn (v : ↥(Y \ Y)) : False := (mem_sdiff.mp v.property).2 (mem_sdiff.mp v.property).1
  dsimp only at h
  unfold sumOut at h
  rw [Finset.filter_true_of_mem (fun _ _ v => (hn v).elim)] at h
  rw [show B ∪ (Y \ Y) = B by simp,sub_self,mul_zero] at h
  exact h

omit [Fintype V] in
/-- Losing an additional batch after the first loss is the same as a
single marginalization on the union. -/
theorem sumOut_union (E D : Finset V)
    (h : (↥B → Bool) → (↥Y → Bool) → ℝ) (b : ↥B → Bool)
    (y : ↥(Y \ (E ∪ D)) → Bool) :
    let y' := fun v : ↥((Y \ E) \ D) => y ⟨v.val,by
      simpa only [mem_sdiff,mem_union,not_or,and_assoc] using v.property⟩
    sumOut D (sumOut E h) b y' = sumOut (E ∪ D) h b y := by
  let incl (v : ↥(Y \ (E ∪ D))) : ↥((Y \ E) \ D) := ⟨v.val,by
    simpa only [mem_sdiff,mem_union,not_or,and_assoc] using v.property⟩
  intro y'
  unfold sumOut
  rw [← sum_biUnion]
  · apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_biUnion,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,hw⟩ v
      exact (hw ⟨v.val,sdiff_subset (incl v).property⟩).trans (hu (incl v))
    · intro hw
      exact ⟨fun v => w ⟨v.val,sdiff_subset v.property⟩,fun v => hw ⟨v.val,by
        simpa only [mem_sdiff,mem_union,not_or,and_assoc] using v.property⟩,fun _ => rfl⟩
  · intro u _ v _ hne
    refine disjoint_left.mpr fun w hu hv => hne (funext fun x => ?_)
    exact ((mem_filter.mp hu).2 x).symm.trans ((mem_filter.mp hv).2 x)

def matrix (u v : Bool) : ℝ :=
  if u then if v then 0.02 else -0.06 else if v then -0.08 else 0.12

def realize (h : Bool → Bool → ℝ) (s u v : Bool) : ℝ :=
  (1/4 + signBit s * h u v) / 2

theorem two_bit_distribution (h : Bool → Bool → ℝ)
    (ht : ∀ u v, |h u v| ≤ 1/4) (hz : ∑ u, ∑ v, h u v = 0) :
    (∀ s u v, 0 ≤ realize h s u v) ∧
    (∑ u, ∑ v, ∑ s, realize h s u v) = 1 ∧
    (∀ u v, (∑ s, realize h s u v) = 1/4) ∧
    (∑ u, ∑ v, ∑ s, signBit s * realize h s u v) = 0 ∧
    (∀ u v, (∑ s, signBit s * realize h s u v) = h u v) := by
  have ht₁ (u v : Bool) : (∑ s, realize h s u v) = 1/4 := by
    simp [Fintype.sum_bool,realize,signBit]; ring
  have ht₂ (u v : Bool) : (∑ s, signBit s * realize h s u v) = h u v := by
    simp [Fintype.sum_bool,realize,signBit]; ring
  refine ⟨?_,by simp_rw [ht₁]; norm_num [Fintype.sum_bool],ht₁,by simpa only [ht₂] using hz,ht₂⟩
  intro s u v
  have ht' := abs_le.mp (ht u v)
  cases s <;> simp only [realize,signBit,Bool.false_eq_true,↓reduceIte] <;> linarith

theorem two_bit_example :
    (∀ u v, |matrix u v| ≤ 1/4) ∧
    (∑ v, matrix false v) = 0.04 ∧ (∑ v, matrix true v) = -0.04 ∧
    (∑ u, matrix u false) = 0.06 ∧ (∑ u, matrix u true) = -0.06 ∧
    (∑ u, ∑ v, |matrix u v|) = 0.28 ∧ (∑ v, |∑ u, matrix u v|) = 0.12 ∧
    (∑ u, |∑ v, matrix u v|) = 0.08 ∧ (∑ u, ∑ v, matrix u v) = 0 := by
  norm_num [Bool.forall_bool,Fintype.sum_bool,matrix,abs_of_nonneg,abs_of_nonpos]

theorem diagonal_example (t : ℝ) :
    let h := fun u v : Bool => if u = v then signBit u*t else 0
    (∑ u, ∑ v, |h u v|) = 2 * |t| ∧ (∑ v, |∑ u, h u v|) = 2 * |t| ∧
    (∑ u, |∑ v, h u v|) = 2 * |t| ∧ (∑ u, ∑ v, h u v) = 0 := by
  simp [Fintype.sum_bool,signBit,two_mul]

theorem fractional_reduction {a d f α η r : ℝ} (hr : 0 < r) (hα : α < r)
    (he : 0 < η) (h : f ≤ (1-η)*a + η/r*d) (hd : d ≤ α*a) :
    0 < η*(1-α/r) ∧ f ≤ (1-η*(1-α/r))*a := by
  refine ⟨mul_pos he (sub_pos.mpr ((div_lt_one hr).mpr hα)),?_⟩
  exact (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))).trans_eq
    (by ring)

end
end Paper.ReviewMaskavg
