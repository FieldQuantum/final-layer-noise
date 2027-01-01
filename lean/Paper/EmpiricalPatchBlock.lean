import Paper.EmpiricalPatchWindow

/-!
# SM S9. Computing the window law by a single three-way split

When all physical rows lie in a run of w + 2 rows, only queries in the
last row can forget a bit. They forget exactly the first row. The product
of sitewise conditionals is the joint prefix probability times the last
row law given the middle rows. Empty rows and arbitrary masks are allowed.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch

open Finset FinalLayer Paper.Circuit Paper.Sampler
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}

def before (e : X ↪ Site L) (T : Finset X) (i : X) :=
  T.filter fun j => (rowMajor L).symm (e j) < (rowMajor L).symm (e i)

omit [Fintype X] [DecidableEq X] in
theorem before_iff (e : X ↪ Site L) (T : Finset X) (i j : X) :
    j ∈ before e T i ↔ j ∈ T ∧ (rowMajor L).symm (e j) < (rowMajor L).symm (e i) :=
  mem_filter

omit [Fintype X] [DecidableEq X] in
theorem before_map (e : X ↪ Site L) (T : Finset X) (i : X) :
    (before e T i).map e = T.map e ∩ pastOf (e i) := by
  ext a
  simp only [mem_map,before_iff,mem_inter,pastOf,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,⟨hj,h⟩,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,h⟩
  · rintro ⟨⟨j,hj,rfl⟩,h⟩
    exact ⟨j,⟨hj,h⟩,rfl⟩

private theorem row_le {i j : Site L} (h : (rowMajor L).symm j < (rowMajor L).symm i) :
    j.1.val ≤ i.1.val := by
  simp only [rowMajor,Equiv.coe_fn_symm_mk,Fin.lt_def] at h
  by_contra! hc
  have hm : (i.1.val + 1)*L ≤ j.1.val*L := Nat.mul_le_mul_right L hc
  rw [Nat.add_mul,one_mul] at hm
  have := i.2.isLt
  omega

theorem before_prod {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (x : X → Bool) :
    (∏ i ∈ T, condBitOn P (before e T i) i x (x i)) = marginalOn P T x := by
  have ha := exact_prefix_prod (embedded_nonneg e hp) (embedded_sum e hs) (T.map e)
    (L*L) le_rfl (place e x)
  have hr : place e x ∘ e = x := funext fun i => place_apply e x i
  rw [prefixSites_full,inter_univ,prod_map] at ha
  have hm : marginalOn (embedded e P) (T.map e) (place e x) = marginalOn P T x := by
    simp only [marginalOn,embedded_event,agree_embed,hr]
  rw [← hm,← ha]
  refine prod_congr rfl fun i _ => ?_
  rw [← before_map,conditional_embed,hr,place_apply]

theorem marginal_subset {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x)
    {T B : Finset X} (hB : B ⊆ T) (x : X → Bool) :
    marginalOn P T x ≤ marginalOn P B x := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp hy).2 j (hB hj)⟩

/-- A direct array formula with a guarded divisor, including zero-mass
middle strings. -/
def blockLaw (P : (X → Bool) → ℝ) (front back : Finset X) (x : X → Bool) : ℝ :=
  let m := marginalOn P (front ∩ back) x
  marginalOn P front x * (marginalOn P back x / (if 0 < m then m else 1))

private theorem patch_ratio {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x)
    (F B : Finset X) (x : X → Bool) {v : ℝ}
    (h : marginalOn P (F ∩ B) x * v = marginalOn P B x) :
    marginalOn P F x * v = blockLaw P F B x := by
  dsimp only [blockLaw]
  split_ifs with hm
  · rw [← h,mul_div_cancel_left₀ _ hm.ne']
  · have hz : marginalOn P F x = 0 :=
      le_antisymm ((marginal_subset hp inter_subset_left x).trans (le_of_not_gt hm))
        (marginalOn_nonneg hp _ _)
    simp [hz]

private theorem proposal_split {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T F B : Finset X) (w : ℕ) (z : ↥T → Bool)
    (hFT : F ⊆ T) (hrest : B \ (F ∩ B) = T \ F)
    (hFront : ∀ i ∈ F, window e T w i = before e F i)
    (hBack : ∀ i ∈ T \ F, window e T w i = before e B i)
    (hMid : ∀ i ∈ F ∩ B, before e B i = before e (F ∩ B) i) :
    proposal P e T w z = blockLaw P F B (pad T z) := by
  let x := pad T z
  let f := fun i => condBitOn P (window e T w i) i x (x i)
  have hPrefix : (∏ i ∈ F, f i) = marginalOn P F x := by
    rw [← before_prod hp hs e]
    exact prod_congr rfl fun i hi => by dsimp only [f]; rw [hFront i hi]
  have hTail : marginalOn P (F ∩ B) x * (∏ i ∈ T \ F, f i) = marginalOn P B x := by
    rw [← before_prod hp hs e B,← prod_sdiff (show F ∩ B ⊆ B from inter_subset_right),
      hrest,mul_comm,← before_prod hp hs e]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact prod_congr rfl fun i hi => by dsimp only [f]; rw [hBack i hi]
    · exact prod_congr rfl fun i hi => by rw [hMid i hi]
  change (∏ i ∈ T, f i) = blockLaw P F B x
  rw [← prod_sdiff hFT,hPrefix,mul_comm]
  exact patch_ratio hp F B x hTail

/-- A prefix includes the first through the penultimate rows, a suffix
includes the second through the last rows. These may intersect. -/
theorem proposal_block {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r + w + 1)
    (z : ↥T → Bool) :
    proposal P e T w z =
      blockLaw P (T.filter fun i => (e i).1.val ≤ r+w)
        (T.filter fun i => r < (e i).1.val) (pad T z) := by
  let F := T.filter fun i => (e i).1.val ≤ r+w
  let B := T.filter fun i => r < (e i).1.val
  have hFT : F ⊆ T := filter_subset _ _
  have hrest : B \ (F ∩ B) = T \ F := by
    ext i
    simp only [mem_sdiff,mem_inter,F,B,mem_filter]
    by_cases h : i ∈ T <;> simp [h]
    omega
  have hFront (i : X) (hi : i ∈ F) : window e T w i = before e F i := by
    have hi' := (mem_filter.mp hi).2
    ext j
    rw [window_iff,before_iff]
    constructor
    · rintro ⟨hT,hp',_⟩
      exact ⟨mem_filter.mpr ⟨hT,(row_le hp').trans hi'⟩,hp'⟩
    · rintro ⟨hF,hp'⟩
      exact ⟨hFT hF,hp',hi'.trans (Nat.add_le_add_right (hRows j (hFT hF)).1 _)⟩
  have hBack (i : X) (hi : i ∈ T \ F) : window e T w i = before e B i := by
    have ht := (mem_sdiff.mp hi).1
    have hn : ¬ (e i).1.val ≤ r+w :=
      fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨ht,h⟩)
    have hu := (hRows i ht).2
    ext j
    simp only [window_iff,before_iff,B,mem_filter]
    constructor
    · rintro ⟨hj,hp',hw⟩
      exact ⟨⟨hj,by omega⟩,hp'⟩
    · rintro ⟨⟨hj,hl⟩,hp'⟩
      exact ⟨hj,hp',by omega⟩
  have hMid (i : X) (hi : i ∈ F ∩ B) : before e B i = before e (F ∩ B) i := by
    have hi' := (mem_filter.mp (mem_inter.mp hi).1).2
    ext j
    simp only [before_iff,mem_inter]
    constructor
    · rintro ⟨hj,hp'⟩
      exact ⟨⟨mem_filter.mpr ⟨(mem_filter.mp hj).1,(row_le hp').trans hi'⟩,hj⟩,hp'⟩
    · exact fun h => ⟨h.1.2,h.2⟩
  exact proposal_split hp hs e T F B w z hFT hrest hFront hBack hMid

end
end Paper.Empirical.Patch
