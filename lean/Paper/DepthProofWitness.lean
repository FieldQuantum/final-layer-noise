import Paper.CycleCircuitHoleGrouped

/-!
# A nontrivial two-point test on the physical group grid

Condition on every site in the first group column except two sites in
opposite end groups. The second group column supplies one unread group in
each row. This realizes a simultaneous long-distance and large-unread-set
test on every sufficiently large physical partition.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real Paper.Circuit Paper.GroupOrder Paper.CycleCircuit
open scoped Classical
noncomputable section

variable {L N D : ℕ}

/-- The elementary exponential tail already applies to a grid with 80
groups per side, well below the first S11 tiling size. -/
theorem hole_decay (hN : 80 ≤ N) :
    144 * holeFactor N (N-1) N ≤ exp (-(N:ℝ)/2) := by
  have hx : (80:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ (by linarith)
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hbig : (65536:ℝ) ≤ exp 16 := by
    have he := pow_le_pow_left₀ (by norm_num) h₂ 16
    rw [← exp_nat_mul] at he
    norm_num at he
    exact he
  have hq : (N:ℝ)^2 / 64 ≤ exp ((N:ℝ)/4) := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)/8)
      (show (N:ℝ)/8 ≤ exp ((N:ℝ)/8) by linarith [add_one_le_exp ((N:ℝ)/8)]) 2
    rw [← exp_nat_mul, show ((2:ℕ):ℝ) * ((N:ℝ)/8) = (N:ℝ)/4 by push_cast; ring] at he
    convert he using 1
    ring
  have hc : 144 * ((N:ℝ)^2 + 1) ≤ exp ((N:ℝ)/2-2) := by
    have he := mul_le_mul hbig hq (by positivity) (exp_pos _).le
    rw [← exp_add] at he
    apply le_trans _ (he.trans (exp_le_exp.mpr (by linarith : 16+(N:ℝ)/4 ≤ (N:ℝ)/2-2)))
    linarith
  rw [holeFactor,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  calc
    _ ≤ 144 * (exp 1 * ((N:ℝ)^2 * exp (-((N:ℝ)-1)) + exp (-((N:ℝ)-1)))) := by
        gcongr
        linarith
    _ = (144 * ((N:ℝ)^2 + 1)) * (exp 1 * exp (-((N:ℝ)-1))) := by ring
    _ ≤ exp ((N:ℝ)/2-2) * (exp 1 * exp (-((N:ℝ)-1))) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (-(N:ℝ)/2) := by rw [← exp_add,← exp_add]; congr 1; ring


def secondColumn (N : ℕ) : Labels := range N ×ˢ {(1:ℕ)}

def firstExcept (P : Partition L N D) (i j : Site L) : Finset (Site L) :=
  univ.filter fun x => (blockOf P x).2 = 0 ∧ x ≠ i ∧ x ≠ j

private theorem site_in_group (P : Partition L N D) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∃ x, blockOf P x = (a,b) := by
  obtain ⟨x,hx⟩ := card_pos.mp (blockSites_card_bounds P
    (show (a,b) ∈ grid N from grid_mem.mpr ⟨ha,hb⟩)).1
  exact ⟨x,(mem_filter.mp hx).2⟩

/-- The chosen endpoints and all observations use the same physical
partition as the unread groups. -/
theorem column_test (P : Partition L N D) (hN : 80 ≤ N) :
    ∃ i j : Site L,
      let F := firstExcept P i j
      let A := secondColumn N
      blockOf P i = (0,0) ∧ blockOf P j = (N-1,0) ∧
      i ≠ j ∧ i ∉ F ∧ j ∉ F ∧ F.Nonempty ∧
      A ⊆ grid N ∧ unread (blockOf P) (insert i (insert j F)) A ∧ separate A ∧
      A.card = N ∧ blockGap (blockOf P i) (blockOf P j) = N-1 := by
  obtain ⟨i,hi⟩ := site_in_group P (by omega : 0 < N) (by omega : 0 < N)
  obtain ⟨j,hj⟩ := site_in_group P (by omega : N-1 < N) (by omega : 0 < N)
  obtain ⟨k,hk⟩ := site_in_group P (by omega : 1 < N) (by omega : 0 < N)
  refine ⟨i,j,hi,hj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    rw [hi,Prod.mk.injEq] at hj
    omega
  · simp [firstExcept]
  · simp [firstExcept]
  · refine ⟨k,mem_filter.mpr ⟨mem_univ _,by rw [hk],?_,?_⟩⟩
    · rintro rfl
      rw [hk,Prod.mk.injEq] at hi
      omega
    · rintro rfl
      rw [hk,Prod.mk.injEq] at hj
      omega
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    exact grid_mem.mpr ⟨mem_range.mp ha₁,(mem_singleton.mp ha₂).trans_lt (by omega)⟩
  · apply (unread_iff _ _ _).mpr
    intro x hx hbad
    have hz : (blockOf P x).2 = 0 := by
      rcases mem_insert.mp hx with rfl | hx
      · rw [hi]
      rcases mem_insert.mp hx with rfl | hx
      · rw [hj]
      exact (mem_filter.mp hx).2.1
    exact zero_ne_one (hz.symm.trans (mem_singleton.mp (mem_product.mp hbad).2))
  · left
    intro a ha b hb hne he
    exact hne (Prod.ext he ((mem_singleton.mp (mem_product.mp ha).2).trans
      (mem_singleton.mp (mem_product.mp hb).2).symm))
  · simp [secondColumn]
  · rw [hi,hj]
    simp [blockGap,Paper.CoarseGrid.natDist]


/-- Absolute conditional covariance with a nonempty record on this grid.
The two sites and the conditioning set precede the choice of product basis. -/
theorem column_bound {σ : ℕ → Fin 4} {d : ℕ} {P : Partition L N D}
    (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d) (hN : 80 ≤ N)
    (hp : GroupCost.PairEstimate σ P d) :
    ∃ i j : Site L,
      let F := firstExcept P i j
      blockOf P i = (0,0) ∧ blockOf P j = (N-1,0) ∧
      i ≠ j ∧ i ∉ F ∧ j ∉ F ∧ F.Nonempty ∧
      (∀ W, specialCov σ L d W F i j ≤ exp (-(N:ℝ)/2)) ∧ exp (-(N:ℝ)/2) < 1 := by
  obtain ⟨i,j,hi,hj,hij,hiF,hjF,hF,hA,hu,hs,hc,hgap⟩ := column_test P hN
  refine ⟨i,j,hi,hj,hij,hiF,hjF,hF,?_,?_⟩
  · intro W
    apply (special_hole_grouped hσ hd hp W _ _ _ _ hij hiF hjF hA hu hs).1.trans
    rw [hgap,hc]
    exact hole_decay hN
  · have hx : (80:ℝ) ≤ N := by exact_mod_cast hN
    exact exp_lt_one_iff.mpr (by linarith)

end
end Paper.DepthProof
