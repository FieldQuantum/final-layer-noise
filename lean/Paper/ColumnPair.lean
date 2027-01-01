import Paper.LocalEstimateConcrete

/-!
# Two-point estimate for unread blocks in distinct columns

The separation witness `meets p C` visits both coordinates of `p`. Counting the
second coordinates therefore works even when all unread blocks lie in one row.
The circuit, the order of its gates and the marked boundary are unchanged.
-/

set_option autoImplicit false
namespace Paper.ColumnPair

open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.LightCone Paper.FixedInterfaces
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
noncomputable section

section Counting
variable {D W P : Finset Point}

/-- Each distinct column in the hole set contributes at least one site to the support. -/
theorem holes_support (hw : W ∈ family D (truth (holesEvent P)))
    (hP : Set.InjOn Prod.snd (↑P : Set Point)) :
    P.card ≤ W.card ∧ blanket touch W (fun C => ∃ p ∈ P, meets p C) := by
  have hmono : ∀ X Y, X ⊆ Y → holesEvent P X → holesEvent P Y := by
    intro X Y h h₀ p hp
    obtain ⟨C,hc,hh⟩ := h₀ p hp
    exact ⟨C,hc.trans h,hh⟩
  have hw' : holesEvent P W := by
    by_contra hn
    apply (mem_filter.mp hw).2
    apply sum_eq_zero
    intro T ht
    have ht' : ¬holesEvent P T := fun h => hn (hmono T W (mem_powerset.mp ht) h)
    simp [truth,ht']
  constructor
  · have hh : P.image Prod.snd ⊆ W.image Prod.snd := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨C,hc,_,h⟩ := hw' p hp
      exact (show C.image Prod.snd ⊆ W.image Prod.snd from image_mono Prod.snd hc) h.2
    rw [← card_image_of_injOn hP]
    exact (card_le_card hh).trans card_image_le
  · intro x hx
    obtain ⟨T,ht,ht',hn⟩ := essential hw hmono hx
    unfold holesEvent at hn
    push_neg at hn
    obtain ⟨p,hp,hp'⟩ := hn
    obtain ⟨C,hc,hi,hm⟩ := ht' p hp
    refine ⟨C,hc.trans ht,?_,hi,p,hp,hm⟩
    apply Classical.byContradiction
    intro hmiss
    exact hp' ⟨C,fun y hy => mem_erase.mpr ⟨fun e => hmiss (e ▸ hy),hc hy⟩,hi,hm⟩

/-- Column version of `FinalLayer.bound_holes`, with the same exponential rate. -/
theorem bound_holes (D P : Finset Point) (hP : Set.InjOn Prod.snd (↑P : Set Point)) :
    partitionZ D (truth (holesEvent P)) (activity^2) ≤ exp (-(1:ℝ)*P.card) := by
  classical
  let F := family D (truth (holesEvent P))
  let Q := fun C : Finset Point => ∃ p ∈ P, meets p C
  let L := animals D Q
  have hm : ∀ A B : Finset Point, A ⊆ B → Q A → Q B := by
    rintro A B h ⟨p,hp,ha,hb⟩
    exact ⟨p,hp,image_mono Prod.fst h ha,image_mono Prod.snd h hb⟩
  have hu := family_mass D Q hm F (fun _ h =>
    ⟨mem_powerset.mp (mem_filter.mp h).1,(ColumnPair.holes_support h hP).2⟩) activity_pos.le
  have hv : (∑ C ∈ L, activity^C.card) ≤ (P.card:ℝ) := by
    have he := sum_cover L P (fun C => activity^C.card) (fun C p => meets p C)
      (fun _ _ => pow_nonneg activity_pos.le _) (fun _ h => (animals_mem.mp h).2.2)
    apply he.trans
    have h₁ (p : Point) : (∑ C ∈ L with meets p C, activity^C.card) ≤ 1 := by
      apply anchor_mass D p
      intro C hc
      obtain ⟨h,hc'⟩ := mem_filter.mp hc
      exact ⟨(animals_mem.mp h).1,(animals_mem.mp h).2.1,hc'⟩
    exact (sum_le_sum (fun p _ => h₁ p)).trans (by simp)
  have hx := hu.trans (exp_le_exp.mpr hv)
  have hz : exp (-(1:ℝ)*P.card) = exp (-2*P.card)*exp (P.card:ℝ) := by
    rw [← exp_add]; congr 1; ring
  rw [hz]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro W hw
  rw [sq,mul_pow]
  exact mul_le_mul_of_nonneg_right (activity_tail (ColumnPair.holes_support hw hP).1)
    (pow_nonneg activity_pos.le _)

end Counting

section Geometry
variable {I Ω : Type*} [DecidableEq I] {N R : ℕ} {P : Finset Point}
variable {block : I → Point} {B : Finset I → Finset Point}

/-- A layout with column injectivity as its only uniqueness requirement. -/
structure ColumnLayout (block : I → Point) (N R : ℕ) (P : Finset Point)
    (B : Finset I → Finset Point) (i j : I) : Prop where
  inside : ∀ x, block x ∈ grid N
  holes : P ⊆ grid N
  unread : ∀ x, block x ∉ P
  distinct : Set.InjOn Prod.snd (↑P : Set Point)
  distance : spanAtLeast (block i) (block j) R
  marked : ∀ S, markedBoundary (grid N) (S.image block) (B S)

omit [DecidableEq I] in
theorem cut_from_grid {i j : I} (L : ColumnLayout block N R P B i j) (V : Finset I)
    (he : cover (fun S => truth (largeEvent R) (B S))
      (fun S => truth (holesEvent P) (B S)) V ≠ 1) :
    i ∉ endpointPart block j V ∧ (j ∈ V → j ∈ endpointPart block j V) := by
  classical
  refine ⟨?_,fun h => mem_filter.mpr ⟨h,fun _ _ => Iff.rfl⟩⟩
  intro hi
  obtain ⟨hi,hij⟩ := mem_filter.mp hi
  have hs : V.image block ⊆ grid N := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact L.inside x
  have hp : P ⊆ grid N \ V.image block := by
    intro y hy
    refine mem_sdiff.mpr ⟨L.holes hy,?_⟩
    intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact L.unread x hy
  have hj : block j ∈ V.image block :=
    (hij (fun y => y ∈ V.image block) (fun _ ha _ hb _ => iff_of_true ha hb)).mpr (mem_image_of_mem block hi)
  have hd := separation (mem_image_of_mem block hi) hj hs
    (fun f hf => (hij f hf).symm) L.distance hp (L.marked V)
  apply he
  dsimp only [cover]
  rcases hd with h | h
  · rw [(truth_iff _ _).mpr h]; ring
  · rw [(truth_iff _ _).mpr h]; ring

variable [Fintype I] [MeasurableSpace Ω]

theorem pair_of_joint {ν : Measure Ω} {m : Ω → Finset I → ℝ} {i j : I}
    (L : ColumnLayout block N R P B i j) (hf : ∀ u, LocalMoments block (m u))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ exp (-49))
    (J : Joint ν m i j (grid N) B q)
    {a b c d : Ω → ℝ} (hp : ∀ u, 0 ≤ a u ∧ 0 ≤ b u ∧ 0 ≤ c u ∧ 0 ≤ d u)
    (hw : ∀ u, (∑ S, m u S) = 4*a u ∧ (∑ S, m u S * walshSign j S) = 4*b u ∧
      (∑ S, m u S * walshSign i S) = 4*c u ∧
      (∑ S, m u S * walshSign i S * walshSign j S) = 4*d u)
    {e : ℝ} (hu : e ≤ 1)
    (hd : e = ∫ u, 4 * |det4 (a u) (b u) (c u) (d u)| /
      mass (a u) (b u) (c u) (d u) ∂ν) :
    e ≤ 16 * exp 1 * ((N:ℝ)^2 * exp (-(1:ℝ)*R) + exp (-(1:ℝ)*P.card)) := by
  have hz : 2*q ≤ (activity^2)^2 := by
    have h₀ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply (mul_le_mul h₀ hq' hq (exp_pos _).le).trans
    rw [← exp_add,activity,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    norm_num
  have hq₁ : q ≤ 1 := hq'.trans (exp_le_one_iff.mpr (by norm_num))
  let G := truth (largeEvent R)
  let H := truth (holesEvent P)
  have hG := boolean_cost J hq hq₁ (sq_nonneg activity) hz G (truth_bound _)
  have hH := boolean_cost J hq hq₁ (sq_nonneg activity) hz H (truth_bound _)
  have hK := overlap_cost J hq hq₁ (sq_nonneg activity) hz G H (truth_bound _) (truth_bound _)
  have hu' : 0 ≤ partitionZ (grid N) G (activity^2) := sum_nonneg fun _ _ => by positivity
  exact pair_of_cost i j hp hw (fun S => G (B S)) (fun S => H (B S)) (endpointPart block j)
    (fun u V h => ⟨(ColumnPair.cut_from_grid L V h).1,(ColumnPair.cut_from_grid L V h).2,separated_moments j (hf u) V⟩)
    (J.integrable _) (J.integrable _) (J.integrable _) hu' hG hH hK
    (by norm_num : (0:ℝ)<1) (bound_large N R) (ColumnPair.bound_holes _ _ L.distinct) hu hd

end Geometry

/-- Apply the column estimate to the repaired rectangle interface. -/
theorem strict_local_pair {Ω I X : Type} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] [DecidableEq X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {N R : ℕ} {B : Finset I → Labels} {block : I → Point} {P : Labels} {i j : I}
    (L : ColumnLayout block N R P B i j)
    (p : Ω → (I → Bool) → ℝ) (z : Ω → I → Bool)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, LocalMoments block (walsh (p u)))
    (hm : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S))
    (h : StrictLayerBoxes ν (fun u => signedWalsh (p u) (z u)) i j N B X) :
    pairMean ν p z i j ≤ 16 * exp 1 * ((N : ℝ) ^ 2 * exp (-(1 : ℝ) * R) + exp (-(1 : ℝ) * P.card)) := by
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (hp u y)) (by norm_num)
  have hu : pairMean ν p z i j ≤ 1 := by
    apply le_trans _ hn.le
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hmi (Filter.Eventually.of_forall ?_)
    · intro u; dsimp only
      apply mul_nonneg _ (abs_nonneg _)
      unfold cellEntries mass
      exact add_nonneg (add_nonneg (add_nonneg (he _ _) (he _ _)) (he _ _)) (he _ _)
    · intro u; dsimp only [cellEntries]
      exact weighted_le (he u _) (he u _) (he u _) (he u _)
  apply ColumnPair.pair_of_joint L (fun u => signed_local (hf u) (z u)) (exp_pos _).le le_rfl
    (strict_joint_of_boxes h hm) (hw := fun u => four_values (p u) (z u) i j)
    (hp := fun u => ⟨he u _, he u _, he u _, he u _⟩) hu
  unfold pairMean cellEntries
  simp_rw [weighted_cov]

open scoped Classical

private lemma marginalDist_localMoments {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M_sites : Finset (Site L)) (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    LocalMoments (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1)
      (walsh (marginalDist L d M_sites U)) := by
  have hfull := circuit_block_localMoments hd hN U
  intro A B hdisj
  rw [walsh_marginalDist, walsh_marginalDist, walsh_marginalDist, Finset.image_union]
  refine hfull (A.image Subtype.val) (B.image Subtype.val) ?_
  intro x hx y hy
  rcases mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases mem_image.mp hy with ⟨b, hb, rfl⟩
  exact hdisj a ha b hb

/-- The S4 bound for actual Haar circuits with unread coarse blocks in distinct columns. -/
theorem concrete_two_point_estimate :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L R : ℕ), 1 ≤ N_of_Ld L d →
      ∀ (M_sites : Finset (Site L)) (i₀ j₀ : {x : Site L // x ∈ M_sites}) (P : Labels),
        P ⊆ grid (N_of_Ld L d) →
        (∀ x : {x : Site L // x ∈ M_sites}, blockOf L d x.1 ∉ P) →
        (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 ≠ b.2) →
        spanAtLeast (blockOf L d i₀.1) (blockOf L d j₀.1) R →
        pairMean (circuitFlipMeasure L d M_sites)
          (fun u => marginalDist L d M_sites u.1) Prod.snd i₀ j₀ ≤
          16 * exp 1 * (((N_of_Ld L d : ℝ) ^ 2) * exp (-(1 : ℝ) * R) + exp (-(1 : ℝ) * P.card)) := by
  obtain ⟨d₀, hd₀16, hfeas_all⟩ := exists_d0_feasibility
  refine ⟨max d₀ 4097, le_trans hd₀16 (le_max_left _ _), ?_⟩
  intro d hd L R hN M_sites i₀ j₀ P hP hPun hPcol hspan
  have hd_d0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd16 : 16 ≤ d := le_trans hd₀16 hd_d0
  have hK8 : 8 ≤ K_of_d d :=
    le_of_lt (K_of_d_gt_of_pow4_lt (show 8 ^ 4 < d by have := le_trans (le_max_right d₀ 4097) hd; omega))
  obtain ⟨hscale_box, h9K2, halpha_pos, halpha_le, halpha_t, hfeas⟩ := hfeas_all d hd_d0
  have hPcol' : Set.InjOn Prod.snd (↑P : Set Point) := fun a ha b hb h =>
    Classical.byContradiction fun hne => hPcol a ha b hb hne h
  have hL : ColumnLayout (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1)
      (N_of_Ld L d) R P (fun S => defectBlocks L d (S.image Subtype.val)) i₀ j₀ := {
    inside := fun x => blockOf_in_grid (by omega) hN x.1
    holes := hP
    unread := hPun
    distinct := hPcol'
    distance := hspan
    marked := fun S => by
      have himg : S.image (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1) =
          (S.image Subtype.val).image (blockOf L d) := by ext v; simp
      rw [himg]
      exact defectBlocks_markedBoundary (by omega) hN (S.image Subtype.val)
  }
  have hboxes := Paper.LocalEstimateConcrete.concrete_layer_boxes hd16 hscale_box h9K2
    halpha_pos halpha_le halpha_t hfeas hK8 hN M_sites i₀ j₀
  have ⟨hmi, hmn⟩ := circuitFlip_cellEntries_mass_eq_one L d M_sites i₀ j₀
  set Ω := (Fin (circuitEdges L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)
  set p : Ω → ({x : Site L // x ∈ M_sites} → Bool) → ℝ := fun u => marginalDist L d M_sites u.1
  set z : Ω → ({x : Site L // x ∈ M_sites} → Bool) := Prod.snd
  have hp : ∀ u y, 0 ≤ p u y := fun u y => marginalDist_nonneg L d M_sites u.1 y
  have hlocal : ∀ u, LocalMoments (fun x : {x : Site L // x ∈ M_sites} => blockOf L d x.1) (walsh (p u)) :=
    fun u => marginalDist_localMoments (by omega) hN M_sites u.1
  have hstat : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S) := circuitSignedWalsh_stat L d M_sites
  exact ColumnPair.strict_local_pair hL p z hp hmi hmn hlocal hstat hboxes

/-- A nontrivial instance for every sufficiently large depth. Leave a full row
of 32 coarse blocks unread and measure every site in the other 31 rows. The
bound for the indicated pair is strictly below the elementary bound of one. -/
theorem same_row_witness : ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀,
    let L := 32 * (20 * d * K_of_d d)
    let M := univ.filter fun x : Site L => (blockOf L d x).1 ≠ 0
    ∃ i j : ↥M, blockOf L d i.1 = (1,0) ∧ blockOf L d j.1 = (31,0) ∧
        pairMean (circuitFlipMeasure L d M) (fun u => marginalDist L d M u.1) Prod.snd i j < 1 := by
  obtain ⟨d₀, hh, hall⟩ := Paper.ColumnPair.concrete_two_point_estimate
  refine ⟨d₀, hh, ?_⟩
  intro d hd L M
  have hd1 : 1 ≤ d := by omega
  have hK := K_of_d_pos hd1
  have hN : N_of_Ld L d = 32 := by
    unfold N_of_Ld L
    exact Nat.mul_div_cancel _ (by positivity)
  have hN₁ : 1 ≤ N_of_Ld L d := by omega
  have hit : ∀ t : ℕ, t ≠ 0 → t < 32 → ∃ i : ↥M, blockOf L d i.1 = (t,0) := by
    intro t ht h32
    have hmem : (t,0) ∈ grid (N_of_Ld L d) := grid_mem.mpr ⟨hN.symm ▸ h32, hN₁⟩
    have hpos : 0 < (blockSites L d (t,0)).card := lt_of_lt_of_le (by positivity)
      (blockSites_card_bounds hd1 hN₁ hmem).1
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    have he := (mem_filter.mp hx).2
    exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, by rw [he]; exact ht⟩⟩, he⟩
  obtain ⟨i,hi⟩ := hit 1 (by decide) (by decide)
  obtain ⟨j,hj⟩ := hit 31 (by decide) (by decide)
  refine ⟨i,j,hi,hj,?_⟩
  let P : Finset Point := ({0} : Finset ℕ) ×ˢ range 32
  have hs : P ⊆ grid (N_of_Ld L d) := by
    intro p hp
    have ⟨hr,hc⟩ := mem_product.mp hp
    rw [hN]
    exact grid_mem.mpr ⟨by rw [mem_singleton.mp hr]; decide, mem_range.mp hc⟩
  have hu : ∀ x : ↥M, blockOf L d x.1 ∉ P := fun x h =>
    (mem_filter.mp x.2).2 (mem_singleton.mp (mem_product.mp h).1)
  have hc : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 ≠ b.2 := by
    intro a ha b hb hn he
    exact hn (Prod.ext ((mem_singleton.mp (mem_product.mp ha).1).trans
      (mem_singleton.mp (mem_product.mp hb).1).symm) he)
  have hspan : spanAtLeast (blockOf L d i.1) (blockOf L d j.1) 30 := by
    rw [hi,hj]
    exact ⟨true,Or.inl (by decide)⟩
  have hpair := hall d hd L 30 hN₁ M i j P hs hu hc hspan
  apply lt_of_le_of_lt hpair
  have hcard : P.card = 32 := by simp [P]
  rw [hcard,hN]
  norm_num
  have h1 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h2 (m : ℕ) : exp 1 * exp (-(↑(m+1) : ℝ)) ≤ (2^m : ℝ)⁻¹ := by
    rw [← exp_add, show 1 + -(↑(m+1) : ℝ) = -(m : ℝ) by push_cast; ring, exp_neg,
        show exp (m : ℝ) = exp 1 ^ m by rw [← exp_nat_mul, mul_one]]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) h1 m)
  have hx := h2 29
  have hy := h2 31
  norm_num at hx hy
  linarith

end
end Paper.ColumnPair
