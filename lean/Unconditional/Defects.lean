import Unconditional.CellGrid
import FinalLayer.Packing

/-! Dense/sparse coarse blocks, defect indicator `B_v` (SM Eq. S23),
`markedBoundary` proof for `BlockLayout`, local rectangle extraction
for mixed and sparse defective neighborhoods (SM Sec. IV.A), and
pairwise separation of rectangles coming from a `separated 5` block set. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real
noncomputable section

/-! ### 1. Coarse block neighborhoods and defect predicate -/

instance instDecidableTouch (a b : Point) : Decidable (touch a b) := by
  unfold touch; infer_instance

def blockNbhd (N : ℕ) (v : Point) : Finset Point :=
  (grid N).filter fun w => touch v w

theorem blockNbhd_card_le (N : ℕ) (v : Point) : (blockNbhd N v).card ≤ 9 := by
  let X := Ico (v.1 - 1) (v.1 + 2)
  let Y := Ico (v.2 - 1) (v.2 + 2)
  have hsub : blockNbhd N v ⊆ X ×ˢ Y := by
    intro w hw
    have ht := (mem_filter.mp hw).2
    unfold touch at ht
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  calc (blockNbhd N v).card ≤ (X ×ˢ Y).card := card_le_card hsub
    _ = X.card * Y.card := card_product X Y
    _ ≤ 3 * 3 := Nat.mul_le_mul (by simp [X]; omega) (by simp [Y]; omega)
    _ = 9 := rfl

def blockCellsK (K : ℕ) (v : Point) : Finset Point :=
  Ico (v.1 * K) ((v.1 + 1) * K) ×ˢ Ico (v.2 * K) ((v.2 + 1) * K)

theorem blockCellsK_card (K : ℕ) (v : Point) : (blockCellsK K v).card = K * K := by
  simp only [blockCellsK, card_product, Nat.card_Ico]
  rw [add_mul, one_mul, add_mul, one_mul, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

def blockOccCount (K : ℕ) (occ : Finset Point) (v : Point) : ℕ :=
  (occ ∩ blockCellsK K v).card

theorem blockOccCount_le (K : ℕ) (occ : Finset Point) (v : Point) :
    blockOccCount K occ v ≤ K * K :=
  (card_le_card inter_subset_right).trans_eq (blockCellsK_card K v)

theorem blockOccCount_union_le (K : ℕ) (A C : Finset Point) (v : Point) :
    blockOccCount K (A ∪ C) v ≤ blockOccCount K A v + blockOccCount K C v := by
  unfold blockOccCount
  rw [union_inter_distrib_right]
  exact card_union_le _ _

theorem blockOccCount_mono (K : ℕ) {A B : Finset Point} (h : A ⊆ B) (v : Point) :
    blockOccCount K A v ≤ blockOccCount K B v :=
  card_le_card (inter_subset_inter_right h)

def isDenseBlock (K : ℕ) (occ : Finset Point) (v : Point) : Prop :=
  K ^ 2 ≤ 100 * blockOccCount K occ v

instance (K : ℕ) (occ : Finset Point) (v : Point) : Decidable (isDenseBlock K occ v) :=
  inferInstanceAs (Decidable (_ ≤ _))

def isDefectBlock (N K : ℕ) (occ : Finset Point) (v : Point) : Prop :=
  v ∈ grid N ∧
    ((∃ w₁ ∈ blockNbhd N v, ∃ w₂ ∈ blockNbhd N v,
        isDenseBlock K occ w₁ ∧ ¬ isDenseBlock K occ w₂) ∨
     (¬ isDenseBlock K occ v ∧ 0 < blockOccCount K occ v))

instance (N K : ℕ) (occ : Finset Point) (v : Point) : Decidable (isDefectBlock N K occ v) := by
  unfold isDefectBlock; infer_instance

/-- Defect block set `B(S)` for a Walsh support `S ⊆ Y` (SM Eq. S23). -/
def defectSet {L : ℕ} (d : ℕ) {Y : Finset (Site L)} (S : Finset ↥Y) : Labels :=
  (grid (numBlocks L d)).filter fun v =>
    isDefectBlock (numBlocks L d) (blockSide d) (S.image fun i => siteCell L d i.1) v

theorem defectSet_subset {L : ℕ} (d : ℕ) {Y : Finset (Site L)} (S : Finset ↥Y) :
    defectSet d S ⊆ grid (numBlocks L d) :=
  filter_subset _ _

theorem mem_blockCellsK_iff {K : ℕ} (hK : 0 < K) (c v : Point) :
    c ∈ blockCellsK K v ↔ (c.1 / K, c.2 / K) = v := by
  have aux : ∀ a b : ℕ, b * K ≤ a ∧ a < (b + 1) * K ↔ a / K = b := by
    intro a b
    constructor
    · rintro ⟨h1, h2⟩; exact Nat.div_eq_of_lt_le h1 h2
    · intro h; subst h
      have h1 := Nat.div_add_mod a K
      have h2 := Nat.mod_lt a hK
      have hc : a / K * K = K * (a / K) := mul_comm _ _
      constructor
      · rw [hc]; exact Nat.le.intro h1
      · rw [add_mul, one_mul, hc]
        have := Nat.add_lt_add_left h2 (K * (a / K)); rwa [h1] at this
  simp only [blockCellsK, mem_product, mem_Ico, Prod.ext_iff, aux]

theorem defectSet_markedBoundary {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {Y : Finset (Site L)} (S : Finset ↥Y) :
    markedBoundary (grid (numBlocks L d))
      (S.image fun i => siteBlock L d i.1) (defectSet d S) := by
  have hK : 0 < blockSide d := blockSide_pos d
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨hyg, hyns⟩ := mem_sdiff.mp hy
  refine mem_filter.mpr ⟨siteBlock_mem_grid hd hL i.1, siteBlock_mem_grid hd hL i.1, ?_⟩
  let occ := S.image fun j : ↥Y => siteCell L d j.1
  have hx_occ : 0 < blockOccCount (blockSide d) occ (siteBlock L d i.1) := by
    refine card_pos.mpr ⟨siteCell L d i.1, mem_inter.mpr ⟨mem_image_of_mem _ hi, ?_⟩⟩
    exact (mem_blockCellsK_iff hK _ _).mpr rfl
  have hy_occ : blockOccCount (blockSide d) occ y = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_not_mem.mpr fun c hc => ?_)
    obtain ⟨hc1, hc2⟩ := mem_inter.mp hc
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc1
    have hby : siteBlock L d j.1 = y := (mem_blockCellsK_iff hK _ _).mp hc2
    exact hyns (mem_image.mpr ⟨j, hj, hby⟩)
  have hy_sparse : ¬ isDenseBlock (blockSide d) occ y := by
    simp only [isDenseBlock, hy_occ, mul_zero, not_le]
    nlinarith
  by_cases hxd : isDenseBlock (blockSide d) occ (siteBlock L d i.1)
  · left
    refine ⟨siteBlock L d i.1, mem_filter.mpr ⟨siteBlock_mem_grid hd hL i.1,
      ⟨by omega, by omega, by omega, by omega⟩⟩,
      y, mem_filter.mpr ⟨hyg, hxy.1⟩, hxd, hy_sparse⟩
  · exact Or.inr ⟨hxd, hx_occ⟩

/-! ### 2. Cell rectangles and defect-rectangle selection -/

/-- Fine-cell box `[ax, bx) × [ay, by)` inside `grid (N * K)`. -/
def boxCells (ax bx ay by_ : ℕ) : Finset Point :=
  Ico ax bx ×ˢ Ico ay by_

/-- Cells of `boxCells ax bx ay by_` touching an artificial side (not the outer grid boundary). -/
def artSideCells (M ax bx ay by_ : ℕ) : Finset Point :=
  (boxCells ax bx ay by_).filter fun c =>
    (c.1 = ax ∧ 0 < ax) ∨ (c.1 + 1 = bx ∧ bx < M) ∨
    (c.2 = ay ∧ 0 < ay) ∨ (c.2 + 1 = by_ ∧ by_ < M)

theorem artSideCells_card_le (M ax bx ay by_ : ℕ) :
    (artSideCells M ax bx ay by_).card ≤ 2 * (bx - ax) + 2 * (by_ - ay) := by
  let s1 := (Ico ay by_).image fun y => (ax, y)
  let s2 := (Ico ay by_).image fun y => (bx - 1, y)
  let s3 := (Ico ax bx).image fun x => (x, ay)
  let s4 := (Ico ax bx).image fun x => (x, by_ - 1)
  have hsub : artSideCells M ax bx ay by_ ⊆ (s1 ∪ s2) ∪ (s3 ∪ s4) := by
    intro ⟨cx, cy⟩ hc
    obtain ⟨hb, ha⟩ := mem_filter.mp hc
    obtain ⟨hx, hy⟩ := mem_product.mp hb
    simp only [mem_union, s1, s2, s3, s4, mem_image]
    rcases ha with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩
    · exact Or.inl (Or.inl ⟨cy, hy, rfl⟩)
    · exact Or.inl (Or.inr ⟨cy, hy, Prod.ext (by dsimp; have := (mem_Ico.mp hx).1; omega) rfl⟩)
    · exact Or.inr (Or.inl ⟨cx, hx, rfl⟩)
    · exact Or.inr (Or.inr ⟨cx, hx, Prod.ext rfl (by dsimp; have := (mem_Ico.mp hy).1; omega)⟩)
  calc (artSideCells M ax bx ay by_).card
      ≤ ((s1 ∪ s2) ∪ (s3 ∪ s4)).card := card_le_card hsub
    _ ≤ (s1.card + s2.card) + (s3.card + s4.card) :=
        (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    _ ≤ ((by_ - ay) + (by_ - ay)) + ((bx - ax) + (bx - ax)) := by
        have c1 : s1.card ≤ by_ - ay := (card_image_le).trans_eq (Nat.card_Ico ay by_)
        have c2 : s2.card ≤ by_ - ay := (card_image_le).trans_eq (Nat.card_Ico ay by_)
        have c3 : s3.card ≤ bx - ax := (card_image_le).trans_eq (Nat.card_Ico ax bx)
        have c4 : s4.card ≤ bx - ax := (card_image_le).trans_eq (Nat.card_Ico ax bx)
        omega
    _ = 2 * (bx - ax) + 2 * (by_ - ay) := by ring

/-- Specification of a selected cell rectangle inside `blockNbhd N v`. -/
structure DefectRect (N K : ℕ) (v : Point) (A C : Finset Point) where
  ax : ℕ
  bx : ℕ
  ay : ℕ
  by_ : ℕ
  copy : Bool
  hx_lt : ax < bx
  hy_lt : ay < by_
  hbx_le : bx ≤ N * K
  hby_le : by_ ≤ N * K
  hx_side : bx - ax ≤ 3 * K
  hy_side : by_ - ay ≤ 3 * K
  in_nbhd : ∀ c ∈ boxCells ax bx ay by_, (c.1 / K, c.2 / K) ∈ blockNbhd N v
  occ_pos : 1 ≤ ((if copy then A else C) ∩ boxCells ax bx ay by_).card
  occ_le : ((if copy then A else C) ∩ boxCells ax bx ay by_).card ≤ 9 * K ^ 2
  emp_ge : ((if copy then A else C) ∩ boxCells ax bx ay by_).card ≤
    2 * (boxCells ax bx ay by_ \ (if copy then A else C)).card
  ratio_le :
    let occ := if copy then A else C
    let k := (occ ∩ boxCells ax bx ay by_).card
    let b := (occ ∩ artSideCells (N * K) ax bx ay by_).card
    (b : ℝ) / (k : ℝ) ≤ max (1200 / (K : ℝ)) (Real.log (9 * (K : ℝ) ^ 2) / ((K / 4 : ℕ) : ℝ))

private theorem exists_mixed_side {N K : ℕ} {v w₁ w₂ : Point} {occ : Finset Point}
    (hw₁ : w₁ ∈ blockNbhd N v) (hw₂ : w₂ ∈ blockNbhd N v)
    (hd₁ : isDenseBlock K occ w₁) (hd₂ : ¬ isDenseBlock K occ w₂) :
    ∃ u₁ ∈ blockNbhd N v, ∃ u₂ ∈ blockNbhd N v,
      u₁ ≠ u₂ ∧ side u₁ u₂ ∧ isDenseBlock K occ u₁ ∧ ¬ isDenseBlock K occ u₂ := by
  have hmid : (w₂.1, w₁.2) ∈ blockNbhd N v := by
    have ⟨g1, t1⟩ := mem_filter.mp hw₁
    have ⟨g2, t2⟩ := mem_filter.mp hw₂
    rcases grid_mem.mp g1 with ⟨_, h1b⟩
    rcases grid_mem.mp g2 with ⟨h2a, _⟩
    unfold touch at t1 t2
    exact mem_filter.mpr ⟨grid_mem.mpr ⟨h2a, h1b⟩, t2.1, t2.2.1, t1.2.2.1, t1.2.2.2⟩
  have hstep1D : ∀ (f : ℕ → Point) (a b : ℕ),
      (∀ t, min a b ≤ t → t ≤ max a b → f t ∈ blockNbhd N v) →
      (∀ t, f t ≠ f (t + 1) ∧ side (f t) (f (t + 1))) →
      isDenseBlock K occ (f a) → ¬ isDenseBlock K occ (f b) →
      ∃ u₁ ∈ blockNbhd N v, ∃ u₂ ∈ blockNbhd N v,
        u₁ ≠ u₂ ∧ side u₁ u₂ ∧ isDenseBlock K occ u₁ ∧ ¬ isDenseBlock K occ u₂ := by
    intro f a b hmem hside ha hb
    suffices hdir : ∀ (P : ℕ → Prop) [DecidablePred P] (lo hi : ℕ), lo ≤ hi →
        P lo → ¬ P hi → ∃ t, lo ≤ t ∧ t < hi ∧ P t ∧ ¬ P (t + 1) by
      rcases le_total a b with hab | hba
      · obtain ⟨t, h1, h2, hpt, hpt1⟩ := hdir (fun t => isDenseBlock K occ (f t)) a b hab ha hb
        exact ⟨f t, hmem t (by omega) (by omega), f (t + 1), hmem (t + 1) (by omega) (by omega),
          (hside t).1, (hside t).2, hpt, hpt1⟩
      · obtain ⟨t, h1, h2, hpt, hpt1⟩ := hdir (fun t => ¬ isDenseBlock K occ (f t)) b a hba hb
          (not_not.mpr ha)
        exact ⟨f (t + 1), hmem (t + 1) (by omega) (by omega), f t, hmem t (by omega) (by omega),
          (hside t).1.symm, side_symm (hside t).2, not_not.mp hpt1, hpt⟩
    intro P _ lo hi hle hlo hhi
    induction hi with
    | zero => rw [Nat.eq_zero_of_le_zero hle] at hlo; exact absurd hlo hhi
    | succ hi ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hlo hhi
      · by_cases hp : P hi
        · exact ⟨hi, by omega, Nat.lt_succ_self hi, hp, hhi⟩
        · obtain ⟨t, h1, h2, h3, h4⟩ := ih (by omega) hp
          exact ⟨t, h1, by omega, h3, h4⟩
  by_cases hm : isDenseBlock K occ (w₂.1, w₁.2)
  · exact hstep1D (fun y => (w₂.1, y)) w₁.2 w₂.2 (fun y h1 h2 => by
      have ⟨g1, t1⟩ := mem_filter.mp hmid
      have ⟨g2, t2⟩ := mem_filter.mp hw₂
      rcases grid_mem.mp g1 with ⟨hga, hgb1⟩
      rcases grid_mem.mp g2 with ⟨_, hgb2⟩
      unfold touch at t1 t2
      exact mem_filter.mpr ⟨grid_mem.mpr ⟨hga, by dsimp; omega⟩,
        t1.1, t1.2.1, by dsimp; omega, by dsimp; omega⟩)
      (fun y => ⟨by simp, ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, Or.inl rfl⟩⟩) hm hd₂
  · exact hstep1D (fun x => (x, w₁.2)) w₁.1 w₂.1 (fun x h1 h2 => by
      have ⟨g1, t1⟩ := mem_filter.mp hw₁
      have ⟨g2, t2⟩ := mem_filter.mp hmid
      rcases grid_mem.mp g1 with ⟨hga1, hgb⟩
      rcases grid_mem.mp g2 with ⟨hga2, _⟩
      unfold touch at t1 t2
      exact mem_filter.mpr ⟨grid_mem.mpr ⟨by dsimp; omega, hgb⟩,
        by dsimp; omega, by dsimp; omega, t1.2.2.1, t1.2.2.2⟩)
      (fun x => ⟨by simp, ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, Or.inr rfl⟩⟩) hd₁ hm

private theorem exists_defectRect_mixed {N K : ℕ} (hK : 20 ≤ K) {v w₁ w₂ : Point}
  {A C : Finset Point} (hw₁ : w₁ ∈ blockNbhd N v) (hw₂ : w₂ ∈ blockNbhd N v)
  (hd₁ : isDenseBlock K (A ∪ C) w₁) (hd₂ : ¬ isDenseBlock K (A ∪ C) w₂) :
  Nonempty (DefectRect N K v A C) := by
  have hKpos : 0 < K := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hside, hu1d, hu2s⟩ := exists_mixed_side hw₁ hw₂ hd₁ hd₂
  have hsum := blockOccCount_union_le K A C u₁
  have hcopy : K ^ 2 ≤ 200 * blockOccCount K A u₁ ∨ K ^ 2 ≤ 200 * blockOccCount K C u₁ := by
    unfold isDenseBlock at hu1d; omega
  let cp : Bool := decide (K ^ 2 ≤ 200 * blockOccCount K A u₁)
  let occ : Finset Point := if cp then A else C
  have hocc_eq : (if cp then A else C) = occ := rfl
  have hoccu1 : K ^ 2 ≤ 200 * blockOccCount K occ u₁ := by
    by_cases h : K ^ 2 ≤ 200 * blockOccCount K A u₁
    · simp [occ, cp, h]
    · have hc := hcopy.resolve_left h; simpa [occ, cp, h] using hc
  have hoccu2 : 100 * blockOccCount K occ u₂ < K ^ 2 := by
    have hsub : occ ⊆ A ∪ C := by
      dsimp only [occ]; split_ifs
      · exact subset_union_left
      · exact subset_union_right
    have hle := blockOccCount_mono K hsub u₂
    unfold isDenseBlock at hu2s; omega
  let ax := min u₁.1 u₂.1 * K
  let bx := (max u₁.1 u₂.1 + 1) * K
  let ay := min u₁.2 u₂.2 * K
  let by_ := (max u₁.2 u₂.2 + 1) * K
  have hu1g := grid_mem.mp (mem_filter.mp hu₁).1
  have hu2g := grid_mem.mp (mem_filter.mp hu₂).1
  have hst : touch u₁ u₂ := hside.1
  unfold touch at hst
  have hbox_eq : boxCells ax bx ay by_ = blockCellsK K u₁ ∪ blockCellsK K u₂ := by
    ext c
    simp only [boxCells, blockCellsK, mem_product, mem_Ico, mem_union, ax, bx, ay, by_]
    have hc1 : min u₁.1 u₂.1 * K ≤ c.1 ∧ c.1 < (max u₁.1 u₂.1 + 1) * K ↔
        min u₁.1 u₂.1 ≤ c.1 / K ∧ c.1 / K ≤ max u₁.1 u₂.1 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.le_div_iff_mul_le hKpos |>.mpr h1, by
          have := Nat.div_lt_of_lt_mul (by rwa [mul_comm K] : c.1 < K * (max u₁.1 u₂.1 + 1)); omega⟩
      · rintro ⟨h1, h2⟩
        have hd := Nat.div_add_mod c.1 K; have hm := Nat.mod_lt c.1 hKpos
        have ha : min u₁.1 u₂.1 * K ≤ (c.1 / K) * K := Nat.mul_le_mul_right K h1
        have hb : (c.1 / K + 1) * K ≤ (max u₁.1 u₂.1 + 1) * K := Nat.mul_le_mul_right K (by omega)
        rw [mul_comm (c.1 / K) K] at ha
        rw [add_mul, one_mul, mul_comm (c.1 / K) K] at hb
        omega
    have hc2 : min u₁.2 u₂.2 * K ≤ c.2 ∧ c.2 < (max u₁.2 u₂.2 + 1) * K ↔
        min u₁.2 u₂.2 ≤ c.2 / K ∧ c.2 / K ≤ max u₁.2 u₂.2 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.le_div_iff_mul_le hKpos |>.mpr h1, by
          have := Nat.div_lt_of_lt_mul (by rwa [mul_comm K] : c.2 < K * (max u₁.2 u₂.2 + 1)); omega⟩
      · rintro ⟨h1, h2⟩
        have hd := Nat.div_add_mod c.2 K; have hm := Nat.mod_lt c.2 hKpos
        have ha : min u₁.2 u₂.2 * K ≤ (c.2 / K) * K := Nat.mul_le_mul_right K h1
        have hb : (c.2 / K + 1) * K ≤ (max u₁.2 u₂.2 + 1) * K := Nat.mul_le_mul_right K (by omega)
        rw [mul_comm (c.2 / K) K] at ha
        rw [add_mul, one_mul, mul_comm (c.2 / K) K] at hb
        omega
    have hb1 := mem_blockCellsK_iff hKpos c u₁
    have hb2 := mem_blockCellsK_iff hKpos c u₂
    simp only [blockCellsK, mem_product, mem_Ico, Prod.ext_iff] at hb1 hb2
    rw [hc1, hc2, hb1, hb2]
    rcases hside.2 with hx | hy <;> omega
  have hdisj : Disjoint (blockCellsK K u₁) (blockCellsK K u₂) := by
    refine disjoint_left.mpr fun c h1 h2 => hne ?_
    rw [← (mem_blockCellsK_iff hKpos c u₁).mp h1, ← (mem_blockCellsK_iff hKpos c u₂).mp h2]
  have hk_eq : (occ ∩ boxCells ax bx ay by_).card =
      blockOccCount K occ u₁ + blockOccCount K occ u₂ := by
    rw [hbox_eq, inter_union_distrib_left,
      card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
        Finset.disjoint_left.mp hdisj (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
    rfl
  have hbox_card : (boxCells ax bx ay by_).card = 2 * K ^ 2 := by
    rw [hbox_eq, card_union_of_disjoint hdisj, blockCellsK_card, blockCellsK_card, sq]; ring
  have hu1_le : blockOccCount K occ u₁ ≤ K ^ 2 := by rw [sq]; exact blockOccCount_le K occ u₁
  have hxs : bx - ax ≤ 2 * K := by
    dsimp only [ax, bx]; rw [← Nat.sub_mul]
    exact Nat.mul_le_mul_right K (by omega)
  have hys : by_ - ay ≤ 2 * K := by
    dsimp only [ay, by_]; rw [← Nat.sub_mul]
    exact Nat.mul_le_mul_right K (by omega)
  have hside_sum : (bx - ax) + (by_ - ay) ≤ 3 * K := by
    dsimp only [ax, bx, ay, by_]; rw [← Nat.sub_mul, ← Nat.sub_mul, ← add_mul]
    refine Nat.mul_le_mul_right K ?_
    rcases hside.2 with hx | hy <;> omega
  have hpos_k : 1 ≤ (occ ∩ boxCells ax bx ay by_).card := by rw [hk_eq]; nlinarith
  have hle_k : (occ ∩ boxCells ax bx ay by_).card ≤ 9 * K ^ 2 := by rw [hk_eq]; omega
  have hemp : (occ ∩ boxCells ax bx ay by_).card ≤
      2 * (boxCells ax bx ay by_ \ occ).card := by
    have hs := card_sdiff_add_card_inter (boxCells ax bx ay by_) occ
    rw [hbox_card, inter_comm] at hs
    omega
  refine ⟨⟨ax, bx, ay, by_, cp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpos_k, hle_k, hemp, ?_⟩⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hKpos
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hKpos
  · exact Nat.mul_le_mul_right K (by omega)
  · exact Nat.mul_le_mul_right K (by omega)
  · omega
  · omega
  · intro c hc
    rw [hbox_eq, mem_union] at hc
    rcases hc with h1 | h2
    · rwa [(mem_blockCellsK_iff hKpos c u₁).mp h1]
    · rwa [(mem_blockCellsK_iff hKpos c u₂).mp h2]
  · simp only [hocc_eq]
    apply le_max_of_le_left
    have hb_le : (occ ∩ artSideCells (N * K) ax bx ay by_).card ≤ 6 * K :=
      (card_le_card inter_subset_right).trans
        ((artSideCells_card_le _ _ _ _ _).trans (by omega))
    have hk_lo : K ^ 2 ≤ 200 * (occ ∩ boxCells ax bx ay by_).card := by rw [hk_eq]; omega
    have hb_r : ((occ ∩ artSideCells (N * K) ax bx ay by_).card : ℝ) ≤ 6 * (K : ℝ) := by
      exact_mod_cast hb_le
    have hk_r : (K : ℝ) ^ 2 ≤ 200 * ((occ ∩ boxCells ax bx ay by_).card : ℝ) := by
      exact_mod_cast hk_lo
    have hk_pos_r : (0 : ℝ) < ((occ ∩ boxCells ax bx ay by_).card : ℝ) := by exact_mod_cast hpos_k
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    rw [div_le_div_iff₀ hk_pos_r hK_pos_r]
    nlinarith

/-- Every defective neighborhood admits a `DefectRect` on either copy `A` or copy `C`. -/
theorem exists_defectRect {N K : ℕ} (hN : 1 ≤ N) (hK : 20 ≤ K) {v : Point}
    {A C : Finset Point} (hv : isDefectBlock N K (A ∪ C) v) :
    Nonempty (DefectRect N K v A C) := by
  have hKpos : 0 < K := by omega
  rcases hv with ⟨hvg, ⟨w₁, hw₁, w₂, hw₂, hd₁, hd₂⟩ | ⟨hvs, hvocc⟩⟩
  · exact exists_defectRect_mixed hK hw₁ hw₂ hd₁ hd₂
  · -- Sparse neighborhood with occupied center `v`
    obtain ⟨u, hu⟩ := card_pos.mp hvocc
    obtain ⟨huAC, huv⟩ := mem_inter.mp hu
    have huv_eq : (u.1 / K, u.2 / K) = v := (mem_blockCellsK_iff hKpos u v).mp huv
    rcases grid_mem.mp hvg with ⟨hv1, hv2⟩
    have hu1_lt : u.1 < N * K := by
      have := (mem_product.mp huv).1; rw [mem_Ico] at this
      exact this.2.trans_le (Nat.mul_le_mul_right K hv1)
    have hu2_lt : u.2 < N * K := by
      have := (mem_product.mp huv).2; rw [mem_Ico] at this
      exact this.2.trans_le (Nat.mul_le_mul_right K hv2)
    let cp : Bool := decide (u ∈ A)
    let occ : Finset Point := if cp then A else C
    have hocc_eq : (if cp then A else C) = occ := rfl
    have hu_occ : u ∈ occ := by
      rcases mem_union.mp huAC with hA | hC
      · simp [occ, cp, hA]
      · by_cases hA : u ∈ A <;> simp [occ, cp, hA, hC]
    have hocc_sub : occ ⊆ A ∪ C := by
      dsimp only [occ]; split_ifs
      · exact subset_union_left
      · exact subset_union_right
    by_cases hmixed : ∃ w ∈ blockNbhd N v, isDenseBlock K (A ∪ C) w
    · obtain ⟨w, hw, hwd⟩ := hmixed
      have hvnb : v ∈ blockNbhd N v := mem_filter.mpr ⟨hvg, ⟨by omega, by omega, by omega, by omega⟩⟩
      exact exists_defectRect_mixed hK hw hvnb hwd hvs
    · push_neg at hmixed
      have hm : 0 < K / 4 := by omega
      let j0 : ℕ := (K + 1) / 2
      let m : ℕ := K / 4
      let ax_f : ℕ → ℕ := fun j => u.1 - j
      let bx_f : ℕ → ℕ := fun j => min (N * K) (u.1 + j + 1)
      let ay_f : ℕ → ℕ := fun j => u.2 - j
      let by_f : ℕ → ℕ := fun j => min (N * K) (u.2 + j + 1)
      let kf : ℕ → ℕ := fun t => (occ ∩ boxCells (ax_f (j0 + t)) (bx_f (j0 + t))
        (ay_f (j0 + t)) (by_f (j0 + t))).card
      let bf : ℕ → ℕ := fun t => (occ ∩ artSideCells (N * K) (ax_f (j0 + t + 1))
        (bx_f (j0 + t + 1)) (ay_f (j0 + t + 1)) (by_f (j0 + t + 1))).card
      have hu_in : ∀ t, u ∈ boxCells (ax_f (j0 + t)) (bx_f (j0 + t))
          (ay_f (j0 + t)) (by_f (j0 + t)) := fun t =>
        mem_product.mpr ⟨mem_Ico.mpr ⟨by simp [ax_f], by simp [bx_f]; omega⟩,
          mem_Ico.mpr ⟨by simp [ay_f], by simp [by_f]; omega⟩⟩
      have hkf_pos : ∀ t, 1 ≤ kf t := fun t =>
        card_pos.mpr ⟨u, mem_inter.mpr ⟨hu_occ, hu_in t⟩⟩
      have hmono : ∀ t, boxCells (ax_f (j0 + t)) (bx_f (j0 + t)) (ay_f (j0 + t)) (by_f (j0 + t)) ⊆
          boxCells (ax_f (j0 + t + 1)) (bx_f (j0 + t + 1))
            (ay_f (j0 + t + 1)) (by_f (j0 + t + 1)) := by
        intro t c hc
        obtain ⟨hx, hy⟩ := mem_product.mp hc
        simp only [mem_Ico, ax_f, bx_f, ay_f, by_f, lt_min_iff] at hx hy ⊢
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by simp only [bx_f, lt_min_iff]; omega⟩,
          mem_Ico.mpr ⟨by omega, by simp only [by_f, lt_min_iff]; omega⟩⟩
      have hin_nbhd : ∀ t, t ≤ m → ∀ c ∈ boxCells (ax_f (j0 + t)) (bx_f (j0 + t))
          (ay_f (j0 + t)) (by_f (j0 + t)), (c.1 / K, c.2 / K) ∈ blockNbhd N v := by
        intro t ht c hc
        have hj : j0 + t ≤ K := by omega
        obtain ⟨hx, hy⟩ := mem_product.mp hc
        simp only [mem_Ico, ax_f, bx_f, ay_f, by_f, lt_min_iff] at hx hy
        have hclose : ∀ a b : ℕ, b ≤ a + K → b / K ≤ a / K + 1 := by
          intro a b hab
          have hd := Nat.div_add_mod a K
          have hmod := Nat.mod_lt a hKpos
          have h1 : b < K * (a / K + 2) := by nlinarith
          have h2 := Nat.div_lt_of_lt_mul h1
          omega
        refine mem_filter.mpr ⟨grid_mem.mpr ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx.2.1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy.2.1)⟩, ?_⟩
        rw [← huv_eq]
        exact ⟨hclose _ _ (by omega), hclose _ _ (by omega),
          hclose _ _ (by omega), hclose _ _ (by omega)⟩
      have hkf_sparse : ∀ t, t ≤ m → 100 * kf t ≤ 9 * K ^ 2 := by
        intro t ht
        have hsub : occ ∩ boxCells (ax_f (j0 + t)) (bx_f (j0 + t))
              (ay_f (j0 + t)) (by_f (j0 + t)) ⊆
            (blockNbhd N v).biUnion fun w => (A ∪ C) ∩ blockCellsK K w := by
          intro c hc
          obtain ⟨hco, hcb⟩ := mem_inter.mp hc
          exact mem_biUnion.mpr ⟨(c.1 / K, c.2 / K), hin_nbhd t ht c hcb,
            mem_inter.mpr ⟨hocc_sub hco, (mem_blockCellsK_iff hKpos c _).mpr rfl⟩⟩
        have hle : kf t ≤ ∑ w ∈ blockNbhd N v, blockOccCount K (A ∪ C) w :=
          (card_le_card hsub).trans card_biUnion_le
        have hmul : 100 * kf t ≤ ∑ w ∈ blockNbhd N v, 100 * blockOccCount K (A ∪ C) w := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 100 hle
        have hterm : ∑ w ∈ blockNbhd N v, 100 * blockOccCount K (A ∪ C) w ≤
            ∑ _w ∈ blockNbhd N v, K ^ 2 :=
          sum_le_sum fun w hw => by have := hmixed w hw; unfold isDenseBlock at this; omega
        rw [sum_const, smul_eq_mul] at hterm
        exact hmul.trans (hterm.trans (Nat.mul_le_mul_right _ (blockNbhd_card_le N v)))
      have hshell : ∀ t < m, (bf t : ℝ) ≤ (kf (t + 1) : ℝ) - (kf t : ℝ) := by
        intro t _
        have hsub_i : occ ∩ boxCells (ax_f (j0 + t)) (bx_f (j0 + t))
              (ay_f (j0 + t)) (by_f (j0 + t)) ⊆
            occ ∩ boxCells (ax_f (j0 + t + 1)) (bx_f (j0 + t + 1))
              (ay_f (j0 + t + 1)) (by_f (j0 + t + 1)) :=
          inter_subset_inter subset_rfl (hmono t)
        have hkle : kf t ≤ kf (t + 1) := card_le_card hsub_i
        have hsub : occ ∩ artSideCells (N * K) (ax_f (j0 + t + 1)) (bx_f (j0 + t + 1))
              (ay_f (j0 + t + 1)) (by_f (j0 + t + 1)) ⊆
            (occ ∩ boxCells (ax_f (j0 + t + 1)) (bx_f (j0 + t + 1))
              (ay_f (j0 + t + 1)) (by_f (j0 + t + 1))) \
            (occ ∩ boxCells (ax_f (j0 + t)) (bx_f (j0 + t))
              (ay_f (j0 + t)) (by_f (j0 + t))) := by
          intro c hc
          obtain ⟨hco, hca⟩ := mem_inter.mp hc
          obtain ⟨hcb, hside⟩ := mem_filter.mp hca
          refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hco, hcb⟩, fun hprev => ?_⟩
          have ⟨hpx, hpy⟩ := mem_product.mp (mem_inter.mp hprev).2
          simp only [mem_Ico, ax_f, bx_f, ay_f, by_f, lt_min_iff] at hpx hpy hside
          rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · omega
          · omega
          · omega
        have hnat : bf t ≤ kf (t + 1) - kf t :=
          (card_le_card hsub).trans_eq (card_sdiff hsub_i)
        rw [← Nat.cast_sub hkle]
        exact_mod_cast hnat
      obtain ⟨t, ht, hrat⟩ := shell_estimate hm (fun t => (kf t : ℝ)) (fun t => (bf t : ℝ))
        (fun t _ => Nat.one_le_cast.mpr (hkf_pos t)) hshell
      set j := j0 + t + 1
      have hj_lo : K / 2 ≤ j := by omega
      have hj_hi : j ≤ K := by omega
      have hNK : K ≤ N * K := Nat.le_mul_of_pos_left K hN
      have hspan : ∀ z : ℕ, z < N * K → j + 1 ≤ min (N * K) (z + j + 1) - (z - j) := by
        intro z hz; omega
      have hx_span : K / 2 ≤ bx_f j - ax_f j := by
        have := hspan u.1 hu1_lt; dsimp only [ax_f, bx_f]; omega
      have hy_span : K / 2 ≤ by_f j - ay_f j := by
        have := hspan u.2 hu2_lt; dsimp only [ay_f, by_f]; omega
      have hbox_lo : (K / 2) ^ 2 ≤ (boxCells (ax_f j) (bx_f j) (ay_f j) (by_f j)).card := by
        rw [boxCells, card_product, Nat.card_Ico, Nat.card_Ico, sq]
        exact Nat.mul_le_mul hx_span hy_span
      have hsp := hkf_sparse (t + 1) ht
      have hemp : kf (t + 1) ≤ 2 * (boxCells (ax_f j) (bx_f j) (ay_f j) (by_f j) \ occ).card := by
        have hs := card_sdiff_add_card_inter (boxCells (ax_f j) (bx_f j) (ay_f j) (by_f j)) occ
        rw [inter_comm] at hs
        have hsq : K ^ 2 ≤ 5 * (K / 2) ^ 2 := by
          have h1 : 10 ≤ K / 2 := by omega
          have h2 : K ≤ 2 * (K / 2) + 1 := by omega
          nlinarith only [h1, h2]
        have hbox' : kf (t + 1) + (boxCells (ax_f j) (bx_f j) (ay_f j) (by_f j) \ occ).card =
            (boxCells (ax_f j) (bx_f j) (ay_f j) (by_f j)).card :=
          (add_comm _ _).trans hs
        have hsum_k : 100 * kf (t + 1) ≤ 9 * (5 * (K / 2) ^ 2) :=
          hsp.trans (Nat.mul_le_mul_left 9 hsq)
        have hsum_b : 45 * (K / 2) ^ 2 ≤ 45 * (boxCells (ax_f j) (bx_f j) (ay_f j) (by_f j)).card :=
          Nat.mul_le_mul_left 45 hbox_lo
        omega
      refine ⟨⟨ax_f j, bx_f j, ay_f j, by_f j, cp, ?_, ?_, min_le_left _ _, min_le_left _ _,
        ?_, ?_, hin_nbhd (t + 1) ht, hkf_pos (t + 1), ?_, hemp, ?_⟩⟩
      · have : 0 < K / 2 := by omega
        exact Nat.lt_of_sub_pos (by omega)
      · have : 0 < K / 2 := by omega
        exact Nat.lt_of_sub_pos (by omega)
      · dsimp only [ax_f, bx_f]; omega
      · dsimp only [ay_f, by_f]; omega
      · show kf (t + 1) ≤ 9 * K ^ 2; omega
      · change (bf t : ℝ) / (kf (t + 1) : ℝ) ≤ _
        apply le_max_of_le_right
        apply hrat.trans
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
        apply Real.log_le_log (by exact_mod_cast hkf_pos m)
        have hkm : kf m ≤ 9 * K ^ 2 := by have := hkf_sparse m le_rfl; omega
        exact_mod_cast hkm

/-! ### 3. Separation and cell-neighborhood localization -/

theorem separated_blocks_siteDist {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {v₁ v₂ : Point} (hsep : v₁.1 + 5 ≤ v₂.1 ∨ v₂.1 + 5 ≤ v₁.1 ∨
      v₁.2 + 5 ≤ v₂.2 ∨ v₂.2 + 5 ≤ v₁.2)
    {x y : Site L} (hx : siteBlock L d x ∈ blockNbhd (numBlocks L d) v₁)
    (hy : siteBlock L d y ∈ blockNbhd (numBlocks L d) v₂) :
    2 * d + 1 < siteDist x y := by
  have tx := (mem_filter.mp hx).2
  have ty := (mem_filter.mp hy).2
  unfold touch at tx ty
  have hK := blockSide_pos d
  have hnot : ¬ touch (siteBlock L d x) (siteBlock L d y) := by
    unfold touch; omega
  have hgap : (siteCell L d x).1 + 1 < (siteCell L d y).1 ∨
      (siteCell L d y).1 + 1 < (siteCell L d x).1 ∨
      (siteCell L d x).2 + 1 < (siteCell L d y).2 ∨
      (siteCell L d y).2 + 1 < (siteCell L d x).2 := by
    by_contra h; push_neg at h
    apply hnot
    have hle : ∀ a b : ℕ, b ≤ a + 1 → b / blockSide d ≤ a / blockSide d + 1 := by
      intro a b hab
      have h1 := Nat.div_add_mod a (blockSide d)
      have h2 := Nat.mod_lt a hK
      have h3 : b < blockSide d * (a / blockSide d + 2) := by nlinarith
      have h4 := Nat.div_lt_of_lt_mul h3
      omega
    exact ⟨hle _ _ h.2.1, hle _ _ h.1, hle _ _ h.2.2.2, hle _ _ h.2.2.1⟩
  have h20 := dist_of_cell_gap (g := 1) hd hL le_rfl hgap
  omega

/-- All fine cells inside `⋃ v ∈ W, blockNbhd N v`. -/
def nbhdCells (N K : ℕ) (W : Labels) : Finset Point :=
  W.biUnion fun v => (blockNbhd N v).biUnion fun w => blockCellsK K w

theorem nbhdCells_card_le (N K : ℕ) (W : Labels) :
    (nbhdCells N K W).card ≤ 9 * K ^ 2 * W.card := by
  calc (nbhdCells N K W).card
      ≤ ∑ v ∈ W, ((blockNbhd N v).biUnion fun w => blockCellsK K w).card := card_biUnion_le
    _ ≤ ∑ v ∈ W, ∑ w ∈ blockNbhd N v, (blockCellsK K w).card :=
        sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _v ∈ W, 9 * K ^ 2 := by
        refine sum_le_sum fun v _ => ?_
        simp only [blockCellsK_card, sum_const, smul_eq_mul, ← sq]
        exact Nat.mul_le_mul_right _ (blockNbhd_card_le N v)
    _ = 9 * K ^ 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem defectSet_localize_iff {L d : ℕ} {Y : Finset (Site L)} (W : Labels)
    (hW : W ⊆ grid (numBlocks L d)) (A C : Finset ↥Y) :
    let U := nbhdCells (numBlocks L d) (blockSide d) W
    let F : Finset ↥Y → Finset Point := fun S => (S.image fun i => siteCell L d i.1) ∩ U
    W ⊆ defectSet d (A ∪ C) ↔
      ∀ v ∈ W, isDefectBlock (numBlocks L d) (blockSide d) (F A ∪ F C) v := by
  intro U F
  have hocc_eq : ∀ v ∈ W, ∀ w ∈ blockNbhd (numBlocks L d) v,
      blockOccCount (blockSide d) ((A ∪ C).image fun i => siteCell L d i.1) w =
      blockOccCount (blockSide d) (F A ∪ F C) w := by
    intro v hv w hw
    have hsub : blockCellsK (blockSide d) w ⊆ U := fun c hc =>
      mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨w, hw, hc⟩⟩
    unfold blockOccCount
    congr 1; ext c
    simp only [F, image_union, mem_inter, mem_union]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun a => Or.inl ⟨a, hsub h2⟩) (fun b => Or.inr ⟨b, hsub h2⟩), h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1.elim (fun a => Or.inl a.1) (fun b => Or.inr b.1), h2⟩⟩
  constructor
  · intro h v hv
    have hd := (mem_filter.mp (h hv)).2
    rcases hd with ⟨hvg, hmix | hsp⟩
    · refine ⟨hvg, Or.inl ?_⟩
      obtain ⟨w₁, hw₁, w₂, hw₂, hd₁, hd₂⟩ := hmix
      exact ⟨w₁, hw₁, w₂, hw₂, by rwa [isDenseBlock, ← hocc_eq v hv w₁ hw₁],
        by rwa [isDenseBlock, ← hocc_eq v hv w₂ hw₂]⟩
    · have hvnb : v ∈ blockNbhd (numBlocks L d) v :=
        mem_filter.mpr ⟨hvg, ⟨by omega, by omega, by omega, by omega⟩⟩
      exact ⟨hvg, Or.inr ⟨by rw [isDenseBlock, ← hocc_eq v hv v hvnb]; exact hsp.1,
        by rw [← hocc_eq v hv v hvnb]; exact hsp.2⟩⟩
  · intro h v hv
    refine mem_filter.mpr ⟨hW hv, ?_⟩
    rcases h v hv with ⟨hvg, hmix | hsp⟩
    · refine ⟨hvg, Or.inl ?_⟩
      obtain ⟨w₁, hw₁, w₂, hw₂, hd₁, hd₂⟩ := hmix
      exact ⟨w₁, hw₁, w₂, hw₂, by rwa [isDenseBlock, hocc_eq v hv w₁ hw₁],
        by rwa [isDenseBlock, hocc_eq v hv w₂ hw₂]⟩
    · have hvnb : v ∈ blockNbhd (numBlocks L d) v :=
        mem_filter.mpr ⟨hvg, ⟨by omega, by omega, by omega, by omega⟩⟩
      exact ⟨hvg, Or.inr ⟨by rw [isDenseBlock, hocc_eq v hv v hvnb]; exact hsp.1,
        by rw [hocc_eq v hv v hvnb]; exact hsp.2⟩⟩

end
end FinalLayer.Repaired
