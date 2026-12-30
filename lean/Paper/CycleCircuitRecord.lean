import Paper.SingleSiteConcrete

/-!
# A signed residual table on an arbitrary finite set of wires

We use the local-basis identities from Paper.SingleSiteConcrete. The table
norm arguments here apply to every real-valued family on bit strings.
The Pauli expansion below only needs an arbitrary input state on those wires.
Neither identity requires a particular lattice, circuit depth, or gate law.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.SphereAxis
open Paper.SingleSiteConcrete
open scoped ComplexConjugate
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Concrete residual table on block `Blk` with fixed exterior record `z = (b, y_ext)`. -/
def recordTable {m : ℕ} (B Yext Blk : Finset V) (enum : Fin m ≃ ↥Blk) (i0 : V)
    (p : (V → Bool) → ℝ)
    (z : (↥B → Bool) × (↥Yext → Bool)) (s : Bits m) : ℝ :=
  residualTable p B (Yext ∪ Blk) i0 z.1 (combineRecord enum z.2 s)

/-- Exact identity: `∑ z, tableNorm (recordTable ... p z) = residualNorm (residualTable ... B (Yext ∪ Blk) i0)`. -/
theorem sum_tableNorm_recordTable {m : ℕ} {B Yext Blk : Finset V} (enum : Fin m ≃ ↥Blk)
    (hY_disj : Disjoint Yext Blk) (i0 : V)
    (p : (V → Bool) → ℝ) :
    (∑ z : (↥B → Bool) × (↥Yext → Bool), tableNorm (recordTable B Yext Blk enum i0 p z)) =
    residualNorm (residualTable p B (Yext ∪ Blk) i0) := by
  let recEqv : ((↥Yext → Bool) × Bits m) ≃ (↥(Yext ∪ Blk) → Bool) :=
    { toFun := fun p => combineRecord enum p.1 p.2
      invFun := fun w => (fun v => w ⟨v.1, mem_union_left Blk v.2⟩,
                          fun k => w ⟨(enum k).1, mem_union_right Yext (enum k).2⟩)
      left_inv := fun ⟨ye, s⟩ => by
        apply Prod.ext
        · funext v; simp [combineRecord, v.2]
        · funext k
          have hvn : (enum k).1 ∉ Yext := Finset.disjoint_right.mp hY_disj (enum k).2
          simp [combineRecord, hvn]
      right_inv := fun w => by
        funext v
        by_cases hv : v.1 ∈ Yext
        · simp [combineRecord, hv]
        · have hvB : v.1 ∈ Blk := (mem_union.mp v.2).resolve_left hv
          simp [combineRecord, hv] }
  rw [Fintype.sum_prod_type]
  simp only [residualNorm, tableNorm, recordTable]
  apply sum_congr rfl; intro b _
  rw [← Equiv.sum_comp recEqv, Fintype.sum_prod_type]
  rfl

/-- Exact identity: `∑ z, eraseAll (recordTable ... p z) = residualNorm (residualTable ... B Yext i0)`. -/
theorem sum_eraseAll_recordTable {m : ℕ} {B Yext Blk : Finset V} (enum : Fin m ≃ ↥Blk)
    (hY_disj : Disjoint Yext Blk) (i0 : V)
    (p : (V → Bool) → ℝ) :
    (∑ z : (↥B → Bool) × (↥Yext → Bool), eraseAll (recordTable B Yext Blk enum i0 p z)) =
    residualNorm (residualTable p B Yext i0) := by
  rw [Fintype.sum_prod_type]
  unfold residualNorm eraseAll recordTable
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro y_ext _
  congr 1
  have hsdiff : (Yext ∪ Blk) \ Blk = Yext := by
    ext v; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hY | hB, hnot⟩
      · exact hY
      · exact absurd hB hnot
    · intro hY; exact ⟨Or.inl hY, Finset.disjoint_left.mp hY_disj hY⟩
  have hmemY : ∀ v : ↥((Yext ∪ Blk) \ Blk), v.1 ∈ Yext := fun v =>
    (mem_union.mp (mem_sdiff.mp v.2).1).resolve_right (mem_sdiff.mp v.2).2
  have hsum_out := sumOut_residualTable p B (Yext ∪ Blk) Blk i0 b
    (fun v => y_ext ⟨v.1, hmemY v⟩)
  -- Match `∑ s : Bits m` with `sumOut Blk`
  have hlhs : (∑ s : Bits m, residualTable p B (Yext ∪ Blk) i0 b
      (combineRecord enum y_ext s)) =
      sumOut Blk (residualTable p B (Yext ∪ Blk) i0) b
        (fun v => y_ext ⟨v.1, hmemY v⟩) := by
    unfold sumOut
    refine Finset.sum_bij (fun s _ => combineRecord enum y_ext s) ?_ ?_ ?_ ?_
    · intro s _
      refine mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩
      simp [combineRecord, hmemY v]
    · intro s₁ _ s₂ _ heq
      funext k
      have hvn : (enum k).1 ∉ Yext := Finset.disjoint_right.mp hY_disj (enum k).2
      have h1 := congrFun heq ⟨(enum k).1, mem_union_right Yext (enum k).2⟩
      simpa [combineRecord, hvn] using h1
    · intro w hw
      refine ⟨fun k => w ⟨(enum k).1, mem_union_right Yext (enum k).2⟩, mem_univ _, ?_⟩
      funext v
      by_cases hv : v.1 ∈ Yext
      · have hvs : v.1 ∈ (Yext ∪ Blk) \ Blk := by rw [hsdiff]; exact hv
        have h1 := (mem_filter.mp hw).2 ⟨v.1, hvs⟩
        simpa [combineRecord, hv] using h1.symm
      · simp [combineRecord, hv]
    · intro _ _; rfl
  rw [hlhs, hsum_out]
  -- Reindex `residualTable ... ((Yext ∪ Blk) \ Blk)` to `residualTable ... Yext`
  unfold residualTable
  apply sum_congr _ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_univ, true_and, agreeOn]
  constructor
  · rintro ⟨hB, hY⟩; refine ⟨hB, fun v hv => ?_⟩
    have hvs : v ∈ (Yext ∪ Blk) \ Blk := by rw [hsdiff]; exact hv
    simpa [pad, hv, hvs] using hY v hvs
  · rintro ⟨hB, hY⟩; refine ⟨hB, fun v hv => ?_⟩
    have hvY : v ∈ Yext := by rw [← hsdiff]; exact hv
    simpa [pad, hv, hvY] using hY v hvY

/-- Exact identity: `∑ z, eraseOne (recordTable ... p z) k = residualNorm (residualTable ... B (Yext ∪ Blk.erase (enum k)) i0)`. -/
theorem sum_eraseOne_recordTable {m : ℕ} {B Yext Blk : Finset V} (enum : Fin m ≃ ↥Blk)
    (hY_disj : Disjoint Yext Blk) (i0 : V) (k : Fin m)
    (p : (V → Bool) → ℝ) :
    (∑ z : (↥B → Bool) × (↥Yext → Bool), eraseOne (recordTable B Yext Blk enum i0 p z) k) =
    residualNorm (residualTable p B (Yext ∪ Blk.erase (enum k).1) i0) := by
  let vk : V := (enum k).1
  have hvk_notY : vk ∉ Yext := Finset.disjoint_right.mp hY_disj (enum k).2
  have hsdiff : (Yext ∪ Blk) \ {vk} = Yext ∪ Blk.erase vk := by
    ext v; simp only [mem_sdiff, mem_union, mem_singleton, mem_erase]
    constructor
    · rintro ⟨hY | hB, hne⟩
      · exact Or.inl hY
      · exact Or.inr ⟨hne, hB⟩
    · rintro (hY | ⟨hne, hB⟩)
      · exact ⟨Or.inl hY, fun he => hvk_notY (he ▸ hY)⟩
      · exact ⟨Or.inr hB, hne⟩
  let Rest := {j : Fin m // j ≠ k}
  let splitBits (r : Rest → Bool) (bitv : Bool) : Bits m :=
    fun j => if h : j = k then bitv else r ⟨j, h⟩
  let bitsEqv : ((Rest → Bool) × Bool) ≃ Bits m :=
    { toFun := fun p => splitBits p.1 p.2
      invFun := fun s => (fun j => s j.1, s k)
      left_inv := fun ⟨r, bitv⟩ => by
        apply Prod.ext
        · funext j; simp [splitBits, j.2]
        · simp [splitBits]
      right_inv := fun s => by
        funext j; by_cases hj : j = k <;> simp [splitBits, hj] }
  let recEqv : ((↥Yext → Bool) × (Rest → Bool)) ≃ (↥(Yext ∪ Blk.erase vk) → Bool) :=
    { toFun := fun p v =>
        if hY : v.1 ∈ Yext then p.1 ⟨v.1, hY⟩
        else
          have hve : v.1 ∈ Blk.erase vk := (mem_union.mp v.2).resolve_left hY
          have hvB : v.1 ∈ Blk := (mem_erase.mp hve).2
          have hne : enum.symm ⟨v.1, hvB⟩ ≠ k := fun he => by
            have := congrArg (fun j => (enum j).1) he
            simp only [Equiv.apply_symm_apply] at this
            exact (mem_erase.mp hve).1 this
          p.2 ⟨enum.symm ⟨v.1, hvB⟩, hne⟩
      invFun := fun w =>
        (fun v => w ⟨v.1, mem_union_left _ v.2⟩,
         fun j =>
           have hne : (enum j.1).1 ≠ vk := fun he =>
             j.2 (enum.injective (Subtype.ext he))
           w ⟨(enum j.1).1, mem_union_right _ (mem_erase.mpr ⟨hne, (enum j.1).2⟩)⟩)
      left_inv := fun ⟨ye, r⟩ => by
        apply Prod.ext
        · funext v; simp [v.2]
        · funext j
          have hvn : (enum j.1).1 ∉ Yext := Finset.disjoint_right.mp hY_disj (enum j.1).2
          simp [hvn]
      right_inv := fun w => by
        funext v
        by_cases hv : v.1 ∈ Yext
        · simp [hv]
        · simp [hv] }
  rw [Fintype.sum_prod_type]
  unfold residualNorm eraseOne recordTable
  apply sum_congr rfl; intro b _
  rw [← Equiv.sum_comp recEqv, Fintype.sum_prod_type]
  apply sum_congr rfl; intro y_ext _
  rw [← Equiv.sum_comp bitsEqv, Fintype.sum_prod_type]
  apply sum_congr rfl; intro r _
  -- Sum over `bitv : Bool` of `|(p (r, bitv) + p (r, !bitv)) / 2|` = `|p (r, false) + p (r, true)|`.
  have htog : ∀ bitv : Bool,
      toggle k (splitBits r bitv) = splitBits r (!bitv) := by
    intro bitv; funext j
    by_cases hj : j = k
    · subst hj; simp [toggle, splitBits]
    · simp [toggle, splitBits, hj]
  simp only [bitsEqv, Equiv.coe_fn_mk, htog, Fintype.sum_bool, Bool.not_false, Bool.not_true]
  have h2abs : ∀ x y : ℝ, |(x + y) / 2| + |(y + x) / 2| = |x + y| := fun x y => by
    rw [add_comm y x, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [h2abs]
  congr 1
  -- Show `residualTable ... (combineRecord (r, true)) + residualTable ... (combineRecord (r, false))`
  -- equals `residualTable ... (Yext ∪ Blk.erase vk) (recEqv (y_ext, r))` via `sumOut_residualTable`.
  let y' : ↥((Yext ∪ Blk) \ {vk}) → Bool :=
    fun v => recEqv (y_ext, r) ⟨v.1, by rw [← hsdiff]; exact v.2⟩
  have hsum_out := sumOut_residualTable p B (Yext ∪ Blk) {vk} i0 b y'
  have hlhs : residualTable p B (Yext ∪ Blk) i0 b
        (combineRecord enum y_ext (splitBits r true)) +
      residualTable p B (Yext ∪ Blk) i0 b
        (combineRecord enum y_ext (splitBits r false)) =
      sumOut {vk} (residualTable p B (Yext ∪ Blk) i0) b y' := by
    unfold sumOut
    have hfilt : univ.filter (fun w : ↥(Yext ∪ Blk) → Bool =>
          ∀ v : ↥((Yext ∪ Blk) \ {vk}), w ⟨v.1, sdiff_subset v.2⟩ = y' v) =
        {combineRecord enum y_ext (splitBits r true),
         combineRecord enum y_ext (splitBits r false)} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hw
        cases hwk : w ⟨vk, mem_union_right Yext (enum k).2⟩
        · right
          funext v
          by_cases hvv : v.1 = vk
          · have hveq : v = ⟨vk, mem_union_right Yext (enum k).2⟩ := Subtype.ext hvv
            rw [hveq, hwk]
            simp [combineRecord, hvk_notY, splitBits, vk]
          · have hvs : v.1 ∈ (Yext ∪ Blk) \ {vk} := mem_sdiff.mpr ⟨v.2, by simpa using hvv⟩
            have h1 := hw ⟨v.1, hvs⟩
            rw [h1]
            by_cases hvY : v.1 ∈ Yext
            · simp [y', recEqv, combineRecord, hvY]
            · have hvB : v.1 ∈ Blk := (mem_union.mp v.2).resolve_left hvY
              have hne : enum.symm ⟨v.1, hvB⟩ ≠ k := fun he => by
                have := congrArg (fun j => (enum j).1) he
                simp only [Equiv.apply_symm_apply] at this
                exact hvv this
              simp [y', recEqv, combineRecord, hvY, splitBits, hne]
        · left
          funext v
          by_cases hvv : v.1 = vk
          · have hveq : v = ⟨vk, mem_union_right Yext (enum k).2⟩ := Subtype.ext hvv
            rw [hveq, hwk]
            simp [combineRecord, hvk_notY, splitBits, vk]
          · have hvs : v.1 ∈ (Yext ∪ Blk) \ {vk} := mem_sdiff.mpr ⟨v.2, by simpa using hvv⟩
            have h1 := hw ⟨v.1, hvs⟩
            rw [h1]
            by_cases hvY : v.1 ∈ Yext
            · simp [y', recEqv, combineRecord, hvY]
            · have hvB : v.1 ∈ Blk := (mem_union.mp v.2).resolve_left hvY
              have hne : enum.symm ⟨v.1, hvB⟩ ≠ k := fun he => by
                have := congrArg (fun j => (enum j).1) he
                simp only [Equiv.apply_symm_apply] at this
                exact hvv this
              simp [y', recEqv, combineRecord, hvY, splitBits, hne]
      · rintro (rfl | rfl) v
        · have hvv : v.1 ≠ vk := by simpa using (mem_sdiff.mp v.2).2
          by_cases hvY : v.1 ∈ Yext
          · simp [y', recEqv, combineRecord, hvY]
          · have hvB : v.1 ∈ Blk := (mem_union.mp (sdiff_subset v.2)).resolve_left hvY
            have hne : enum.symm ⟨v.1, hvB⟩ ≠ k := fun he => by
              have := congrArg (fun j => (enum j).1) he
              simp only [Equiv.apply_symm_apply] at this
              exact hvv this
            simp [y', recEqv, combineRecord, hvY, splitBits, hne]
        · have hvv : v.1 ≠ vk := by simpa using (mem_sdiff.mp v.2).2
          by_cases hvY : v.1 ∈ Yext
          · simp [y', recEqv, combineRecord, hvY]
          · have hvB : v.1 ∈ Blk := (mem_union.mp (sdiff_subset v.2)).resolve_left hvY
            have hne : enum.symm ⟨v.1, hvB⟩ ≠ k := fun he => by
              have := congrArg (fun j => (enum j).1) he
              simp only [Equiv.apply_symm_apply] at this
              exact hvv this
            simp [y', recEqv, combineRecord, hvY, splitBits, hne]
    have hneq : combineRecord enum y_ext (splitBits r true) ≠
        combineRecord enum y_ext (splitBits r false) := by
      intro heq
      have h1 := congrFun heq ⟨vk, mem_union_right Yext (enum k).2⟩
      simp [combineRecord, hvk_notY, splitBits, vk] at h1
    rw [hfilt, Finset.sum_pair hneq]
  rw [hlhs, hsum_out]
  unfold residualTable
  apply sum_congr _ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_univ, true_and, agreeOn]
  constructor
  · rintro ⟨hB, hY⟩; refine ⟨hB, fun v hv => ?_⟩
    have hvs : v ∈ (Yext ∪ Blk) \ {vk} := by rw [hsdiff]; exact hv
    simpa [pad, hv, hvs, y'] using hY v hvs
  · rintro ⟨hB, hY⟩; refine ⟨hB, fun v hv => ?_⟩
    have hvu : v ∈ Yext ∪ Blk.erase vk := by rw [← hsdiff]; exact hv
    have h1 := hY v hvu
    rw [pad, dif_pos hvu] at h1
    rw [pad, dif_pos hv]
    exact h1

/-- Exact Pauli-basis coefficient `c(ψ, z, P)` for `recordTable` (real scalar). -/
def recordPauliCoeff {m : ℕ} (B Yext Blk : Finset V) (enum : Fin m ≃ ↥Blk) (i0 : V)
    (ψ : State V)
    (z : (↥B → Bool) × (↥Yext → Bool)) (P : Fin m → Fin 4) : ℝ :=
  let α := condSpinOn (bornProb ψ) B i0 (pad B z.1)
  let Out := {v : V // v ∉ Blk}
  let mergeCfg (qOut : Out → Qubit) (qBlk : Fin m → Qubit) : Config V :=
    fun v => if h : v ∈ Blk then qBlk (enum.symm ⟨v, h⟩) else qOut ⟨v, h⟩
  let qOutBool (qOut : Out → Qubit) : V → Bool :=
    fun v => if h : v ∈ Blk then false else qubitToBool (qOut ⟨v, h⟩)
  ∑ qOut ∈ univ.filter (fun qOut : Out → Qubit =>
      agreeOn B (pad B z.1) (qOutBool qOut) ∧ agreeOn Yext (pad Yext z.2) (qOutBool qOut)),
    (signBit (qOutBool qOut i0) - α) *
    (∑ aBlk : Fin m → Qubit, ∑ bBlk : Fin m → Qubit,
      star (ψ (mergeCfg qOut aBlk)) *
      (∏ k : Fin m, pauli (P k) (aBlk k) (bBlk k)) *
      ψ (mergeCfg qOut bBlk)).re

/-- Born expansion under independent local rotations on a disjoint block. -/
theorem recordTable_rotated {m : ℕ}
    {B Yext Blk : Finset V} (enum : Fin m ≃ ↥Blk) {i0 : V}
    (hB_disj : Disjoint Blk B) (hY_disj : Disjoint Blk Yext) (hi_disj : i0 ∉ Blk)
    (x : Cube m (Gate Qubit))
    (ψ : State V)
    (z : (↥B → Bool) × (↥Yext → Bool)) :
    let φ := applyAllSingles (blockSingles Blk enum x) ψ
    recordTable B Yext Blk enum i0 (bornProb φ) z =
    bornTable concreteAxisLaw (recordPauliCoeff B Yext Blk enum i0 ψ z)
      (fun P k => pauliA (P k)) (fun P k => pauliB (P k)) x := by
  intro φ
  funext s
  let W : V → Gate Qubit := blockSingles Blk enum x
  -- `condSpinOn` on `B, i0` is invariant under `W` since `W = 1` outside `Blk`.
  have hW_out : ∀ v : V, v ∉ Blk → W v = 1 := fun v hv => by simp [W, blockSingles, hv]
  have hcond : condSpinOn (bornProb φ) B i0 (pad B z.1) =
      condSpinOn (bornProb ψ) B i0 (pad B z.1) := by
    exact applyAllSingles_condSpinOn_eq W ψ
      (fun v hv => hW_out v (Finset.disjoint_right.mp hB_disj hv))
      (hW_out i0 hi_disj) _
  -- Reindex `c : V → Bool` by `(qOut : Out → Qubit, qBlk : Fin m → Qubit)`
  let Out := {v : V // v ∉ Blk}
  let mergeCfg (qOut : Out → Qubit) (qBlk : Fin m → Qubit) : Config V :=
    fun v => if h : v ∈ Blk then qBlk (enum.symm ⟨v, h⟩) else qOut ⟨v, h⟩
  let qOutBool (qOut : Out → Qubit) : V → Bool :=
    fun v => if h : v ∈ Blk then false else qubitToBool (qOut ⟨v, h⟩)
  let sCfg : Fin m → Qubit := fun k => boolToQubit (s k)
  let α := condSpinOn (bornProb ψ) B i0 (pad B z.1)
  -- Express `φ (mergeCfg qOut sCfg)` directly as a sum over `qBlk : Fin m → Qubit`.
  have hφ_apply : ∀ qOut : Out → Qubit,
      φ (mergeCfg qOut sCfg) =
      ∑ qBlk : Fin m → Qubit, (∏ k : Fin m, (x k).val (sCfg k) (qBlk k)) * ψ (mergeCfg qOut qBlk) := by
    intro qOut
    change applyAllSingles W ψ (mergeCfg qOut sCfg) = _
    rw [applyAllSingles_apply]
    -- Reindex `Config V` via `Out → Qubit` × `Fin m → Qubit`
    let cfgEqv : ((Out → Qubit) × (Fin m → Qubit)) ≃ Config V :=
      { toFun := fun p => mergeCfg p.1 p.2
        invFun := fun c => (fun v => c v.1, fun k => c (enum k).1)
        left_inv := fun ⟨qo, qb⟩ => by
          apply Prod.ext
          · funext v; simp [mergeCfg, v.2]
          · funext k; simp [mergeCfg, (enum k).2]
        right_inv := fun c => by
          funext v; by_cases hv : v ∈ Blk
          · simp [mergeCfg, hv]
          · simp [mergeCfg, hv] }
    rw [← Equiv.sum_comp cfgEqv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single qOut]
    · apply sum_congr rfl; intro qBlk _
      congr 1
      -- Split `∏ v : V` into `v ∈ Blk` and `v ∉ Blk`
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun v => v ∈ Blk)]
      have hout1 : ∏ v ∈ univ.filter (fun v => v ∉ Blk),
          (W v).val (mergeCfg qOut sCfg v) (mergeCfg qOut qBlk v) = 1 := by
        apply prod_eq_one; intro v hv
        have hvn : v ∉ Blk := (mem_filter.mp hv).2
        rw [hW_out v hvn]
        simp [mergeCfg, hvn]
      simp only [cfgEqv, Equiv.coe_fn_mk]
      rw [hout1, mul_one]
      have hblk_eq : univ.filter (fun v : V => v ∈ Blk) = Blk := by ext v; simp
      rw [hblk_eq]
      refine Finset.prod_bij (fun v hv => enum.symm ⟨v, hv⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have := enum.symm.injective heq
        exact congrArg Subtype.val this
      · intro k _; exact ⟨(enum k).1, (enum k).2, by simp⟩
      · intro v hv; simp [W, blockSingles, mergeCfg, hv]
    · intro qo' _ hne
      apply sum_eq_zero; intro qBlk _
      have hex : ∃ v : Out, qo' v ≠ qOut v :=
        Classical.by_contradiction fun h =>
          hne (funext fun v => Classical.by_contradiction fun hv => h ⟨v, hv⟩)
      rcases hex with ⟨v, hv⟩
      have hzero : (W v.1).val (mergeCfg qOut sCfg v.1) (mergeCfg qo' qBlk v.1) = 0 := by
        rw [hW_out v.1 v.2]
        simp [mergeCfg, v.2, Ne.symm hv]
      rw [Finset.prod_eq_zero (mem_univ v.1) hzero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  -- Rewrite `recordTable` as a sum over `qOut` matching `B` and `Yext`.
  unfold recordTable residualTable
  rw [hcond]
  -- Bijection between matching `y : V → Bool` and matching `qOut : Out → Qubit`
  have hbij_qOut :
      ∑ y ∈ univ.filter (fun y : V → Bool =>
          agreeOn B (pad B z.1) y ∧ agreeOn (Yext ∪ Blk) (pad (Yext ∪ Blk) (combineRecord enum z.2 s)) y),
        (signBit (y i0) - α) * bornProb φ y =
      ∑ qOut ∈ univ.filter (fun qOut : Out → Qubit =>
          agreeOn B (pad B z.1) (qOutBool qOut) ∧ agreeOn Yext (pad Yext z.2) (qOutBool qOut)),
        (signBit (qOutBool qOut i0) - α) * ‖φ (mergeCfg qOut sCfg)‖ ^ 2 := by
    refine Finset.sum_bij (fun y _ v => boolToQubit (y v.1)) ?_ ?_ ?_ ?_
    · intro y hy
      have ⟨hB, hYB⟩ := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro v hv
        have hvn : v ∉ Blk := Finset.disjoint_right.mp hB_disj hv
        have h1 := hB v hv
        simp only [qOutBool, hvn, ↓reduceDIte]
        have hqb : qubitToBool (boolToQubit (y v)) = y v := by cases y v <;> rfl
        rw [hqb]; exact h1
      · intro v hv
        have hvn : v ∉ Blk := Finset.disjoint_right.mp hY_disj hv
        have h1 := hYB v (mem_union_left Blk hv)
        simp only [qOutBool, hvn, ↓reduceDIte, pad, mem_union, hv, true_or, combineRecord] at h1 ⊢
        have hqb : qubitToBool (boolToQubit (y v)) = y v := by cases y v <;> rfl
        rw [hqb]; exact h1
    · intro y₁ hy₁ y₂ hy₂ heq
      have hYB₁ := (mem_filter.mp hy₁).2.2
      have hYB₂ := (mem_filter.mp hy₂).2.2
      funext v
      by_cases hv : v ∈ Blk
      · have h1 := hYB₁ v (mem_union_right Yext hv)
        have h2 := hYB₂ v (mem_union_right Yext hv)
        exact h1.trans h2.symm
      · have h1 := congrFun heq ⟨v, hv⟩
        have hqb : ∀ b : Bool, qubitToBool (boolToQubit b) = b := fun b => by cases b <;> rfl
        have := congrArg qubitToBool h1
        simpa [hqb] using this
    · intro qOut hq
      have ⟨hB, hY⟩ := (mem_filter.mp hq).2
      let y0 : V → Bool := fun v =>
        if h : v ∈ Blk then s (enum.symm ⟨v, h⟩) else qubitToBool (qOut ⟨v, h⟩)
      refine ⟨y0, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · intro v hv
        have hvn : v ∉ Blk := Finset.disjoint_right.mp hB_disj hv
        simpa [y0, qOutBool, hvn] using hB v hv
      · intro v hv
        rcases mem_union.mp hv with hvY | hvBlk
        · have hvn : v ∉ Blk := Finset.disjoint_right.mp hY_disj hvY
          have h1 := hY v hvY
          simpa [y0, qOutBool, hvn, pad, hv, hvY, combineRecord] using h1
        · have hvnY : v ∉ Yext := Finset.disjoint_left.mp hY_disj hvBlk
          simp [y0, pad, hv, hvBlk, hvnY, combineRecord]
      · funext v
        simp only [y0, v.2, ↓reduceDIte]
        cases hq : qOut v using Fin.cases with
        | zero => rfl
        | succ k => fin_cases k; rfl
    · intro y hy
      have hYB := (mem_filter.mp hy).2.2
      have hi_eq : y i0 = qOutBool (fun v => boolToQubit (y v.1)) i0 := by
        simp only [qOutBool, hi_disj, ↓reduceDIte]
        cases y i0 <;> rfl
      have hcfg_eq : configBoolEquiv V y = mergeCfg (fun v => boolToQubit (y v.1)) sCfg := by
        funext v
        by_cases hv : v ∈ Blk
        · have hvnY : v ∉ Yext := Finset.disjoint_left.mp hY_disj hv
          have h1 := hYB v (mem_union_right Yext hv)
          simp only [pad, mem_union, hv, or_true, ↓reduceDIte, combineRecord, hvnY] at h1
          simp [configBoolEquiv, mergeCfg, hv, sCfg, h1]
        · simp [configBoolEquiv, mergeCfg, hv]
      rw [hi_eq, bornProb, hcfg_eq]
  rw [hbij_qOut]
  -- Now expand `‖φ (mergeCfg qOut sCfg)‖²` via `conj_proj_pauli_expand` and `Fintype.prod_sum`.
  have hnorm_expand : ∀ qOut : Out → Qubit,
      ‖φ (mergeCfg qOut sCfg)‖ ^ 2 =
      (∑ P : Fin m → Fin 4,
        (∑ aBlk : Fin m → Qubit, ∑ bBlk : Fin m → Qubit,
          star (ψ (mergeCfg qOut aBlk)) *
          (∏ k : Fin m, pauli (P k) (aBlk k) (bBlk k)) *
          ψ (mergeCfg qOut bBlk)).re *
        ∏ k : Fin m, (pauliA (P k) + (if s k then (-1 : ℝ) else 1) * dot3 (pauliB (P k)) (dirU2 (x k)))) /
      2 ^ m := by
    intro qOut
    have hsqC : (‖φ (mergeCfg qOut sCfg)‖ ^ 2 : ℝ) =
        (star (φ (mergeCfg qOut sCfg)) * φ (mergeCfg qOut sCfg)).re := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsqC, hφ_apply qOut, star_sum]
    simp_rw [star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
    -- Match each `k` factor `star ((x k).val (sCfg k) (aBlk k)) * (x k).val (sCfg k) (bBlk k)` with `W† |s_k⟩⟨s_k| W`.
    have hproj_entry : ∀ (k : Fin m) (a b : Qubit),
        star ((x k).val (sCfg k) a) * (x k).val (sCfg k) b =
        (star (x k).val * (if s k then proj1 else proj0) * (x k).val) a b := by
      intro k a b
      cases hs : s k <;>
        simp [sCfg, hs, boolToQubit, proj0, proj1, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    have hinner_eq : ∀ aBlk bBlk : Fin m → Qubit,
        (∏ k : Fin m, star ((x k).val (sCfg k) (aBlk k))) * star (ψ (mergeCfg qOut aBlk)) *
        ((∏ k : Fin m, (x k).val (sCfg k) (bBlk k)) * ψ (mergeCfg qOut bBlk)) =
        (((1 / (2 : ℝ) ^ m : ℝ) : ℂ)) *
        ∑ P : Fin m → Fin 4,
          (star (ψ (mergeCfg qOut aBlk)) * (∏ k : Fin m, pauli (P k) (aBlk k) (bBlk k)) *
            ψ (mergeCfg qOut bBlk)) *
          ((∏ k : Fin m, (pauliA (P k) + (if s k then (-1 : ℝ) else 1) *
            dot3 (pauliB (P k)) (dirU2 (x k))) : ℝ) : ℂ) := by
      intro aBlk bBlk
      have hprod_mul :
          (∏ k : Fin m, star ((x k).val (sCfg k) (aBlk k))) *
          (∏ k : Fin m, (x k).val (sCfg k) (bBlk k)) =
          (((1 / (2 : ℝ) ^ m : ℝ) : ℂ)) *
          ∑ P : Fin m → Fin 4,
            ((∏ k : Fin m, (pauliA (P k) + (if s k then (-1 : ℝ) else 1) *
              dot3 (pauliB (P k)) (dirU2 (x k))) : ℝ) : ℂ) *
            (∏ k : Fin m, pauli (P k) (aBlk k) (bBlk k)) := by
        rw [← Finset.prod_mul_distrib]
        simp_rw [hproj_entry, conj_proj_pauli_expand, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Fintype.prod_sum]
        have hpow : (((1 / 2 : ℝ) : ℂ)) ^ m = (((1 / (2 : ℝ) ^ m : ℝ) : ℂ)) := by
          push_cast; rw [_root_.one_div_pow]
        rw [hpow]
        congr 1
        apply sum_congr rfl; intro P _
        rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
      calc (∏ k : Fin m, star ((x k).val (sCfg k) (aBlk k))) * star (ψ (mergeCfg qOut aBlk)) *
            ((∏ k : Fin m, (x k).val (sCfg k) (bBlk k)) * ψ (mergeCfg qOut bBlk))
          = ((∏ k : Fin m, star ((x k).val (sCfg k) (aBlk k))) *
              (∏ k : Fin m, (x k).val (sCfg k) (bBlk k))) *
            (star (ψ (mergeCfg qOut aBlk)) * ψ (mergeCfg qOut bBlk)) := by ring
        _ = _ := by
            rw [hprod_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
            rw [← Finset.mul_sum]
            congr 1
            apply sum_congr rfl; intro P _; ring
    simp_rw [hinner_eq, ← Finset.mul_sum]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div,
        ← div_eq_inv_mul]
    congr 1
    -- Pull `∑ P` to the outside and take `.re`
    conv_lhs =>
      arg 1; arg 2; ext aBlk; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Complex.re_sum]
    apply sum_congr rfl; intro P _
    simp_rw [← Finset.sum_mul]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hnorm_expand, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold bornTable recordPauliCoeff concreteAxisLaw
  dsimp only
  congr 1
  apply sum_congr rfl; intro P _
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro qOut _
  ring


end
end Paper.CycleCircuit
