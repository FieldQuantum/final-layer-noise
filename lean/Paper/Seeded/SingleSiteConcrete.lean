import Paper.Seeded.SphereAxis
import Paper.Seeded.Sampler
import FinalLayer.Evidence

/-!
# Concrete Single-Site Deletion (`SingleData.gates`) and SM Section VI.A Coupling

This module proves the concrete quantum single-site deletion theorem (SM Lemma 5 / Eq. S47)
and the SM Section VI.A lower-half random-representative coupling directly on the actual
2D random circuit `circuitBorn L d U` under the concrete Haar measure `circuitHaar` and
concrete spherical law `concreteAxisLaw : AxisLaw haarU2`:

1. **Disjoint-block marginal invariance** (`applyAllSingles_marginalOn_eq`,
   `applyAllSingles_condSpinOn_eq`): rotating qubits inside a block `Blk` disjoint
   from `B ∪ {i0}` leaves `marginalOn`, `condFalseOn`, and `condSpinOn` on `B, i0` unchanged.
2. **Exact Pauli-factorized `bornTable` identity** (`residualTable_leftAction_eq_bornTable`):
   absorbing single-qubit rotations `x : Cube m (Gate Qubit)` on `Blk` into the last touching
   `U(4)` gates via `absorbFactor` turns `residualTable` into `FinalLayer.bornTable concreteAxisLaw`.
3. **Concrete `FinalLayer.SingleData.gates` instantiation** (`concrete_block_singleData`):
   proves `SingleData M` directly on the actual residual norms of `circuitBorn L d U`.
4. **Symmetric subset-pair grid** (`symBlockErr_singleData`): for `m` disjoint old blocks,
   averaging over disjoint `(I_single, I_full)` of sizes `(j, s)` produces a grid satisfying
   `SingleData M (F (j + 1) s) (F j s) (F j (s + 1))`, with `F m 0` equal to the 1-representative
   average and `F 0 s` a convex combination of deterministic `s`-block full deletions.
5. **Concrete SM Section VI.A random-representative coupling** (`lower_half_mask_coupling`):
   couples the actual `Bernoulli(γ)` mask `S ⊆ Site L` with auxiliary uniform block
   representatives to bound the mask-averaged site error by `trials (1 - (1 - γ)^N) h₀`.
-/

set_option autoImplicit false
namespace Paper.Seeded.SingleSiteConcrete
open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.SphereAxis
open scoped ComplexConjugate
noncomputable section

/-! ## 1. Disjoint-Block Marginal Invariance under Single-Qubit Unitaries -/

/-- Applying a single-qubit unitary `W` at site `u ∉ A` does not change `marginalOn (bornProb ψ) A`. -/
theorem applySingle_marginalOn_of_not_mem {V : Type} [DecidableEq V] [Fintype V]
    (ψ : State V) (u : V) (W : Gate Qubit) {A : Finset V} (hu : u ∉ A) (y : V → Bool) :
    marginalOn (bornProb (applySingle u W ψ)) A y = marginalOn (bornProb ψ) A y := by
  unfold marginalOn
  let Rest := {v : V // v ≠ u}
  let embed (r : Rest → Bool) (b : Bool) : V → Bool := fun v => if h : v = u then b else r ⟨v, h⟩
  let eqv : ((Rest → Bool) × Bool) ≃ (V → Bool) :=
    { toFun := fun p => embed p.1 p.2
      invFun := fun x => (fun v => x v.1, x u)
      left_inv := fun ⟨r, b⟩ => by
        apply Prod.ext
        · funext v; simp [embed, v.2]
        · simp [embed]
      right_inv := fun x => by
        funext v; by_cases hv : v = u <;> simp [embed, hv] }
  have hag_indep : ∀ (r : Rest → Bool) (b : Bool),
      agreeOn A y (embed r b) ↔ agreeOn A y (embed r false) := by
    intro r b
    constructor <;> (
      intro h v hv
      have hvne : v ≠ u := fun he => hu (he ▸ hv)
      simpa [embed, hvne] using h v hv)
  have hsum_eq : ∀ φ : State V,
      ∑ x ∈ univ.filter (agreeOn A y), bornProb φ x =
      ∑ r : Rest → Bool,
        (if agreeOn A y (embed r false) then (1 : ℝ) else 0) *
        ∑ b : Bool, bornProb φ (embed r b) := by
    intro φ
    rw [Finset.sum_filter, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    apply sum_congr rfl; intro r _
    simp only [eqv, Equiv.coe_fn_mk, hag_indep r]
    by_cases h : agreeOn A y (embed r false)
    · simp [h]
    · simp [h]
  rw [hsum_eq, hsum_eq]
  apply sum_congr rfl; intro r _
  congr 1
  let c0 : Config V := configBoolEquiv V (embed r false)
  let v : Qubit → ℂ := fun a => ψ (Function.update c0 u a)
  have hcfg : ∀ b : Bool,
      configBoolEquiv V (embed r b) = Function.update c0 u (boolToQubit b) := by
    intro b; funext w
    by_cases hw : w = u
    · subst hw; simp [c0, configBoolEquiv, embed]
    · simp [c0, configBoolEquiv, embed, hw]
  have hsum_q : ∀ φ : State V,
      (∑ b : Bool, bornProb φ (embed r b)) = ∑ q : Qubit, ‖φ (Function.update c0 u q)‖ ^ 2 := by
    intro φ
    simp only [Fintype.sum_bool, Fin.sum_univ_two, bornProb, hcfg, boolToQubit,
      ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hsum_q, hsum_q]
  have hvec : ∀ q : Qubit,
      applySingle u W ψ (Function.update c0 u q) = (W.val *ᵥ v) q := by
    intro q
    unfold applySingle
    simp only [Function.update_self, Function.update_idem, Matrix.mulVec, dotProduct, v]
  simp_rw [hvec]
  have h1 : quadForm 1 (W.val *ᵥ v) = quadForm 1 v := by
    rw [← quadForm_conj W.val 1 v, mul_one, W.prop.1]
  have hre := congrArg Complex.re h1
  have hq1 : ∀ f : Qubit → ℂ, (quadForm 1 f).re = ∑ q : Qubit, ‖f q‖ ^ 2 := fun f => by
    unfold quadForm
    simp [Fin.sum_univ_two, Complex.star_def, mul_comm, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hq1, hq1] at hre
  exact hre

/-- Applying single-qubit unitaries `W` equal to `1` on `A` leaves `marginalOn` on `A` invariant. -/
theorem applyAllSingles_marginalOn_eq {V : Type} [DecidableEq V] [Fintype V]
    (W : V → Gate Qubit) (ψ : State V) {A : Finset V} (hW : ∀ v ∈ A, W v = 1) (y : V → Bool) :
    marginalOn (bornProb (applyAllSingles W ψ)) A y = marginalOn (bornProb ψ) A y := by
  have hstep : ∀ (l : List V) (χ : State V),
      marginalOn (bornProb (List.foldl (fun s v => applySingle v (W v) s) χ l)) A y =
      marginalOn (bornProb χ) A y := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v vs ih =>
      intro χ
      simp only [List.foldl_cons]
      rw [ih]
      by_cases hv : v ∈ A
      · rw [hW v hv, applySingle_one]
      · exact applySingle_marginalOn_of_not_mem χ v (W v) hv y
  exact hstep univ.toList ψ

theorem applyAllSingles_condSpinOn_eq {V : Type} [DecidableEq V] [Fintype V]
    (W : V → Gate Qubit) (ψ : State V) {B : Finset V} {i0 : V}
    (hWB : ∀ v ∈ B, W v = 1) (hWi : W i0 = 1) (y : V → Bool) :
    condSpinOn (bornProb (applyAllSingles W ψ)) B i0 y = condSpinOn (bornProb ψ) B i0 y := by
  unfold condSpinOn condFalseOn
  have hm := applyAllSingles_marginalOn_eq W ψ hWB y
  have hnum :
      (∑ x ∈ univ.filter (fun z => agreeOn B y z ∧ z i0 = false), bornProb (applyAllSingles W ψ) x) =
      (∑ x ∈ univ.filter (fun z => agreeOn B y z ∧ z i0 = false), bornProb ψ x) := by
    by_cases hiB : i0 ∈ B
    · cases hyi : y i0
      · have hfilt : univ.filter (fun z : V → Bool => agreeOn B y z ∧ z i0 = false) =
            univ.filter (agreeOn B y) := by
          ext z; simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
          intro h; rw [h i0 hiB, hyi]
        rw [hfilt]
        exact hm
      · have hemp : univ.filter (fun z : V → Bool => agreeOn B y z ∧ z i0 = false) = ∅ := by
          ext z; simp only [mem_filter, mem_univ, true_and, not_mem_empty, iff_false, not_and]
          intro h hz; have := h i0 hiB; rw [hyi, hz] at this; exact Bool.noConfusion this
        rw [hemp, sum_empty, sum_empty]
    · have hfilt : ∀ p : (V → Bool) → ℝ,
          (∑ x ∈ univ.filter (fun z => agreeOn B y z ∧ z i0 = false), p x) =
          marginalOn p (insert i0 B) (Function.update y i0 false) := by
        intro p
        unfold marginalOn
        apply sum_congr _ (fun _ _ => rfl)
        ext x; simp only [mem_filter, mem_univ, true_and, agreeOn, mem_insert]
        constructor
        · rintro ⟨hB, hi⟩ v (rfl | hv)
          · simp [hi]
          · have hvne : v ≠ i0 := fun he => hiB (he ▸ hv)
            simp [hvne, hB v hv]
        · intro h
          refine ⟨fun v hv => ?_, ?_⟩
          · have hvne : v ≠ i0 := fun he => hiB (he ▸ hv)
            simpa [hvne] using h v (Or.inr hv)
          · simpa using (h i0 (Or.inl rfl)).symm
      rw [hfilt, hfilt]
      exact applyAllSingles_marginalOn_eq W ψ (fun v hv => by
        rcases mem_insert.mp hv with rfl | hvB
        · exact hWi
        · exact hWB v hvB) _
  simp only [hm, hnum]

/-! ## 2. Exact Pauli-Basis Factorization of `residualTable` into `FinalLayer.bornTable` -/

/-- Constant part `a(p) = 1_{p = 0}` for a Pauli index `p : Fin 4`. -/
def pauliA (p : Fin 4) : ℝ := if p = 0 then 1 else 0

/-- Linear Bloch direction `b(p) = e_{p-1}` (or `0` for `p = 0`). -/
def pauliB (p : Fin 4) (t : Fin 3) : ℝ := if p.1 = t.1 + 1 then 1 else 0

/-- Exact entrywise Pauli decomposition of `W† |s⟩⟨s| W` matching `bornTable`! -/
theorem conj_proj_pauli_expand (W : Gate Qubit) (s : Bool) (a b : Qubit) :
    (star W.val * (if s then proj1 else proj0) * W.val) a b =
    ((1 / 2 : ℝ) : ℂ) * ∑ p : Fin 4,
      (((pauliA p + (if s then (-1 : ℝ) else 1) * dot3 (pauliB p) (dirU2 W) : ℝ)) : ℂ) *
      pauli p a b := by
  rw [conj_proj_eq_dirU2 W s]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_four,
    Fin.sum_univ_three, smul_eq_mul, pauliA, pauliB, dot3, sigma]
  have h1 : (1 : Mat Qubit) a b = pauli 0 a b := rfl
  have h3 : (3 : Fin 4).1 = 3 := rfl
  rw [h1]
  simp only [Fin.isValue, h3, ↓reduceIte, Fin.val_zero, zero_add, Nat.add_eq_zero, one_ne_zero,
    and_false, mul_zero, zero_mul, add_zero, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero,
    Fin.val_one, Nat.one_ne_zero, Fin.val_two, one_mul, Fin.reduceEq]
  norm_num
  cases s <;> simp <;> ring

/-- Single-qubit rotations supported only on `Blk` indexed by `enum : Fin m ≃ ↥Blk`. -/
def blockSingles {V : Type} [DecidableEq V] (Blk : Finset V) {m : ℕ} (enum : Fin m ≃ ↥Blk)
    (x : Cube m (Gate Qubit)) : V → Gate Qubit :=
  fun v => if h : v ∈ Blk then x (enum.symm ⟨v, h⟩) else 1

/-- Continuity of `liftLeft` and `liftRight` into `U(4)`. -/
theorem continuous_liftLeft : Continuous liftLeft := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs
  · exact ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)).mul continuous_const
  · simp only [mul_zero]; exact continuous_const

theorem continuous_liftRight : Continuous liftRight := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs
  · exact continuous_const.mul ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))
  · simp only [zero_mul]; exact continuous_const

/-- Continuity (hence measurability) of the gate-absorption map `x ↦ absorbFactor ... (blockSingles x)`. -/
theorem measurable_blockAbsorb {L d m : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (Blk : Finset (Site L)) (enum : Fin m ≃ ↥Blk) :
    Measurable fun x : Cube m (Gate Qubit) =>
      absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
        (blockSingles Blk enum x) := by
  have hcont : Continuous fun x : Cube m (Gate Qubit) =>
      absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
        (blockSingles Blk enum x) := by
    refine continuous_pi fun k => ?_
    unfold absorbFactor
    have hsite : ∀ v : Site L, Continuous fun x : Cube m (Gate Qubit) =>
        blockSingles Blk enum x v := fun v => by
      unfold blockSingles
      by_cases hv : v ∈ Blk
      · simp only [hv, ↓reduceDIte]; exact continuous_apply _
      · simp only [hv, ↓reduceDIte]; exact continuous_const
    refine Continuous.mul ?_ ?_
    · split_ifs
      · exact continuous_liftLeft.comp (hsite _)
      · exact continuous_const
    · split_ifs
      · exact continuous_liftRight.comp (hsite _)
      · exact continuous_const
  exact hcont.measurable

/-- Combine an exterior record `y_ext : ↥Yext → Bool` and a block record `s : Bits m`
into a record on `Yext ∪ Blk` (for `Disjoint Yext Blk`). -/
def combineRecord {V : Type} [DecidableEq V] {Yext Blk : Finset V} {m : ℕ}
    (enum : Fin m ≃ ↥Blk) (y_ext : ↥Yext → Bool) (s : Bits m) : ↥(Yext ∪ Blk) → Bool :=
  fun v =>
    if hY : v.1 ∈ Yext then y_ext ⟨v.1, hY⟩
    else s (enum.symm ⟨v.1, (mem_union.mp v.2).resolve_left hY⟩)

/-- Concrete residual table on block `Blk` with fixed exterior record `z = (b, y_ext)`. -/
def blockTable {L d m : ℕ} (B Yext Blk : Finset (Site L)) (enum : Fin m ≃ ↥Blk) (i0 : Site L)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (z : (↥B → Bool) × (↥Yext → Bool)) (s : Bits m) : ℝ :=
  residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0 z.1 (combineRecord enum z.2 s)

/-- Exact Pauli-basis coefficient `c(U, z, P)` for `blockTable` (real scalar!). -/
def blockPauliCoeff {L d m : ℕ} (B Yext Blk : Finset (Site L)) (enum : Fin m ≃ ↥Blk) (i0 : Site L)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (z : (↥B → Bool) × (↥Yext → Bool)) (P : Fin m → Fin 4) : ℝ :=
  let ψ := circuitState L d U
  let α := condSpinOn (circuitBorn L d U) B i0 (pad B z.1)
  let Out := {v : Site L // v ∉ Blk}
  let mergeCfg (qOut : Out → Qubit) (qBlk : Fin m → Qubit) : Config (Site L) :=
    fun v => if h : v ∈ Blk then qBlk (enum.symm ⟨v, h⟩) else qOut ⟨v, h⟩
  let qOutBool (qOut : Out → Qubit) : Site L → Bool :=
    fun v => if h : v ∈ Blk then false else qubitToBool (qOut ⟨v, h⟩)
  ∑ qOut ∈ univ.filter (fun qOut : Out → Qubit =>
      agreeOn B (pad B z.1) (qOutBool qOut) ∧ agreeOn Yext (pad Yext z.2) (qOutBool qOut)),
    (signBit (qOutBool qOut i0) - α) *
    (∑ aBlk : Fin m → Qubit, ∑ bBlk : Fin m → Qubit,
      star (ψ (mergeCfg qOut aBlk)) *
      (∏ k : Fin m, pauli (P k) (aBlk k) (bBlk k)) *
      ψ (mergeCfg qOut bBlk)).re

/-- **Exact `bornTable` identity for the rotated 2D random circuit (SM Eq. S46):**
For `L ≥ 2, d ≥ 2`, and any block `Blk` disjoint from `B ∪ Yext ∪ {i0}`, absorbing
single-qubit rotations `x : Cube m (Gate Qubit)` on `Blk` turns `blockTable` into
`FinalLayer.bornTable concreteAxisLaw`! -/
theorem blockTable_leftAction_eq_bornTable {L d m : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    {B Yext Blk : Finset (Site L)} (enum : Fin m ≃ ↥Blk) {i0 : Site L}
    (hB_disj : Disjoint Blk B) (hY_disj : Disjoint Blk Yext) (hi_disj : i0 ∉ Blk)
    (x : Cube m (Gate Qubit))
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (z : (↥B → Bool) × (↥Yext → Bool)) :
    let V : Cube m (Gate Qubit) → Fin (circuitEdges L d).length → Gate EdgeSpace :=
      fun w => absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
        (blockSingles Blk enum w)
    blockTable B Yext Blk enum i0 (leftAction V x U) z =
    bornTable concreteAxisLaw (blockPauliCoeff B Yext Blk enum i0 U z)
      (fun P k => pauliA (P k)) (fun P k => pauliB (P k)) x := by
  intro V
  funext s
  let W : Site L → Gate Qubit := blockSingles Blk enum x
  let ψ : State (Site L) := circuitState L d U
  let φ : State (Site L) := applyAllSingles W ψ
  have hstate : circuitState L d (leftAction V x U) = φ :=
    (circuitState_absorb_singles hL hd W U).symm
  have hborn : circuitBorn L d (leftAction V x U) = bornProb φ := by
    unfold circuitBorn; rw [hstate]
  -- `condSpinOn` on `B, i0` is invariant under `W` since `W = 1` outside `Blk`!
  have hW_out : ∀ v : Site L, v ∉ Blk → W v = 1 := fun v hv => by simp [W, blockSingles, hv]
  have hcond : condSpinOn (circuitBorn L d (leftAction V x U)) B i0 (pad B z.1) =
      condSpinOn (circuitBorn L d U) B i0 (pad B z.1) := by
    rw [hborn]
    exact applyAllSingles_condSpinOn_eq W ψ
      (fun v hv => hW_out v (Finset.disjoint_right.mp hB_disj hv))
      (hW_out i0 hi_disj) _
  -- Reindex `c : Site L → Bool` by `(qOut : Out → Qubit, qBlk : Fin m → Qubit)`
  let Out := {v : Site L // v ∉ Blk}
  let mergeCfg (qOut : Out → Qubit) (qBlk : Fin m → Qubit) : Config (Site L) :=
    fun v => if h : v ∈ Blk then qBlk (enum.symm ⟨v, h⟩) else qOut ⟨v, h⟩
  let qOutBool (qOut : Out → Qubit) : Site L → Bool :=
    fun v => if h : v ∈ Blk then false else qubitToBool (qOut ⟨v, h⟩)
  let sCfg : Fin m → Qubit := fun k => boolToQubit (s k)
  let α := condSpinOn (circuitBorn L d U) B i0 (pad B z.1)
  -- Express `φ (mergeCfg qOut sCfg)` directly as a sum over `qBlk : Fin m → Qubit`!
  have hφ_apply : ∀ qOut : Out → Qubit,
      φ (mergeCfg qOut sCfg) =
      ∑ qBlk : Fin m → Qubit, (∏ k : Fin m, (x k).val (sCfg k) (qBlk k)) * ψ (mergeCfg qOut qBlk) := by
    intro qOut
    change applyAllSingles W ψ (mergeCfg qOut sCfg) = _
    rw [applyAllSingles_apply]
    -- Reindex `Config (Site L)` via `Out → Qubit` × `Fin m → Qubit`
    let cfgEqv : ((Out → Qubit) × (Fin m → Qubit)) ≃ Config (Site L) :=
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
      -- Split `∏ v : Site L` into `v ∈ Blk` and `v ∉ Blk`
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun v => v ∈ Blk)]
      have hout1 : ∏ v ∈ univ.filter (fun v => v ∉ Blk),
          (W v).val (mergeCfg qOut sCfg v) (mergeCfg qOut qBlk v) = 1 := by
        apply prod_eq_one; intro v hv
        have hvn : v ∉ Blk := (mem_filter.mp hv).2
        rw [hW_out v hvn]
        simp [mergeCfg, hvn]
      simp only [cfgEqv, Equiv.coe_fn_mk]
      rw [hout1, mul_one]
      have hblk_eq : univ.filter (fun v : Site L => v ∈ Blk) = Blk := by ext v; simp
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
  -- Rewrite `blockTable` as a sum over `qOut` matching `B` and `Yext`!
  unfold blockTable residualTable
  rw [hcond, hborn]
  -- Bijection between matching `y : Site L → Bool` and matching `qOut : Out → Qubit`
  have hbij_qOut :
      ∑ y ∈ univ.filter (fun y : Site L → Bool =>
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
      let y0 : Site L → Bool := fun v =>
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
      have hcfg_eq : configBoolEquiv (Site L) y = mergeCfg (fun v => boolToQubit (y v.1)) sCfg := by
        funext v
        by_cases hv : v ∈ Blk
        · have hvnY : v ∉ Yext := Finset.disjoint_left.mp hY_disj hv
          have h1 := hYB v (mem_union_right Yext hv)
          simp only [pad, mem_union, hv, or_true, ↓reduceDIte, combineRecord, hvnY] at h1
          simp [configBoolEquiv, mergeCfg, hv, sCfg, h1]
        · simp [configBoolEquiv, mergeCfg, hv]
      rw [hi_eq, bornProb, hcfg_eq]
  rw [hbij_qOut]
  -- Now expand `‖φ (mergeCfg qOut sCfg)‖²` via `conj_proj_pauli_expand` and `Fintype.prod_sum`!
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
    -- Match each `k` factor `star ((x k).val (sCfg k) (aBlk k)) * (x k).val (sCfg k) (bBlk k)` with `W† |s_k⟩⟨s_k| W`!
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
  unfold bornTable blockPauliCoeff concreteAxisLaw
  dsimp only
  congr 1
  apply sum_congr rfl; intro P _
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro qOut _
  ring

/-! ## 3. Measurability/Boundedness (`Statistic`) and Table Norm Identities -/

theorem circuitBorn_statistic {L d : ℕ} (x : Site L → Bool) :
    Statistic (fun U => circuitBorn L d U x) := by
  refine ⟨(continuous_circuitBorn L d x).measurable, 1, fun U => ?_⟩
  have hnn : 0 ≤ circuitBorn L d U x := bornProb_nonneg _ x
  have hle : circuitBorn L d U x ≤ 1 := by
    have hsum := circuitBorn_sum L d U
    have hsingle := Finset.single_le_sum (f := fun y => circuitBorn L d U y)
      (fun y _ => bornProb_nonneg _ y) (mem_univ x)
    linarith
  rw [abs_of_nonneg hnn]; exact hle

theorem residualTable_statistic {L d : ℕ} (B Y : Finset (Site L)) (i0 : Site L)
    (b : ↥B → Bool) (y : ↥Y → Bool) :
    Statistic (fun U => residualTable (circuitBorn L d U) B Y i0 b y) := by
  have hm_meas : ∀ (A : Finset (Site L)) (r : Site L → Bool),
      Measurable (fun U => marginalOn (circuitBorn L d U) A r) := fun A r =>
    Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
  have hcond_meas : Measurable (fun U => condSpinOn (circuitBorn L d U) B i0 (pad B b)) := by
    unfold condSpinOn condFalseOn
    have hnum : Measurable fun U =>
        ∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ z i0 = false), circuitBorn L d U x :=
      Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
    have hden := hm_meas B (pad B b)
    have hcf : Measurable fun U =>
        if marginalOn (circuitBorn L d U) B (pad B b) = 0 then (1 / 2 : ℝ)
        else (∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ z i0 = false), circuitBorn L d U x) /
          marginalOn (circuitBorn L d U) B (pad B b) :=
      Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const (hnum.div hden)
    exact (measurable_const.mul hcf).sub measurable_const
  refine ⟨?_, 2, fun U => ?_⟩
  · unfold residualTable
    refine Finset.measurable_sum _ fun x _ => ?_
    exact (measurable_const.sub hcond_meas).mul (continuous_circuitBorn L d x).measurable
  · unfold residualTable
    have hcs_abs : |condSpinOn (circuitBorn L d U) B i0 (pad B b)| ≤ 1 := by
      have ⟨h0, h1⟩ := condFalseOn_bounds (circuitBorn_nonneg L d U) B i0 (pad B b)
      unfold condSpinOn; rw [abs_le]; constructor <;> linarith
    calc |∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
            (signBit (x i0) - condSpinOn (circuitBorn L d U) B i0 (pad B b)) * circuitBorn L d U x|
        ≤ ∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
            |(signBit (x i0) - condSpinOn (circuitBorn L d U) B i0 (pad B b)) * circuitBorn L d U x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
            2 * circuitBorn L d U x := by
          apply sum_le_sum; intro x _
          rw [abs_mul, abs_of_nonneg (circuitBorn_nonneg L d U x)]
          have hs : |signBit (x i0)| ≤ 1 := by cases x i0 <;> simp [signBit]
          have hsub : |signBit (x i0) - condSpinOn (circuitBorn L d U) B i0 (pad B b)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith)
          exact mul_le_mul_of_nonneg_right hsub (circuitBorn_nonneg L d U x)
      _ ≤ ∑ x : Site L → Bool, 2 * circuitBorn L d U x :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun x _ _ => mul_nonneg (by norm_num) (circuitBorn_nonneg L d U x))
      _ = 2 := by rw [← Finset.mul_sum, circuitBorn_sum L d U, mul_one]

/-- Exact identity: `∑ z, tableNorm (blockTable ... U z) = residualNorm (residualTable ... B (Yext ∪ Blk) i0)`. -/
theorem sum_tableNorm_blockTable {L d m : ℕ} {B Yext Blk : Finset (Site L)} (enum : Fin m ≃ ↥Blk)
    (hY_disj : Disjoint Yext Blk) (i0 : Site L)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    (∑ z : (↥B → Bool) × (↥Yext → Bool), tableNorm (blockTable B Yext Blk enum i0 U z)) =
    residualNorm (residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0) := by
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
  simp only [residualNorm, tableNorm, blockTable]
  apply sum_congr rfl; intro b _
  rw [← Equiv.sum_comp recEqv, Fintype.sum_prod_type]
  rfl

/-- Exact identity: `∑ z, eraseAll (blockTable ... U z) = residualNorm (residualTable ... B Yext i0)`. -/
theorem sum_eraseAll_blockTable {L d m : ℕ} {B Yext Blk : Finset (Site L)} (enum : Fin m ≃ ↥Blk)
    (hY_disj : Disjoint Yext Blk) (i0 : Site L)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    (∑ z : (↥B → Bool) × (↥Yext → Bool), eraseAll (blockTable B Yext Blk enum i0 U z)) =
    residualNorm (residualTable (circuitBorn L d U) B Yext i0) := by
  rw [Fintype.sum_prod_type]
  unfold residualNorm eraseAll blockTable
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
  have hsum_out := sumOut_residualTable (circuitBorn L d U) B (Yext ∪ Blk) Blk i0 b
    (fun v => y_ext ⟨v.1, hmemY v⟩)
  -- Match `∑ s : Bits m` with `sumOut Blk`
  have hlhs : (∑ s : Bits m, residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0 b
      (combineRecord enum y_ext s)) =
      sumOut Blk (residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0) b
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

/-- Exact identity: `∑ z, eraseOne (blockTable ... U z) k = residualNorm (residualTable ... B (Yext ∪ Blk.erase (enum k)) i0)`. -/
theorem sum_eraseOne_blockTable {L d m : ℕ} {B Yext Blk : Finset (Site L)} (enum : Fin m ≃ ↥Blk)
    (hY_disj : Disjoint Yext Blk) (i0 : Site L) (k : Fin m)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    (∑ z : (↥B → Bool) × (↥Yext → Bool), eraseOne (blockTable B Yext Blk enum i0 U z) k) =
    residualNorm (residualTable (circuitBorn L d U) B (Yext ∪ Blk.erase (enum k).1) i0) := by
  let vk : Site L := (enum k).1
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
  unfold residualNorm eraseOne blockTable
  apply sum_congr rfl; intro b _
  rw [← Equiv.sum_comp recEqv, Fintype.sum_prod_type]
  apply sum_congr rfl; intro y_ext _
  rw [← Equiv.sum_comp bitsEqv, Fintype.sum_prod_type]
  apply sum_congr rfl; intro r _
  -- Sum over `bitv : Bool` of `|(p (r, bitv) + p (r, !bitv)) / 2|` = `|p (r, false) + p (r, true)|`!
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
  -- equals `residualTable ... (Yext ∪ Blk.erase vk) (recEqv (y_ext, r))` via `sumOut_residualTable`!
  let y' : ↥((Yext ∪ Blk) \ {vk}) → Bool :=
    fun v => recEqv (y_ext, r) ⟨v.1, by rw [← hsdiff]; exact v.2⟩
  have hsum_out := sumOut_residualTable (circuitBorn L d U) B (Yext ∪ Blk) {vk} i0 b y'
  have hlhs : residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0 b
        (combineRecord enum y_ext (splitBits r true)) +
      residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0 b
        (combineRecord enum y_ext (splitBits r false)) =
      sumOut {vk} (residualTable (circuitBorn L d U) B (Yext ∪ Blk) i0) b y' := by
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

/-! ## 4. Concrete `FinalLayer.SingleData.gates` on the 2D Random Circuit -/

/-- Expected residual norm of the concrete 2D random circuit `circuitBorn L d U`
with window `B`, retained old set `C`, and target `i0`. -/
def meanResidual (L d : ℕ) (B C : Finset (Site L)) (i0 : Site L) : ℝ :=
  ∫ U, residualNorm (residualTable (circuitBorn L d U) B C i0)
    ∂circuitHaar (Fin (circuitEdges L d).length)

/-- **Concrete Single-Site Deletion Theorem (`FinalLayer.SingleData.gates`, SM Eq. S47):**
For the ACTUAL depth-`d` four-matching 2D random circuit (`L ≥ 2, d ≥ 2`) under `circuitHaar`,
deleting a uniform random site from ANY nonempty old block `Blk` (`|Blk| ≤ M`, disjoint from
`B ∪ Yext ∪ {i0}`) satisfies `FinalLayer.SingleData M`! -/
theorem concrete_block_singleData {L d M : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (B Yext Blk : Finset (Site L)) {i0 : Site L}
    (hB_disj : Disjoint Blk B) (hY_disj : Disjoint Blk Yext) (hi_disj : i0 ∉ Blk)
    (hpos : 0 < Blk.card) (hM : Blk.card ≤ M) :
    SingleData M
      ((∑ v ∈ Blk, meanResidual L d B (Yext ∪ Blk.erase v) i0) / (Blk.card : ℝ))
      (meanResidual L d B (Yext ∪ Blk) i0)
      (meanResidual L d B Yext i0) := by
  let m := Blk.card
  let enum : Fin m ≃ ↥Blk := (Fintype.equivFinOfCardEq (Fintype.card_coe Blk)).symm
  let V : Cube m (Gate Qubit) → Fin (circuitEdges L d).length → Gate EdgeSpace :=
    fun x => absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
      (blockSingles Blk enum x)
  have hsd := SingleData.gates (M := M) haarU2 concreteAxisLaw haarU4 m hpos hM
    V (measurable_blockAbsorb hL hd Blk enum) measurable_dirU2
    (blockTable B Yext Blk enum i0)
    (fun z s => residualTable_statistic B (Yext ∪ Blk) i0 z.1 (combineRecord enum z.2 s))
    (blockPauliCoeff B Yext Blk enum i0)
    (fun _ _ P k => pauliA (P k))
    (fun _ _ P k => pauliB (P k))
    (fun x U z => blockTable_leftAction_eq_bornTable hL hd enum hB_disj hY_disj hi_disj x U z)
  have hdisj_sym : Disjoint Yext Blk := hY_disj.symm
  have hnorm_eq :
      (∫ U, ∑ z, tableNorm (blockTable B Yext Blk enum i0 U z)
        ∂Measure.pi (fun _ : Fin (circuitEdges L d).length => haarU4)) =
      meanResidual L d B (Yext ∪ Blk) i0 := by
    unfold meanResidual circuitHaar
    congr 1; funext U
    exact sum_tableNorm_blockTable enum hdisj_sym i0 U
  have hall_eq :
      (∫ U, ∑ z, eraseAll (blockTable B Yext Blk enum i0 U z)
        ∂Measure.pi (fun _ : Fin (circuitEdges L d).length => haarU4)) =
      meanResidual L d B Yext i0 := by
    unfold meanResidual circuitHaar
    congr 1; funext U
    exact sum_eraseAll_blockTable enum hdisj_sym i0 U
  have hone_eq :
      (∑ k : Fin m, ∫ U, ∑ z, eraseOne (blockTable B Yext Blk enum i0 U z) k
        ∂Measure.pi (fun _ : Fin (circuitEdges L d).length => haarU4)) / (m : ℝ) =
      (∑ v ∈ Blk, meanResidual L d B (Yext ∪ Blk.erase v) i0) / (Blk.card : ℝ) := by
    congr 1
    have hterm : ∀ k : Fin m,
        (∫ U, ∑ z, eraseOne (blockTable B Yext Blk enum i0 U z) k
          ∂Measure.pi (fun _ : Fin (circuitEdges L d).length => haarU4)) =
        meanResidual L d B (Yext ∪ Blk.erase (enum k).1) i0 := fun k => by
      unfold meanResidual circuitHaar
      congr 1; funext U
      exact sum_eraseOne_blockTable enum hdisj_sym i0 k U
    simp_rw [hterm]
    refine Finset.sum_bij (fun k _ => (enum k).1) ?_ ?_ ?_ ?_
    · intro k _; exact (enum k).2
    · intro k₁ _ k₂ _ heq; exact enum.injective (Subtype.ext heq)
    · intro v hv; exact ⟨enum.symm ⟨v, hv⟩, mem_univ _, by simp⟩
    · intro _ _; rfl
  rwa [hnorm_eq, hall_eq, hone_eq] at hsd

/-! ## 5. Symmetric Subset-Pair Recurrence (`SingleData` for `m` Disjoint Blocks) -/

/-- Given `m` disjoint nonempty blocks `blk : Fin m → Finset (Site L)` inside `Y`,
the expected residual norm when each block in `I_single` has 1 uniform random site deleted
and each block in `I_full` is fully deleted! -/
def blockConfigErr (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) (I_single I_full : Finset (Fin m)) : ℝ :=
  let RepS := ∀ a : ↥I_single, ↥(blk a.1)
  (∑ rep : RepS,
    meanResidual L d B
      (Y \ ((I_full.biUnion blk) ∪ (univ.image fun a : ↥I_single => (rep a).1))) i0) /
    (∏ a ∈ I_single, (blk a).card : ℝ)

/-- Symmetric average of `blockConfigErr` over all disjoint `(I_single, I_full)` of sizes `(j, s)`. -/
def symPairSet (m j s : ℕ) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (univ.powersetCard j ×ˢ univ.powersetCard s).filter fun p => Disjoint p.1 p.2

def symBlockErr (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) (j s : ℕ) : ℝ :=
  let P := symPairSet m j s
  if P.card = 0 then 0 else
  (∑ p ∈ P, blockConfigErr L d B Y i0 blk p.1 p.2) / (P.card : ℝ)

/-- Inserting a fresh block `k ∉ I_single ∪ I_full` into `I_single` vs keeping it vs inserting it
into `I_full` satisfies `SingleData M`! -/
theorem blockConfigErr_singleData {L d M m : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (B Y : Finset (Site L)) {i0 : Site L} (blk : Fin m → Finset (Site L))
    (hY_disj : Disjoint Y B) (hi_notY : i0 ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (blk k₁) (blk k₂))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (I_single I_full : Finset (Fin m)) (k : Fin m)
    (hkS : k ∉ I_single) (hkF : k ∉ I_full) :
    SingleData M
      (blockConfigErr L d B Y i0 blk (insert k I_single) I_full)
      (blockConfigErr L d B Y i0 blk I_single I_full)
      (blockConfigErr L d B Y i0 blk I_single (insert k I_full)) := by
  let RepS := ∀ a : ↥I_single, ↥(blk a.1)
  let N : ℝ := (∏ a ∈ I_single, (blk a).card : ℝ)
  have hN_pos : 0 < N := by
    unfold N; exact_mod_cast Finset.prod_pos fun a _ => hpos a
  let E_rest : RepS → Finset (Site L) := fun rep =>
    (I_full.biUnion blk) ∪ (univ.image fun a : ↥I_single => (rep a).1)
  let Yext : RepS → Finset (Site L) := fun rep => (Y \ E_rest rep) \ blk k
  -- For each fixed `rep : RepS`, apply `concrete_block_singleData` on block `blk k`!
  have hrep_sd : ∀ rep : RepS,
      SingleData M
        ((∑ v ∈ blk k, meanResidual L d B (Yext rep ∪ (blk k).erase v) i0) / ((blk k).card : ℝ))
        (meanResidual L d B (Yext rep ∪ blk k) i0)
        (meanResidual L d B (Yext rep) i0) := fun rep =>
    concrete_block_singleData hL hd B (Yext rep) (blk k)
      (Disjoint.mono_left (hsub k) hY_disj)
      disjoint_sdiff_self_right
      (fun h => hi_notY (hsub k h))
      (hpos k) (hM k)
  -- Mix over `rep : RepS` with uniform weight `1 / N`!
  have hmix := SingleData.mix (K := RepS) (fun _ : RepS => (1 : ℝ) / N)
    (fun rep => (∑ v ∈ blk k, meanResidual L d B (Yext rep ∪ (blk k).erase v) i0) / ((blk k).card : ℝ))
    (fun rep => meanResidual L d B (Yext rep ∪ blk k) i0)
    (fun rep => meanResidual L d B (Yext rep) i0)
    (fun _ => div_nonneg zero_le_one hN_pos.le) hrep_sd
  -- Show the three set expressions simplify identically to `blockConfigErr`!
  have hdisj_k : ∀ rep : RepS, Disjoint (blk k) (E_rest rep) := by
    intro rep
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_biUnion_right]
      intro j hj; exact hpw k j (fun he => hkF (he ▸ hj))
    · rw [Finset.disjoint_right]
      intro v hv
      rcases mem_image.mp hv with ⟨a, _, rfl⟩
      exact Finset.disjoint_right.mp (hpw k a.1 (fun he => hkS (he ▸ a.2))) (rep a).2
  have hset_keep : ∀ rep : RepS, Yext rep ∪ blk k = Y \ E_rest rep := by
    intro rep
    ext v; simp only [Yext, mem_union, mem_sdiff]
    constructor
    · rintro (⟨⟨hvY, hvE⟩, _⟩ | hvk)
      · exact ⟨hvY, hvE⟩
      · exact ⟨hsub k hvk, Finset.disjoint_left.mp (hdisj_k rep) hvk⟩
    · rintro ⟨hvY, hvE⟩
      by_cases hvk : v ∈ blk k
      · exact Or.inr hvk
      · exact Or.inl ⟨⟨hvY, hvE⟩, hvk⟩
  have hset_del : ∀ rep : RepS,
      Yext rep = Y \ (((insert k I_full).biUnion blk) ∪ (univ.image fun a : ↥I_single => (rep a).1)) := by
    intro rep
    rw [Finset.biUnion_insert]
    ext v; simp only [Yext, E_rest, mem_sdiff, mem_union]
    tauto
  have hset_one : ∀ (rep : RepS) (v : Site L) (hv : v ∈ blk k),
      Yext rep ∪ (blk k).erase v = Y \ (E_rest rep ∪ {v}) := by
    intro rep v hv
    ext u; simp only [Yext, mem_union, mem_sdiff, mem_erase, mem_singleton]
    constructor
    · rintro (⟨⟨huY, huE⟩, huK⟩ | ⟨hne, huK⟩)
      · exact ⟨huY, fun h => h.elim huE (fun he => huK (he ▸ hv))⟩
      · exact ⟨hsub k huK, fun h => h.elim (Finset.disjoint_left.mp (hdisj_k rep) huK) hne⟩
    · rintro ⟨huY, huNot⟩
      by_cases huK : u ∈ blk k
      · exact Or.inr ⟨fun he => huNot (Or.inr he), huK⟩
      · exact Or.inl ⟨⟨huY, fun h => huNot (Or.inl h)⟩, huK⟩
  -- Identify the 3 mixed sums with `blockConfigErr`
  have hmid : (∑ rep : RepS, (1 / N) * meanResidual L d B (Yext rep ∪ blk k) i0) =
      blockConfigErr L d B Y i0 blk I_single I_full := by
    simp_rw [hset_keep, ← Finset.mul_sum, one_div, ← div_eq_inv_mul]; rfl
  have hrhs : (∑ rep : RepS, (1 / N) * meanResidual L d B (Yext rep) i0) =
      blockConfigErr L d B Y i0 blk I_single (insert k I_full) := by
    simp_rw [hset_del, ← Finset.mul_sum, one_div, ← div_eq_inv_mul]; rfl
  have hlhs : (∑ rep : RepS, (1 / N) *
      ((∑ v ∈ blk k, meanResidual L d B (Yext rep ∪ (blk k).erase v) i0) / ((blk k).card : ℝ))) =
      blockConfigErr L d B Y i0 blk (insert k I_single) I_full := by
    let RepIns := ∀ a : ↥(insert k I_single), ↥(blk a.1)
    let repEqv : (RepS × ↥(blk k)) ≃ RepIns :=
      { toFun := fun p a =>
          if h : a.1 = k then ⟨p.2.1, by rw [h]; exact p.2.2⟩
          else p.1 ⟨a.1, (mem_insert.mp a.2).resolve_left h⟩
        invFun := fun r =>
          (fun a => r ⟨a.1, mem_insert_of_mem a.2⟩, r ⟨k, mem_insert_self k I_single⟩)
        left_inv := fun ⟨rep, vk⟩ => by
          apply Prod.ext
          · funext a
            have hne : a.1 ≠ k := fun he => hkS (he ▸ a.2)
            simp [hne]
          · simp
        right_inv := fun r => by
          funext a
          by_cases h : a.1 = k
          · have ha : a = ⟨k, mem_insert_self k I_single⟩ := Subtype.ext h
            subst ha; simp
          · simp [h] }
    unfold blockConfigErr; dsimp only
    rw [Finset.prod_insert hkS, ← Equiv.sum_comp repEqv, Fintype.sum_prod_type]
    have hsum_eq : ∀ rep : RepS,
        (∑ v ∈ blk k, meanResidual L d B (Yext rep ∪ (blk k).erase v) i0) =
        ∑ vk : ↥(blk k), meanResidual L d B
          (Y \ ((I_full.biUnion blk) ∪ (univ.image fun a : ↥(insert k I_single) => (repEqv (rep, vk) a).1))) i0 := by
      intro rep
      rw [← Finset.sum_coe_sort (blk k)]
      apply sum_congr rfl; intro vk _
      rw [hset_one rep vk.1 vk.2]
      congr 2
      ext u
      simp only [E_rest, mem_union, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ((hF | ⟨a, rfl⟩) | rfl)
        · exact Or.inl hF
        · right; refine ⟨⟨a.1, mem_insert_of_mem a.2⟩, ?_⟩
          have hne : a.1 ≠ k := fun he => hkS (he ▸ a.2)
          simp [repEqv, hne]
        · right; refine ⟨⟨k, mem_insert_self k I_single⟩, ?_⟩
          simp [repEqv]
      · rintro (hF | ⟨a, rfl⟩)
        · exact Or.inl (Or.inl hF)
        · by_cases ha : a.1 = k
          · right; simp [repEqv, ha]
          · left; right; refine ⟨⟨a.1, (mem_insert.mp a.2).resolve_left ha⟩, ?_⟩
            simp [repEqv, ha]
    simp_rw [hsum_eq, one_div, ← div_eq_inv_mul, div_div, ← Finset.sum_div]
    rfl
  rwa [hlhs, hmid, hrhs] at hmix

/-- Double-counting symmetrization: `symBlockErr` satisfies `SingleData M` for ALL `j + 1 + s ≤ m`! -/
theorem symBlockErr_singleData {L d M m : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (B Y : Finset (Site L)) {i0 : Site L} (blk : Fin m → Finset (Site L))
    (hY_disj : Disjoint Y B) (hi_notY : i0 ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (blk k₁) (blk k₂))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    {j s : ℕ} (hjs : j + 1 + s ≤ m) :
    SingleData M
      (symBlockErr L d B Y i0 blk (j + 1) s)
      (symBlockErr L d B Y i0 blk j s)
      (symBlockErr L d B Y i0 blk j (s + 1)) := by
  -- Define the set of valid triples `Tri := {(A, C, k) | (A, C) ∈ symPairSet m j s, k ∉ A ∪ C}`
  let Tri : Finset ((Finset (Fin m) × Finset (Fin m)) × Fin m) :=
    (symPairSet m j s ×ˢ (univ : Finset (Fin m))).filter fun t => t.2 ∉ t.1.1 ∧ t.2 ∉ t.1.2
  have hTri_card : Tri.card = (symPairSet m j s).card * (m - j - s) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (t := symPairSet m j s) (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)]
    have hfib : ∀ p ∈ symPairSet m j s,
        (Tri.filter fun t => t.1 = p).card = m - j - s := by
      intro p hp
      have hp' := mem_filter.mp hp
      have hA : p.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
      have hC : p.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
      have hdisj : Disjoint p.1 p.2 := hp'.2
      have hbij : (Tri.filter fun t => t.1 = p).card = (univ \ (p.1 ∪ p.2)).card := by
        refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
        · intro t ht
          have h1 := mem_filter.mp ht
          have h2 := mem_filter.mp h1.1
          rw [h1.2] at h2
          exact mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim h2.2.1 h2.2.2⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          exact Prod.ext ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm) heq
        · intro k hk
          have hkn := (mem_sdiff.mp hk).2
          refine ⟨(p, k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_univ k⟩,
            fun h => hkn (mem_union_left _ h), fun h => hkn (mem_union_right _ h)⟩, rfl⟩, rfl⟩
      rw [hbij, card_sdiff (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdisj,
          hA, hC]
      omega
    rw [sum_congr rfl fun p hp => by rw [← Finset.card_eq_sum_ones, hfib p hp],
        Finset.sum_const, smul_eq_mul]
  -- Also count fibers of `(A, C, k) ↦ (insert k A, C)` (always `j + 1`) and `(A, C, k) ↦ (A, insert k C)` (always `s + 1`)!
  have hTri_card_lhs : Tri.card = (symPairSet m (j + 1) s).card * (j + 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun t : (Finset (Fin m) × Finset (Fin m)) × Fin m => (insert t.2 t.1.1, t.1.2))
      (t := symPairSet m (j + 1) s) ?_]
    · have hfib : ∀ q ∈ symPairSet m (j + 1) s,
          (Tri.filter fun t => (insert t.2 t.1.1, t.1.2) = q).card = j + 1 := by
        intro q hq
        have hq' := mem_filter.mp hq
        have hA' : q.1.card = j + 1 := (mem_powersetCard.mp (mem_product.mp hq'.1).1).2
        have hC : q.2.card = s := (mem_powersetCard.mp (mem_product.mp hq'.1).2).2
        have hdisj : Disjoint q.1 q.2 := hq'.2
        have hbij : (Tri.filter fun t => (insert t.2 t.1.1, t.1.2) = q).card = q.1.card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht
            have heq := (mem_filter.mp ht).2
            have h1 := congrArg Prod.fst heq
            rw [← h1]; exact mem_insert_self _ _
          · intro t₁ ht₁ t₂ ht₂ hk
            dsimp only at hk
            have h1 := mem_filter.mp ht₁; have h2 := mem_filter.mp ht₂
            have h1T := mem_filter.mp h1.1; have h2T := mem_filter.mp h2.1
            have hC_eq : t₁.1.2 = t₂.1.2 :=
              (congrArg Prod.snd h1.2).trans (congrArg Prod.snd h2.2).symm
            have hA_ins : insert t₁.2 t₁.1.1 = insert t₂.2 t₂.1.1 :=
              (congrArg Prod.fst h1.2).trans (congrArg Prod.fst h2.2).symm
            have hA_eq : t₁.1.1 = t₂.1.1 := by
              rw [← erase_insert h1T.2.1, hA_ins, hk, erase_insert h2T.2.1]
            exact Prod.ext (Prod.ext hA_eq hC_eq) hk
          · intro k hk
            refine ⟨((q.1.erase k, q.2), k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
                rw [card_erase_of_mem hk, hA']; omega⟩,
                mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩,
              Disjoint.mono_left (erase_subset _ _) hdisj⟩, mem_univ k⟩,
              not_mem_erase k q.1, Finset.disjoint_left.mp hdisj hk⟩,
              Prod.ext (insert_erase hk) rfl⟩, rfl⟩
        rw [hbij, hA']
      rw [sum_congr rfl fun q hq => by rw [← Finset.card_eq_sum_ones, hfib q hq],
          Finset.sum_const, smul_eq_mul]
    · intro t ht
      have ht' := mem_filter.mp ht
      have hp' := mem_filter.mp (mem_product.mp ht'.1).1
      have hA : t.1.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
      have hC : t.1.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_insert_of_not_mem ht'.2.1, hA]⟩,
        mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩,
        Finset.disjoint_insert_left.mpr ⟨ht'.2.2, hp'.2⟩⟩
  have hTri_card_rhs : Tri.card = (symPairSet m j (s + 1)).card * (s + 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun t : (Finset (Fin m) × Finset (Fin m)) × Fin m => (t.1.1, insert t.2 t.1.2))
      (t := symPairSet m j (s + 1)) ?_]
    · have hfib : ∀ q ∈ symPairSet m j (s + 1),
          (Tri.filter fun t => (t.1.1, insert t.2 t.1.2) = q).card = s + 1 := by
        intro q hq
        have hq' := mem_filter.mp hq
        have hA : q.1.card = j := (mem_powersetCard.mp (mem_product.mp hq'.1).1).2
        have hC' : q.2.card = s + 1 := (mem_powersetCard.mp (mem_product.mp hq'.1).2).2
        have hdisj : Disjoint q.1 q.2 := hq'.2
        have hbij : (Tri.filter fun t => (t.1.1, insert t.2 t.1.2) = q).card = q.2.card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht
            have h2 := congrArg Prod.snd (mem_filter.mp ht).2
            rw [← h2]; exact mem_insert_self _ _
          · intro t₁ ht₁ t₂ ht₂ hk
            dsimp only at hk
            have h1 := mem_filter.mp ht₁; have h2 := mem_filter.mp ht₂
            have h1T := mem_filter.mp h1.1; have h2T := mem_filter.mp h2.1
            have hA_eq : t₁.1.1 = t₂.1.1 :=
              (congrArg Prod.fst h1.2).trans (congrArg Prod.fst h2.2).symm
            have hC_ins : insert t₁.2 t₁.1.2 = insert t₂.2 t₂.1.2 :=
              (congrArg Prod.snd h1.2).trans (congrArg Prod.snd h2.2).symm
            have hC_eq : t₁.1.2 = t₂.1.2 := by
              rw [← erase_insert h1T.2.2, hC_ins, hk, erase_insert h2T.2.2]
            exact Prod.ext (Prod.ext hA_eq hC_eq) hk
          · intro k hk
            refine ⟨((q.1, q.2.erase k), k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
                mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hk, hC']; omega⟩⟩,
              Disjoint.mono_right (erase_subset _ _) hdisj⟩, mem_univ k⟩,
              Finset.disjoint_right.mp hdisj hk, not_mem_erase k q.2⟩,
              Prod.ext rfl (insert_erase hk)⟩, rfl⟩
        rw [hbij, hC']
      rw [sum_congr rfl fun q hq => by rw [← Finset.card_eq_sum_ones, hfib q hq],
          Finset.sum_const, smul_eq_mul]
    · intro t ht
      have ht' := mem_filter.mp ht
      have hp' := mem_filter.mp (mem_product.mp ht'.1).1
      have hA : t.1.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
      have hC : t.1.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
        mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_not_mem ht'.2.2, hC]⟩⟩,
        Finset.disjoint_insert_right.mpr ⟨ht'.2.1, hp'.2⟩⟩
  -- `Tri` is nonempty because `j + 1 + s ≤ m`!
  have hTri_pos : 0 < Tri.card := by
    let A0 : Finset (Fin m) := univ.filter fun a => a.1 < j
    let C0 : Finset (Fin m) := univ.filter fun a => j ≤ a.1 ∧ a.1 < j + s
    let k0 : Fin m := ⟨j + s, by omega⟩
    have hA0 : A0.card = j := by
      have hbij : A0.card = (range j).card := by
        refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
        · intro a ha; exact mem_range.mpr (mem_filter.mp ha).2
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro n hn; exact ⟨⟨n, by have := mem_range.mp hn; omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hn⟩, rfl⟩
      rw [hbij, card_range]
    have hC0 : C0.card = s := by
      have hbij : C0.card = (range s).card := by
        refine Finset.card_bij (fun a _ => a.1 - j) ?_ ?_ ?_
        · intro a ha; have h := (mem_filter.mp ha).2; exact mem_range.mpr (by dsimp only; omega)
        · intro a₁ ha₁ a₂ ha₂ h
          dsimp only at h
          have h1 := (mem_filter.mp ha₁).2; have h2 := (mem_filter.mp ha₂).2
          exact Fin.ext (by omega)
        · intro n hn
          have hn' := mem_range.mp hn
          exact ⟨⟨j + n, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            by dsimp only; omega⟩
      rw [hbij, card_range]
    have hdj : Disjoint A0 C0 := by
      rw [Finset.disjoint_left]; intro a ha hc
      have h1 := (mem_filter.mp ha).2; have h2 := (mem_filter.mp hc).2; omega
    have hmem : ((A0, C0), k0) ∈ Tri :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
        mem_powersetCard.mpr ⟨subset_univ _, hA0⟩, mem_powersetCard.mpr ⟨subset_univ _, hC0⟩⟩,
        hdj⟩, mem_univ k0⟩,
        by simp [A0, k0], by simp [C0, k0]⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hP_pos : 0 < (symPairSet m j s).card := by
    have : 0 < (symPairSet m j s).card * (m - j - s) := hTri_card ▸ hTri_pos
    exact Nat.pos_of_mul_pos_right this
  have hPl_pos : 0 < (symPairSet m (j + 1) s).card := by
    have : 0 < (symPairSet m (j + 1) s).card * (j + 1) := hTri_card_lhs ▸ hTri_pos
    exact Nat.pos_of_mul_pos_right this
  have hPr_pos : 0 < (symPairSet m j (s + 1)).card := by
    have : 0 < (symPairSet m j (s + 1)).card * (s + 1) := hTri_card_rhs ▸ hTri_pos
    exact Nat.pos_of_mul_pos_right this
  -- Apply `SingleData.mix` uniformly over `t : ↥Tri` with weight `1 / Tri.card`!
  have hmix := SingleData.mix (fun _ : ↥Tri => (1 : ℝ) / (Tri.card : ℝ))
    (fun t => blockConfigErr L d B Y i0 blk (insert t.1.2 t.1.1.1) t.1.1.2)
    (fun t => blockConfigErr L d B Y i0 blk t.1.1.1 t.1.1.2)
    (fun t => blockConfigErr L d B Y i0 blk t.1.1.1 (insert t.1.2 t.1.1.2))
    (fun _ => by positivity)
    (fun t => blockConfigErr_singleData hL hd B Y blk hY_disj hi_notY hsub hpw hpos hM
      t.1.1.1 t.1.1.2 t.1.2 (mem_filter.mp t.2).2.1 (mem_filter.mp t.2).2.2)
  -- Helper to collapse fiberwise uniform averages
  have hcollapse : ∀ {P' : Finset (Finset (Fin m) × Finset (Fin m))} {mult : ℕ}
      (f : Finset (Fin m) × Finset (Fin m) → ℝ)
      (g : ((Finset (Fin m) × Finset (Fin m)) × Fin m) → Finset (Fin m) × Finset (Fin m))
      (_ : ∀ t ∈ Tri, g t ∈ P')
      (hfib : ∀ q ∈ P', (Tri.filter fun t => g t = q).card = mult)
      (hcard : Tri.card = P'.card * mult) (hP' : 0 < P'.card),
      (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) * f (g t.1)) = (∑ q ∈ P', f q) / (P'.card : ℝ) := by
    intro P' mult f g hmap hfib hcard hP'
    rw [← Finset.mul_sum, Finset.sum_coe_sort Tri (fun t => f (g t)),
        ← Finset.sum_fiberwise_of_maps_to hmap]
    have hconst : ∀ q ∈ P', ∑ t ∈ Tri.filter (fun t => g t = q), f (g t) = (mult : ℝ) * f q := by
      intro q hq
      have heq : ∀ t ∈ Tri.filter (fun t => g t = q), f (g t) = f q :=
        fun t ht => by rw [(mem_filter.mp ht).2]
      rw [sum_congr rfl heq, Finset.sum_const, hfib q hq, nsmul_eq_mul]
    rw [sum_congr rfl hconst, ← Finset.mul_sum, hcard, Nat.cast_mul]
    have hm_ne : (mult : ℝ) ≠ 0 := by
      intro hm0
      have hm0' : mult = 0 := Nat.cast_eq_zero.mp hm0
      rw [hm0', mul_zero] at hcard
      omega
    have hP_ne : (P'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP'.ne'
    field_simp [hm_ne, hP_ne]
    ring
  -- Evaluate the three mixed sums!
  have hlhs : (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) *
      blockConfigErr L d B Y i0 blk (insert t.1.2 t.1.1.1) t.1.1.2) =
      symBlockErr L d B Y i0 blk (j + 1) s := by
    unfold symBlockErr; rw [if_neg hPl_pos.ne']
    exact hcollapse (fun q => blockConfigErr L d B Y i0 blk q.1 q.2)
      (fun t => (insert t.2 t.1.1, t.1.2))
      (fun t ht => by
        have ht' := mem_filter.mp ht
        have hp' := mem_filter.mp (mem_product.mp ht'.1).1
        have hA : t.1.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
        have hC : t.1.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_not_mem ht'.2.1, hA]⟩,
          mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩,
          Finset.disjoint_insert_left.mpr ⟨ht'.2.2, hp'.2⟩⟩)
      (fun q hq => by
        have hq' := mem_filter.mp hq
        have hA' : q.1.card = j + 1 := (mem_powersetCard.mp (mem_product.mp hq'.1).1).2
        have hC : q.2.card = s := (mem_powersetCard.mp (mem_product.mp hq'.1).2).2
        have hdisj : Disjoint q.1 q.2 := hq'.2
        have hbij : (Tri.filter fun t => (insert t.2 t.1.1, t.1.2) = q).card = q.1.card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht; have h1 := congrArg Prod.fst (mem_filter.mp ht).2; rw [← h1]; exact mem_insert_self _ _
          · intro t₁ ht₁ t₂ ht₂ hk
            dsimp only at hk
            have h1 := mem_filter.mp ht₁; have h2 := mem_filter.mp ht₂
            have h1T := mem_filter.mp h1.1; have h2T := mem_filter.mp h2.1
            have hC_eq : t₁.1.2 = t₂.1.2 := (congrArg Prod.snd h1.2).trans (congrArg Prod.snd h2.2).symm
            have hA_ins : insert t₁.2 t₁.1.1 = insert t₂.2 t₂.1.1 := (congrArg Prod.fst h1.2).trans (congrArg Prod.fst h2.2).symm
            have hA_eq : t₁.1.1 = t₂.1.1 := by rw [← erase_insert h1T.2.1, hA_ins, hk, erase_insert h2T.2.1]
            exact Prod.ext (Prod.ext hA_eq hC_eq) hk
          · intro k hk
            refine ⟨((q.1.erase k, q.2), k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hk, hA']; omega⟩,
                mem_powersetCard.mpr ⟨subset_univ _, hC⟩⟩,
              Disjoint.mono_left (erase_subset _ _) hdisj⟩, mem_univ k⟩,
              not_mem_erase k q.1, Finset.disjoint_left.mp hdisj hk⟩, Prod.ext (insert_erase hk) rfl⟩, rfl⟩
        rw [hbij, hA'])
      hTri_card_lhs hPl_pos
  have hmid : (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) *
      blockConfigErr L d B Y i0 blk t.1.1.1 t.1.1.2) =
      symBlockErr L d B Y i0 blk j s := by
    unfold symBlockErr; rw [if_neg hP_pos.ne']
    exact hcollapse (fun q => blockConfigErr L d B Y i0 blk q.1 q.2) Prod.fst
      (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)
      (fun p hp => by
        have hp' := mem_filter.mp hp
        have hA : p.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
        have hC : p.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
        have hdisj : Disjoint p.1 p.2 := hp'.2
        have hbij : (Tri.filter fun t => t.1 = p).card = (univ \ (p.1 ∪ p.2)).card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht
            have h1 := mem_filter.mp ht; have h2 := mem_filter.mp h1.1; rw [h1.2] at h2
            exact mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim h2.2.1 h2.2.2⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            exact Prod.ext ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm) heq
          · intro k hk
            have hkn := (mem_sdiff.mp hk).2
            refine ⟨(p, k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp, mem_univ k⟩,
              fun h => hkn (mem_union_left _ h), fun h => hkn (mem_union_right _ h)⟩, rfl⟩, rfl⟩
        rw [hbij, card_sdiff (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdisj,
            hA, hC]; omega)
      hTri_card hP_pos
  have hrhs : (∑ t : ↥Tri, (1 / (Tri.card : ℝ)) *
      blockConfigErr L d B Y i0 blk t.1.1.1 (insert t.1.2 t.1.1.2)) =
      symBlockErr L d B Y i0 blk j (s + 1) := by
    unfold symBlockErr; rw [if_neg hPr_pos.ne']
    exact hcollapse (fun q => blockConfigErr L d B Y i0 blk q.1 q.2)
      (fun t => (t.1.1, insert t.2 t.1.2))
      (fun t ht => by
        have ht' := mem_filter.mp ht
        have hp' := mem_filter.mp (mem_product.mp ht'.1).1
        have hA : t.1.1.card = j := (mem_powersetCard.mp (mem_product.mp hp'.1).1).2
        have hC : t.1.2.card = s := (mem_powersetCard.mp (mem_product.mp hp'.1).2).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
          mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_not_mem ht'.2.2, hC]⟩⟩,
          Finset.disjoint_insert_right.mpr ⟨ht'.2.1, hp'.2⟩⟩)
      (fun q hq => by
        have hq' := mem_filter.mp hq
        have hA : q.1.card = j := (mem_powersetCard.mp (mem_product.mp hq'.1).1).2
        have hC' : q.2.card = s + 1 := (mem_powersetCard.mp (mem_product.mp hq'.1).2).2
        have hdisj : Disjoint q.1 q.2 := hq'.2
        have hbij : (Tri.filter fun t => (t.1.1, insert t.2 t.1.2) = q).card = q.2.card := by
          refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
          · intro t ht; have h2 := congrArg Prod.snd (mem_filter.mp ht).2; rw [← h2]; exact mem_insert_self _ _
          · intro t₁ ht₁ t₂ ht₂ hk
            dsimp only at hk
            have h1 := mem_filter.mp ht₁; have h2 := mem_filter.mp ht₂
            have h1T := mem_filter.mp h1.1; have h2T := mem_filter.mp h2.1
            have hA_eq : t₁.1.1 = t₂.1.1 := (congrArg Prod.fst h1.2).trans (congrArg Prod.fst h2.2).symm
            have hC_ins : insert t₁.2 t₁.1.2 = insert t₂.2 t₂.1.2 := (congrArg Prod.snd h1.2).trans (congrArg Prod.snd h2.2).symm
            have hC_eq : t₁.1.2 = t₂.1.2 := by rw [← erase_insert h1T.2.2, hC_ins, hk, erase_insert h2T.2.2]
            exact Prod.ext (Prod.ext hA_eq hC_eq) hk
          · intro k hk
            refine ⟨((q.1, q.2.erase k), k), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩,
                mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hk, hC']; omega⟩⟩,
              Disjoint.mono_right (erase_subset _ _) hdisj⟩, mem_univ k⟩,
              Finset.disjoint_right.mp hdisj hk, not_mem_erase k q.2⟩, Prod.ext rfl (insert_erase hk)⟩, rfl⟩
        rw [hbij, hC'])
      hTri_card_rhs hPr_pos
  rwa [hlhs, hmid, hrhs] at hmix

/-- Endpoint `symBlockErr ... m 0` equals `blockConfigErr ... univ ∅` (1 uniform random site per block)! -/
theorem symBlockErr_full_single (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) :
    symBlockErr L d B Y i0 blk m 0 = blockConfigErr L d B Y i0 blk univ ∅ := by
  have hsing : symPairSet m m 0 = {(univ, ∅)} := by
    ext ⟨A, C⟩
    simp only [symPairSet, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
      mem_singleton, Prod.mk.injEq, card_eq_zero]
    constructor
    · rintro ⟨⟨hA, rfl⟩, _⟩
      exact ⟨Finset.eq_univ_of_card A (by simpa using hA), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨by simp, rfl⟩, disjoint_empty_right _⟩
  unfold symBlockErr; dsimp only
  rw [hsing, card_singleton, if_neg one_ne_zero, sum_singleton, Nat.cast_one, div_one]

/-- Base `symBlockErr ... 0 s` equals the uniform average over `I_full` of size `s` (no single-site deletions)! -/
theorem symBlockErr_zero_single (L d : ℕ) (B Y : Finset (Site L)) (i0 : Site L) {m : ℕ}
    (blk : Fin m → Finset (Site L)) {s : ℕ} (hs : s ≤ m) :
    symBlockErr L d B Y i0 blk 0 s =
    (∑ C ∈ (univ : Finset (Fin m)).powersetCard s,
      meanResidual L d B (Y \ C.biUnion blk) i0) / ((Nat.choose m s : ℕ) : ℝ) := by
  have hP : symPairSet m 0 s = (univ.powersetCard s).image fun C => (∅, C) := by
    ext ⟨A, C⟩
    simp only [symPairSet, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
      card_eq_zero, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hC⟩, _⟩; exact ⟨C, hC, rfl, rfl⟩
    · rintro ⟨C', hC', rfl, rfl⟩; exact ⟨⟨rfl, hC'⟩, disjoint_empty_left _⟩
  have hcard : (symPairSet m 0 s).card = Nat.choose m s := by
    rw [hP, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_powersetCard,
        card_univ, Fintype.card_fin]
  have hpos : 0 < Nat.choose m s := Nat.choose_pos hs
  unfold symBlockErr; dsimp only
  rw [hcard, if_neg hpos.ne', hP, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  congr 1
  apply sum_congr rfl; intro C _
  unfold blockConfigErr; dsimp only
  have huniq : (univ : Finset (∀ a : ↥(∅ : Finset (Fin m)), ↥(blk a.1))) =
      {fun a => absurd a.2 (not_mem_empty _)} := by
    ext f; simp only [mem_univ, mem_singleton, true_iff]
    funext a; exact absurd a.2 (not_mem_empty _)
  rw [huniq, sum_singleton, prod_empty, div_one]
  have hemp : (univ.image fun a : ↥(∅ : Finset (Fin m)) => (absurd a.2 (not_mem_empty _) : ↥(blk a.1)).1) = ∅ := by
    ext v; simp
  rw [hemp, union_empty]

/-! ## 6. Concrete SM Section VI.A Lower-Half Random-Representative Coupling -/

/-- Exact `Bernoulli(γ)` mask weight restricted to a subset `A ⊆ V`. -/
def maskWeightOn {V : Type} [DecidableEq V] (A : Finset V) (γ : ℝ) (S : Finset V) : ℝ :=
  if S ⊆ A then γ ^ S.card * (1 - γ) ^ (A.card - S.card) else 0

/-- Exact `Bernoulli(γ)` product weight of a boolean pattern on `Fin h × Fin N`. -/
def patternWeight {h N : ℕ} (γ : ℝ) (pat : Fin h × Fin N → Bool) : ℝ :=
  ∏ rc : Fin h × Fin N, if pat rc then γ else 1 - γ

/-- Set of successful rows in a block-success pattern `pat : Fin h × Fin N → Bool`. -/
def succRows {h N : ℕ} (pat : Fin h × Fin N → Bool) : Finset (Fin h) :=
  univ.filter fun r => ∃ c : Fin N, pat (r, c) = true

/-- First `m = min (succRows pat).card w` successful rows (in increasing order) and their
leftmost successful columns! -/
def chosenBlocks {h N : ℕ} (w : ℕ) (pat : Fin h × Fin N → Bool) :
    Fin (min (succRows pat).card w) → Fin h × Fin N :=
  fun t =>
    let sr := (succRows pat).sort (· ≤ ·)
    have hlen : sr.length = (succRows pat).card := Finset.length_sort _
    let r : Fin h := sr.get ⟨t.1, by rw [hlen]; exact lt_of_lt_of_le t.2 (min_le_left _ _)⟩
    have hr_mem : r ∈ succRows pat := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    have hcols_ne : (univ.filter fun c : Fin N => pat (r, c) = true).Nonempty := by
      rcases (mem_filter.mp hr_mem).2 with ⟨c, hc⟩
      exact ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
    let c : Fin N := (univ.filter fun c : Fin N => pat (r, c) = true).min' hcols_ne
    (r, c)

theorem chosenBlocks_distinct_rows {h N : ℕ} (w : ℕ) (pat : Fin h × Fin N → Bool)
    {t₁ t₂ : Fin (min (succRows pat).card w)} (hne : t₁ ≠ t₂) :
    (chosenBlocks w pat t₁).1 ≠ (chosenBlocks w pat t₂).1 := by
  unfold chosenBlocks
  dsimp only
  have hnd : ((succRows pat).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  intro heq
  have hidx := (List.Nodup.get_inj_iff hnd).mp heq
  exact hne (Fin.ext (by simpa using congrArg Fin.val hidx))

theorem chosenBlocks_pat_true {h N : ℕ} (w : ℕ) (pat : Fin h × Fin N → Bool)
    (t : Fin (min (succRows pat).card w)) :
    pat (chosenBlocks w pat t) = true := by
  unfold chosenBlocks; dsimp only
  have hmem := Finset.min'_mem
    (univ.filter fun c : Fin N =>
      pat (((succRows pat).sort (· ≤ ·)).get
        ⟨t.1, by rw [Finset.length_sort]; exact lt_of_lt_of_le t.2 (min_le_left _ _)⟩, c) = true)
    (by
      have hr : ((succRows pat).sort (· ≤ ·)).get
          ⟨t.1, by rw [Finset.length_sort]; exact lt_of_lt_of_le t.2 (min_le_left _ _)⟩ ∈ succRows pat :=
        (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
      rcases (mem_filter.mp hr).2 with ⟨c, hc⟩
      exact ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩)
  exact (mem_filter.mp hmem).2

/-- Exact pushforward of `maskWeightOn Y γ` onto `h * N` distinct sites `f : Fin h × Fin N → Site L`
equals `patternWeight γ pat`! -/
theorem maskWeightOn_pushforward_pattern {V : Type} [DecidableEq V] {Y : Finset V} {h N : ℕ}
    (γ : ℝ) (f : Fin h × Fin N → V) (hf_mem : ∀ rc, f rc ∈ Y) (hf_inj : Function.Injective f)
    (pat : Fin h × Fin N → Bool) :
    ∑ S ∈ Y.powerset.filter (fun S => ∀ rc, decide (f rc ∈ S) = pat rc),
      maskWeightOn Y γ S = patternWeight γ pat := by
  let Img : Finset V := univ.image f
  have hImg_sub : Img ⊆ Y := by
    intro v hv; rcases mem_image.mp hv with ⟨rc, _, rfl⟩; exact hf_mem rc
  let S_true : Finset V := (univ.filter fun rc => pat rc = true).image f
  have hSt_sub : S_true ⊆ Img := image_subset_image (filter_subset _ _)
  -- Every `S ⊆ Y` matching `pat` decomposes uniquely as `S = S_true ∪ S_rem` with `S_rem ⊆ Y \ Img`!
  let eqv_S : (Y \ Img).powerset → Finset V := fun S_rem => S_true ∪ S_rem.1
  have hbij : ∑ S ∈ Y.powerset.filter (fun S => ∀ rc, decide (f rc ∈ S) = pat rc),
        maskWeightOn Y γ S =
      ∑ S_rem ∈ (Y \ Img).powerset,
        γ ^ S_true.card * (1 - γ) ^ (Img.card - S_true.card) *
        maskWeightOn (Y \ Img) γ S_rem := by
    refine Finset.sum_bij (fun S _ => S \ Img) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powerset]
      exact sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hS).1) Subset.rfl
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (mem_filter.mp hS₁).2; have h2 := (mem_filter.mp hS₂).2
      ext v
      by_cases hv : v ∈ Img
      · rcases mem_image.mp hv with ⟨rc, _, rfl⟩
        have e1 := h1 rc; have e2 := h2 rc
        have := e1.trans e2.symm
        simpa using this
      · have := Finset.ext_iff.mp heq v
        simp only [mem_sdiff, hv, not_false_eq_true, and_true] at this
        exact this
    · intro S_rem hSr
      have hSr_sub : S_rem ⊆ Y \ Img := mem_powerset.mp hSr
      have hdisj : Disjoint S_true S_rem :=
        Disjoint.mono hSt_sub hSr_sub disjoint_sdiff_self_right
      refine ⟨S_true ∪ S_rem, mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset (hSt_sub.trans hImg_sub) (hSr_sub.trans sdiff_subset)), fun rc => ?_⟩, ?_⟩
      · have hnot : f rc ∉ S_rem := fun h => (mem_sdiff.mp (hSr_sub h)).2 (mem_image_of_mem f (mem_univ rc))
        have hiff : f rc ∈ S_true ∪ S_rem ↔ pat rc = true := by
          simp only [mem_union, hnot, or_false, S_true, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨rc', hrc', heq⟩; rw [← hf_inj heq]; exact hrc'
          · intro h; exact ⟨rc, h, rfl⟩
        cases hp : pat rc <;> simp [hiff, hp]
      · ext v; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hT | hR, hnot⟩
          · exact absurd (hSt_sub hT) hnot
          · exact hR
        · intro hR; exact ⟨Or.inr hR, (mem_sdiff.mp (hSr_sub hR)).2⟩
    · intro S hS
      have hSY : S ⊆ Y := mem_powerset.mp (mem_filter.mp hS).1
      have hpat := (mem_filter.mp hS).2
      have hS_inter : S ∩ Img = S_true := by
        ext v; simp only [mem_inter, Img, S_true, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hvS, rc, rfl⟩
          refine ⟨rc, ?_, rfl⟩
          have := hpat rc; simpa [hvS] using this.symm
        · rintro ⟨rc, hrc, rfl⟩
          have := hpat rc; rw [hrc, decide_eq_true_eq] at this
          exact ⟨this, rc, rfl⟩
      have hS_split : S = S_true ∪ (S \ Img) := by
        rw [← hS_inter]; ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hdj : Disjoint S_true (S \ Img) := by
        rw [← hS_inter, Finset.disjoint_left]
        intro v hv1 hv2; exact (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).2
      have hcardS : S.card = S_true.card + (S \ Img).card := by
        conv_lhs => rw [hS_split]
        exact card_union_of_disjoint hdj
      have hcardY : Y.card = Img.card + (Y \ Img).card := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hImg_sub]
      have hsub_rem : S \ Img ⊆ Y \ Img := sdiff_subset_sdiff hSY Subset.rfl
      have hle1 : S_true.card ≤ Img.card := card_le_card hSt_sub
      have hle2 : (S \ Img).card ≤ (Y \ Img).card := card_le_card hsub_rem
      have hdiff_eq : Y.card - S.card = (Img.card - S_true.card) + ((Y \ Img).card - (S \ Img).card) := by
        omega
      unfold maskWeightOn
      rw [if_pos hSY, if_pos hsub_rem, hdiff_eq, hcardS, pow_add, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum]
  -- Sum of `maskWeightOn (Y \ Img) γ` over all subsets of `Y \ Img` equals `1`!
  have hsum_one : ∑ S_rem ∈ (Y \ Img).powerset, maskWeightOn (Y \ Img) γ S_rem = 1 := by
    have hpt : ∀ S_rem ∈ (Y \ Img).powerset,
        maskWeightOn (Y \ Img) γ S_rem =
        (∏ _ ∈ S_rem, γ) * (∏ _ ∈ (Y \ Img) \ S_rem, (1 - γ)) := fun S_rem hSr => by
      have hsub := mem_powerset.mp hSr
      unfold maskWeightOn; rw [if_pos hsub, prod_const, prod_const, card_sdiff hsub]
    rw [sum_congr rfl hpt]
    have h1 := Finset.prod_add (fun _ : V => γ) (fun _ : V => 1 - γ) (Y \ Img)
    have hones : ∏ _ ∈ Y \ Img, (γ + (1 - γ)) = 1 := prod_eq_one fun _ _ => by ring
    rw [hones] at h1
    exact h1.symm
  rw [hsum_one, mul_one]
  -- Identify `γ ^ S_true.card * (1 - γ) ^ (Img.card - S_true.card)` with `patternWeight γ pat`!
  unfold patternWeight
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun rc => pat rc = true)]
  have hp1 : (∏ rc ∈ univ.filter (fun rc => pat rc = true), if pat rc = true then γ else 1 - γ) =
      γ ^ (univ.filter fun rc => pat rc = true).card := by
    rw [Finset.prod_congr rfl (fun rc hrc => if_pos (mem_filter.mp hrc).2), prod_const]
  have hp2 : (∏ rc ∈ univ.filter (fun rc => ¬pat rc = true), if pat rc = true then γ else 1 - γ) =
      (1 - γ) ^ (univ.filter fun rc => ¬pat rc = true).card := by
    rw [Finset.prod_congr rfl (fun rc hrc => if_neg (mem_filter.mp hrc).2), prod_const]
  rw [hp1, hp2]
  have hc1 : S_true.card = (univ.filter fun rc => pat rc = true).card :=
    card_image_of_injective _ hf_inj
  have hc2 : Img.card = Fintype.card (Fin h × Fin N) := by
    rw [card_image_of_injective _ hf_inj, card_univ]
  have hc3 : (univ.filter fun rc : Fin h × Fin N => ¬pat rc = true).card =
      Img.card - S_true.card := by
    rw [hc1, hc2]
    have hadd := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin h × Fin N)))
      (p := fun rc => pat rc = true)
    rw [card_univ] at hadd; omega
  rw [hc3, hc1]

/-- Exact binomial distribution of `(succRows pat).card` under `patternWeight γ`:
`∑ pat, patternWeight γ pat * g ((succRows pat).card) = trials (1 - (1 - γ)^N) h g`! -/
theorem sum_patternWeight_eq_trials {h N : ℕ} (γ : ℝ) (g : ℕ → ℝ) :
    (∑ pat : Fin h × Fin N → Bool, patternWeight γ pat * g (succRows pat).card) =
    trials (1 - (1 - γ) ^ N) h g := by
  induction h generalizing g with
  | zero =>
    have huniq : (univ : Finset (Fin 0 × Fin N → Bool)) = {fun p => Fin.elim0 p.1} := by
      ext f; simp only [mem_univ, mem_singleton, true_iff]; funext p; exact Fin.elim0 p.1
    rw [huniq, sum_singleton]
    simp [patternWeight, succRows, trials]
  | succ h ih =>
    -- Split `pat : Fin (h + 1) × Fin N → Bool` into row `0` (`row0 : Fin N → Bool`) and tail `Fin h × Fin N → Bool`!
    let splitEqv : ((Fin N → Bool) × (Fin h × Fin N → Bool)) ≃ (Fin (h + 1) × Fin N → Bool) :=
      { toFun := fun p rc => Fin.cases p.1 (fun r c => p.2 (r, c)) rc.1 rc.2
        invFun := fun pat => (fun c => pat (0, c), fun rc => pat (rc.1.succ, rc.2))
        left_inv := fun ⟨r0, tl⟩ => by
          apply Prod.ext
          · funext c; rfl
          · funext ⟨r, c⟩; rfl
        right_inv := fun pat => by
          funext ⟨r, c⟩
          refine Fin.cases ?_ ?_ r
          · rfl
          · intro r'; rfl }
    rw [← Equiv.sum_comp splitEqv, Fintype.sum_prod_type]
    -- Factor `patternWeight` and `(succRows ...).card` across row `0` and tail `tl`
    have hpw : ∀ (r0 : Fin N → Bool) (tl : Fin h × Fin N → Bool),
        patternWeight γ (splitEqv (r0, tl)) =
        (∏ c : Fin N, if r0 c then γ else 1 - γ) * patternWeight γ tl := by
      intro r0 tl
      unfold patternWeight
      rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
      congr 1
      rw [Fintype.prod_prod_type]
      rfl
    have hcard : ∀ (r0 : Fin N → Bool) (tl : Fin h × Fin N → Bool),
        (succRows (splitEqv (r0, tl))).card =
        (if ∃ c : Fin N, r0 c = true then 1 else 0) + (succRows tl).card := by
      intro r0 tl
      unfold succRows
      have hbij : (univ.filter fun r : Fin (h + 1) => ∃ c : Fin N, splitEqv (r0, tl) (r, c) = true).card =
          (if ∃ c : Fin N, r0 c = true then 1 else 0) +
          (univ.filter fun r : Fin h => ∃ c : Fin N, tl (r, c) = true).card := by
        have hsplit : (univ.filter fun r : Fin (h + 1) => ∃ c : Fin N, splitEqv (r0, tl) (r, c) = true) =
            (if ∃ c : Fin N, r0 c = true then {(0 : Fin (h + 1))} else ∅) ∪
            (univ.filter fun r : Fin h => ∃ c : Fin N, tl (r, c) = true).image Fin.succ := by
          ext r
          refine Fin.cases ?_ ?_ r
          · split_ifs with hex <;> simp [splitEqv, hex]
          · intro r'; split_ifs with hex <;> simp [splitEqv, Fin.succ_ne_zero, Fin.succ_inj]
        have hdj : Disjoint (if ∃ c : Fin N, r0 c = true then {(0 : Fin (h + 1))} else ∅)
            ((univ.filter fun r : Fin h => ∃ c : Fin N, tl (r, c) = true).image Fin.succ) := by
          split_ifs
          · rw [Finset.disjoint_singleton_left]; simp [Fin.succ_ne_zero]
          · exact disjoint_empty_left _
        rw [hsplit, card_union_of_disjoint hdj, card_image_of_injective _ (Fin.succ_injective _)]
        split_ifs <;> simp
      exact hbij
    simp_rw [hpw, hcard, mul_assoc, ← Finset.mul_sum]
    -- Split sum over `r0 : Fin N → Bool` into `r0 = fun _ => false` (fail) vs `∃ c, r0 c = true` (succeed)!
    let f0 : Fin N → Bool := fun _ => false
    have hfail_w : (∏ c : Fin N, if f0 c then γ else 1 - γ) = (1 - γ) ^ N := by
      simp [f0, prod_const]
    have hall_w : (∑ r0 : Fin N → Bool, ∏ c : Fin N, if r0 c then γ else 1 - γ) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => if b = true then γ else 1 - γ)]
      apply prod_eq_one; intro c _
      simp [Fintype.sum_bool]
    have hsucc_w : (∑ r0 ∈ univ.erase f0, ∏ c : Fin N, if r0 c then γ else 1 - γ) = 1 - (1 - γ) ^ N := by
      have := Finset.add_sum_erase univ (fun r0 : Fin N → Bool => ∏ c : Fin N, if r0 c then γ else 1 - γ)
        (mem_univ f0)
      linarith
    rw [← Finset.add_sum_erase univ _ (mem_univ f0)]
    have hfail_term :
        (∏ c : Fin N, if f0 c then γ else 1 - γ) *
        (∑ tl : Fin h × Fin N → Bool, patternWeight γ tl *
          g ((if ∃ c : Fin N, f0 c = true then 1 else 0) + (succRows tl).card)) =
        (1 - γ) ^ N * trials (1 - (1 - γ) ^ N) h g := by
      rw [hfail_w]; congr 1
      have h0 : ¬ ∃ c : Fin N, f0 c = true := by simp [f0]
      simp_rw [if_neg h0, zero_add]
      exact ih g
    have hsucc_term :
        (∑ r0 ∈ univ.erase f0, (∏ c : Fin N, if r0 c then γ else 1 - γ) *
          (∑ tl : Fin h × Fin N → Bool, patternWeight γ tl *
            g ((if ∃ c : Fin N, r0 c = true then 1 else 0) + (succRows tl).card))) =
        (1 - (1 - γ) ^ N) * trials (1 - (1 - γ) ^ N) h (fun k => g (k + 1)) := by
      have hconst : ∀ r0 ∈ univ.erase f0,
          (∑ tl : Fin h × Fin N → Bool, patternWeight γ tl *
            g ((if ∃ c : Fin N, r0 c = true then 1 else 0) + (succRows tl).card)) =
          trials (1 - (1 - γ) ^ N) h (fun k => g (k + 1)) := by
        intro r0 hr0
        have hex : ∃ c : Fin N, r0 c = true :=
          Classical.by_contradiction fun h =>
            (mem_erase.mp hr0).1 (funext fun c => Bool.eq_false_iff.mpr fun hc => h ⟨c, hc⟩)
        simp_rw [if_pos hex, add_comm 1]
        exact ih (fun k => g (k + 1))
      rw [sum_congr rfl fun r0 hr0 => by rw [hconst r0 hr0], ← Finset.sum_mul, hsucc_w]
    rw [hfail_term, hsucc_term, trials]
    ring

/-- Integrability of `residualNorm (residualTable (circuitBorn L d U) B C i0)` under `circuitHaar`. -/
theorem integrable_residualNorm {L d : ℕ} (B C : Finset (Site L)) (i0 : Site L) :
    Integrable (fun U => residualNorm (residualTable (circuitBorn L d U) B C i0))
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  have hstat : Statistic (fun U => residualNorm (residualTable (circuitBorn L d U) B C i0)) := by
    unfold residualNorm
    refine stat_sum fun b => stat_sum fun c => ?_
    have h := residualTable_statistic (L := L) (d := d) B C i0 b c
    exact ⟨meas_abs h.meas, by simpa using h.bound⟩
  exact stat_int hstat

/-- Monotonicity of `meanResidual` under adding deletions (`E₁ ⊆ E₂ → meanResidual (Y \ E₂) ≤ meanResidual (Y \ E₁)`). -/
theorem meanResidual_mono_del {L d : ℕ} (B Y : Finset (Site L)) (i0 : Site L)
    {E₁ E₂ : Finset (Site L)} (hsub : E₁ ⊆ E₂) :
    meanResidual L d B (Y \ E₂) i0 ≤ meanResidual L d B (Y \ E₁) i0 := by
  unfold meanResidual
  refine integral_mono (integrable_residualNorm B (Y \ E₂) i0)
    (integrable_residualNorm B (Y \ E₁) i0) fun U => ?_
  have h1 : residualTable (circuitBorn L d U) B (Y \ E₁) i0 =
      sumOut E₁ (residualTable (circuitBorn L d U) B Y i0) :=
    funext fun b => funext fun y => (sumOut_residualTable _ B Y E₁ i0 b y).symm
  have h2 : residualTable (circuitBorn L d U) B (Y \ E₂) i0 =
      sumOut E₂ (residualTable (circuitBorn L d U) B Y i0) :=
    funext fun b => funext fun y => (sumOut_residualTable _ B Y E₂ i0 b y).symm
  rw [h1, h2]
  exact residual_monotone hsub _

/-- **Concrete SM Section VI.A Lower-Half Random-Representative Coupling:**
For ANY concrete $L \times L$ depth-$d$ circuit (`L ≥ 2, d ≥ 2`), target `i0`, window `B`
disjoint from `Y`, `i0 ∉ Y`, and ANY `h₀` rows of `N` pairwise disjoint nonempty blocks
`blk r c ⊆ Y` (`|blk r c| ≤ M`), the actual i.i.d. `Bernoulli(γ)` mask average of `meanResidual`
over `S_old ⊆ Y` is bounded by `trials (1 - (1 - γ)^N) h₀ (fun k => F k (min k w) 0)` for an
EXPLICIT grid `F : ℕ → ℕ → ℕ → ℝ` where:
- EVERY `F k (j + 1) s`, `F k j s`, `F k j (s + 1)` (`j + 1 + s ≤ min k w`) satisfies
  `SingleData M` (proved from `concreteAxisLaw` + `haarU4`), AND
- EVERY `F k 0 s` (`s ≤ min k w`) is a **convex combination** (weights `≥ 0`, sum `≤ 1`) of
  deterministic `s`-block full deletions whose blocks lie in `s` **distinct rows**! -/
theorem lower_half_mask_coupling {L d M h₀ N w : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (B Y : Finset (Site L)) {i0 : Site L}
    (hY_disj : Disjoint Y B) (hi_notY : i0 ∉ Y)
    (blk : Fin h₀ → Fin N → Finset (Site L))
    (hsub : ∀ r c, blk r c ⊆ Y)
    (hpw : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (blk r₁ c₁) (blk r₂ c₂))
    (hpos : ∀ r c, 0 < (blk r c).card) (hM : ∀ r c, (blk r c).card ≤ M) :
    ∃ F : ℕ → ℕ → ℕ → ℝ,
      (∀ k ≤ h₀, ∀ j s, j + 1 + s ≤ min k w →
        SingleData M (F k (j + 1) s) (F k j s) (F k j (s + 1))) ∧
      (∀ k ≤ h₀, ∀ s ≤ min k w,
        ∃ (K : Finset (Finset (Fin h₀ × Fin N))) (wt : Finset (Fin h₀ × Fin N) → ℝ),
          (∀ C ∈ K, 0 ≤ wt C) ∧
          (∑ C ∈ K, wt C ≤ 1) ∧
          (∀ C ∈ K, C.card = s ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≠ b.1) ∧
          F k 0 s = ∑ C ∈ K, wt C * meanResidual L d B (Y \ C.biUnion (fun rc => blk rc.1 rc.2)) i0) ∧
      (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * meanResidual L d B (Y \ S_old) i0) ≤
        trials (1 - (1 - γ) ^ N) h₀ (fun k => F k (min k w) 0) := by
  let patBlk (pat : Fin h₀ × Fin N → Bool) : Fin (min (succRows pat).card w) → Finset (Site L) :=
    fun t => blk (chosenBlocks w pat t).1 (chosenBlocks w pat t).2
  let Pat (k : ℕ) : Finset (Fin h₀ × Fin N → Bool) :=
    univ.filter fun pat => (succRows pat).card = k
  let Z (k : ℕ) : ℝ := ∑ pat ∈ Pat k, patternWeight γ pat
  let F : ℕ → ℕ → ℕ → ℝ := fun k j s =>
    if Z k = 0 then 0
    else (∑ pat ∈ Pat k, patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) j s) / Z k
  have hpw_nn : ∀ pat : Fin h₀ × Fin N → Bool, 0 ≤ patternWeight γ pat := fun pat =>
    prod_nonneg fun rc _ => by cases pat rc <;> simp <;> linarith
  have hZ_nn : ∀ k, 0 ≤ Z k := fun k => sum_nonneg fun pat _ => hpw_nn pat
  have hpatBlk_pw : ∀ (pat : Fin h₀ × Fin N → Bool) (t₁ t₂ : Fin (min (succRows pat).card w)),
      t₁ ≠ t₂ → Disjoint (patBlk pat t₁) (patBlk pat t₂) := by
    intro pat t₁ t₂ hne
    have hr := chosenBlocks_distinct_rows w pat hne
    exact hpw _ _ _ _ (fun h => hr (congrArg Prod.fst h))
  refine ⟨F, ?_, ?_, ?_⟩
  · -- Part 1: `SingleData M` for every `k ≤ h₀`, `j + 1 + s ≤ min k w`!
    intro k _ j s hjs
    unfold F
    by_cases hZ0 : Z k = 0
    · simp only [hZ0, ↓reduceIte]
      have h0 := SingleData.mix (M := M) (K := Empty) (fun e => Empty.elim e)
        (fun e => Empty.elim e) (fun e => Empty.elim e) (fun e => Empty.elim e)
        (fun e => Empty.elim e) (fun e => Empty.elim e)
      simpa using h0
    · simp only [hZ0, ↓reduceIte]
      have hZpos : 0 < Z k := lt_of_le_of_ne (hZ_nn k) (Ne.symm hZ0)
      have hmix := SingleData.mix (M := M) (K := ↥(Pat k))
        (fun pat => patternWeight γ pat.1 / Z k)
        (fun pat => symBlockErr L d B Y i0 (patBlk pat.1) (j + 1) s)
        (fun pat => symBlockErr L d B Y i0 (patBlk pat.1) j s)
        (fun pat => symBlockErr L d B Y i0 (patBlk pat.1) j (s + 1))
        (fun pat => div_nonneg (hpw_nn pat.1) hZpos.le)
        (fun pat => symBlockErr_singleData hL hd B Y (patBlk pat.1) hY_disj hi_notY
          (fun t => hsub _ _) (hpatBlk_pw pat.1) (fun t => hpos _ _) (fun t => hM _ _)
          (by have hk : (succRows pat.1).card = k := (mem_filter.mp pat.2).2; omega))
      have heq : ∀ j' s',
          (∑ pat : ↥(Pat k), patternWeight γ pat.1 / Z k * symBlockErr L d B Y i0 (patBlk pat.1) j' s') =
          (∑ pat ∈ Pat k, patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) j' s') / Z k := by
        intro j' s'
        rw [Finset.sum_coe_sort (Pat k) (fun pat => patternWeight γ pat / Z k * symBlockErr L d B Y i0 (patBlk pat) j' s')]
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rwa [heq (j + 1) s, heq j s, heq j (s + 1)] at hmix
  · -- Part 2: `F k 0 s` is a convex combination of `s`-block distinct-row full deletions!
    intro k _ s hs
    by_cases hZ0 : Z k = 0
    · refine ⟨∅, fun _ => 0, fun _ h => absurd h (not_mem_empty _), by simp,
        fun _ h => absurd h (not_mem_empty _), by simp [F, hZ0]⟩
    · have hZpos : 0 < Z k := lt_of_le_of_ne (hZ_nn k) (Ne.symm hZ0)
      -- Collect all distinct-row subsets `C ⊆ Fin h₀ × Fin N` of size `s`
      let K : Finset (Finset (Fin h₀ × Fin N)) :=
        (univ.powersetCard s).filter fun C => ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≠ b.1
      -- Weight of `C` is the sum over `pat ∈ Pat k` and `I ⊆ Fin m_pat` with `I.image (chosenBlocks w pat) = C`
      let wt : Finset (Fin h₀ × Fin N) → ℝ := fun C =>
        ∑ pat ∈ Pat k,
          (patternWeight γ pat / Z k) *
          (∑ I ∈ ((univ : Finset (Fin (min (succRows pat).card w))).powersetCard s).filter
              (fun I => I.image (chosenBlocks w pat) = C),
            (1 : ℝ) / ((Nat.choose (min (succRows pat).card w) s : ℕ) : ℝ))
      refine ⟨K, wt, ?_, ?_, ?_, ?_⟩
      · intro C _
        exact sum_nonneg fun pat _ => mul_nonneg (div_nonneg (hpw_nn pat) hZpos.le)
          (sum_nonneg fun _ _ => by positivity)
      · -- Sum of `wt C` over `C ∈ K` equals `1`!
        have hmap_in_K : ∀ (pat : Fin h₀ × Fin N → Bool)
            (I : Finset (Fin (min (succRows pat).card w))),
            I ∈ univ.powersetCard s → I.image (chosenBlocks w pat) ∈ K := by
          intro pat I hI
          have hIcard : I.card = s := (mem_powersetCard.mp hI).2
          have hinj : Function.Injective (chosenBlocks w pat) := fun t₁ t₂ heq => by
            by_contra hne; exact chosenBlocks_distinct_rows w pat hne (congrArg Prod.fst heq)
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
            rw [card_image_of_injective I hinj, hIcard]⟩, ?_⟩
          intro a ha b hb hne
          rcases mem_image.mp ha with ⟨t₁, _, rfl⟩
          rcases mem_image.mp hb with ⟨t₂, _, rfl⟩
          exact chosenBlocks_distinct_rows w pat (fun ht => hne (congrArg _ ht))
        have hsum_wt : ∑ C ∈ K, wt C = 1 := by
          unfold wt
          rw [Finset.sum_comm]
          have hpat_one : ∀ pat ∈ Pat k,
              (∑ C ∈ K, (patternWeight γ pat / Z k) *
                (∑ I ∈ ((univ : Finset (Fin (min (succRows pat).card w))).powersetCard s).filter
                  (fun I => I.image (chosenBlocks w pat) = C),
                  (1 : ℝ) / ((Nat.choose (min (succRows pat).card w) s : ℕ) : ℝ))) =
              patternWeight γ pat / Z k := by
            intro pat hpat
            have hk : (succRows pat).card = k := (mem_filter.mp hpat).2
            have hs' : s ≤ min (succRows pat).card w := by omega
            have hch_pos : 0 < Nat.choose (min (succRows pat).card w) s := Nat.choose_pos hs'
            rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (hmap_in_K pat),
                Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one_div_cancel (Nat.cast_ne_zero.mpr hch_pos.ne'), mul_one]
          rw [sum_congr rfl hpat_one, ← Finset.sum_div]
          exact div_self hZ0
        exact hsum_wt.le
      · intro C hC
        have hC' := mem_filter.mp hC
        exact ⟨(mem_powersetCard.mp hC'.1).2, hC'.2⟩
      · -- Exact identity for `F k 0 s`
        unfold F wt
        rw [if_neg hZ0]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_div]
        apply sum_congr rfl; intro pat hpat
        have hk : (succRows pat).card = k := (mem_filter.mp hpat).2
        have hs' : s ≤ min (succRows pat).card w := by omega
        rw [symBlockErr_zero_single L d B Y i0 (patBlk pat) hs']
        have hmap_in_K : ∀ I ∈ (univ : Finset (Fin (min (succRows pat).card w))).powersetCard s,
            I.image (chosenBlocks w pat) ∈ K := by
          intro I hI
          have hIcard : I.card = s := (mem_powersetCard.mp hI).2
          have hinj : Function.Injective (chosenBlocks w pat) := fun t₁ t₂ heq => by
            by_contra hne; exact chosenBlocks_distinct_rows w pat hne (congrArg Prod.fst heq)
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
            rw [card_image_of_injective I hinj, hIcard]⟩, ?_⟩
          intro a ha b hb hne
          rcases mem_image.mp ha with ⟨t₁, _, rfl⟩
          rcases mem_image.mp hb with ⟨t₂, _, rfl⟩
          exact chosenBlocks_distinct_rows w pat (fun ht => hne (congrArg _ ht))
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [mul_div_assoc', ← div_mul_eq_mul_div]
        simp_rw [Finset.sum_mul]
        have hconst : ∀ C ∈ K,
            (∑ I ∈ ((univ : Finset (Fin (min (succRows pat).card w))).powersetCard s).filter
                (fun I => I.image (chosenBlocks w pat) = C),
              (1 : ℝ) / ((Nat.choose (min (succRows pat).card w) s : ℕ) : ℝ) *
                meanResidual L d B (Y \ C.biUnion (fun rc => blk rc.1 rc.2)) i0) =
            (∑ I ∈ ((univ : Finset (Fin (min (succRows pat).card w))).powersetCard s).filter
                (fun I => I.image (chosenBlocks w pat) = C),
              (1 : ℝ) / ((Nat.choose (min (succRows pat).card w) s : ℕ) : ℝ) *
                meanResidual L d B (Y \ I.biUnion (patBlk pat)) i0) := by
          intro C _
          apply sum_congr rfl; intro I hI
          have hCeq : I.image (chosenBlocks w pat) = C := (mem_filter.mp hI).2
          have hbiU : C.biUnion (fun rc => blk rc.1 rc.2) = I.biUnion (patBlk pat) := by
            rw [← hCeq]; ext v; simp [patBlk]
          rw [hbiU]
        rw [sum_congr rfl hconst, Finset.sum_fiberwise_of_maps_to hmap_in_K,
            ← Finset.mul_sum, one_div, div_eq_inv_mul]
        ring
  · -- Part 3: Concrete SM Section VI.A random-representative coupling inequality!
    let Rep := ∀ rc : Fin h₀ × Fin N, ↥(blk rc.1 rc.2)
    let cardRep : ℝ := (Fintype.card Rep : ℝ)
    have hcardRep_pos : 0 < cardRep := by
      unfold cardRep
      have hpos_nat : 0 < Fintype.card Rep := by
        rw [Fintype.card_pi]
        exact Finset.prod_pos fun rc _ => by simpa using hpos rc.1 rc.2
      exact_mod_cast hpos_nat
    -- For every `(S_old, rep)`, let `patOf S_old rep rc := decide ((rep rc).1 ∈ S_old)`.
    let patOf (S_old : Finset (Site L)) (rep : Rep) : Fin h₀ × Fin N → Bool :=
      fun rc => decide ((rep rc).1 ∈ S_old)
    let repSet (pat : Fin h₀ × Fin N → Bool) (rep : Rep) : Finset (Site L) :=
      univ.image fun t : Fin (min (succRows pat).card w) => (rep (chosenBlocks w pat t)).1
    have hrep_sub : ∀ (S_old : Finset (Site L)) (rep : Rep),
        repSet (patOf S_old rep) rep ⊆ S_old := by
      intro S_old rep v hv
      rcases mem_image.mp hv with ⟨t, _, rfl⟩
      have ht := chosenBlocks_pat_true w (patOf S_old rep) t
      simpa [patOf] using ht
    -- Average over `rep : Rep`!
    have hstep1 :
        (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * meanResidual L d B (Y \ S_old) i0) ≤
        (∑ rep : Rep, ∑ S_old ∈ Y.powerset,
          maskWeightOn Y γ S_old *
            meanResidual L d B (Y \ repSet (patOf S_old rep) rep) i0) / cardRep := by
      rw [le_div_iff₀ hcardRep_pos]
      have hlhs_rep :
          (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * meanResidual L d B (Y \ S_old) i0) * cardRep =
          ∑ _ : Rep, ∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * meanResidual L d B (Y \ S_old) i0 := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_comm]
      rw [hlhs_rep]
      apply sum_le_sum; intro rep _
      apply sum_le_sum; intro S_old hS
      have hmw_nn : 0 ≤ maskWeightOn Y γ S_old := by
        unfold maskWeightOn; rw [if_pos (mem_powerset.mp hS)]
        exact mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_left (meanResidual_mono_del B Y i0 (hrep_sub S_old rep)) hmw_nn
    -- Split inner sum over `S_old` by `pat = patOf S_old rep`, swap `rep` inside `pat`, and integrate `S_old`!
    have hstep2 :
        (∑ rep : Rep, ∑ S_old ∈ Y.powerset,
          maskWeightOn Y γ S_old *
            meanResidual L d B (Y \ repSet (patOf S_old rep) rep) i0) / cardRep =
        ∑ pat : Fin h₀ × Fin N → Bool,
          patternWeight γ pat *
            ((∑ rep : Rep, meanResidual L d B (Y \ repSet pat rep) i0) / cardRep) := by
      have hinner : ∀ rep : Rep,
          (∑ S_old ∈ Y.powerset,
            maskWeightOn Y γ S_old * meanResidual L d B (Y \ repSet (patOf S_old rep) rep) i0) =
          ∑ pat : Fin h₀ × Fin N → Bool,
            patternWeight γ pat * meanResidual L d B (Y \ repSet pat rep) i0 := by
        intro rep
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S_old => patOf S_old rep)
          (t := (univ : Finset (Fin h₀ × Fin N → Bool))) (fun _ _ => mem_univ _)]
        apply sum_congr rfl; intro pat _
        have hconst : ∀ S_old ∈ Y.powerset.filter (fun S => patOf S rep = pat),
            maskWeightOn Y γ S_old * meanResidual L d B (Y \ repSet (patOf S_old rep) rep) i0 =
            maskWeightOn Y γ S_old * meanResidual L d B (Y \ repSet pat rep) i0 :=
          fun S_old hS => by rw [(mem_filter.mp hS).2]
        rw [sum_congr rfl hconst, ← Finset.sum_mul]
        congr 1
        have hfilt_eq : Y.powerset.filter (fun S => patOf S rep = pat) =
            Y.powerset.filter (fun S => ∀ rc, decide ((rep rc).1 ∈ S) = pat rc) := by
          ext S; simp [patOf, funext_iff]
        rw [hfilt_eq]
        have hinj : Function.Injective (fun rc : Fin h₀ × Fin N => (rep rc).1) := by
          intro rc₁ rc₂ heq
          dsimp only at heq
          exact Classical.by_contradiction fun hne =>
            Finset.disjoint_left.mp (hpw rc₁.1 rc₁.2 rc₂.1 rc₂.2 hne) (rep rc₁).2
              (by rw [heq]; exact (rep rc₂).2)
        exact maskWeightOn_pushforward_pattern γ (fun rc => (rep rc).1)
          (fun rc => hsub rc.1 rc.2 (rep rc).2) hinj pat
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.sum_div]
      apply sum_congr rfl; intro pat _
      rw [← Finset.mul_sum, mul_div_assoc]
    -- Show `(∑ rep : Rep, meanResidual ... (Y \ repSet pat rep)) / cardRep = symBlockErr ... (min (succRows pat).card w) 0`!
    have hstep3 : ∀ pat : Fin h₀ × Fin N → Bool,
        (∑ rep : Rep, meanResidual L d B (Y \ repSet pat rep) i0) / cardRep =
        symBlockErr L d B Y i0 (patBlk pat) (min (succRows pat).card w) 0 := by
      intro pat
      rw [symBlockErr_full_single]
      unfold blockConfigErr
      -- Split `Rep` into chosen indices `Ch := univ.image (chosenBlocks w pat)` and remaining indices `Unch := univ \ Ch`!
      let m_pat := min (succRows pat).card w
      let Ch : Finset (Fin h₀ × Fin N) := univ.image (chosenBlocks w pat)
      let Unch : Finset (Fin h₀ × Fin N) := univ \ Ch
      have hinj_cb : Function.Injective (chosenBlocks w pat) := fun t₁ t₂ heq =>
        Classical.by_contradiction fun hne =>
          chosenBlocks_distinct_rows w pat hne (congrArg Prod.fst heq)
      let RepCh := ∀ t : ↥(univ : Finset (Fin m_pat)), ↥(patBlk pat t.1)
      let RepUnch := ∀ rc : ↥Unch, ↥(blk rc.1.1 rc.1.2)
      let repSplit : (RepCh × RepUnch) ≃ Rep :=
        { toFun := fun p rc =>
            if h : rc ∈ Ch then
              let t := (mem_image.mp h).choose
              let ht : chosenBlocks w pat t = rc := (mem_image.mp h).choose_spec.2
              ⟨(p.1 ⟨t, mem_univ t⟩).1, ht ▸ (p.1 ⟨t, mem_univ t⟩).2⟩
            else p.2 ⟨rc, mem_sdiff.mpr ⟨mem_univ rc, h⟩⟩
          invFun := fun r =>
            (fun t => r (chosenBlocks w pat t.1), fun rc => r rc.1)
          left_inv := fun ⟨rc1, rc2⟩ => by
            apply Prod.ext
            · funext t
              have hmem : chosenBlocks w pat t.1 ∈ Ch := mem_image_of_mem _ (mem_univ t.1)
              have ht_eq : (mem_image.mp hmem).choose = t.1 :=
                hinj_cb (mem_image.mp hmem).choose_spec.2
              have hsub_eq : (⟨(mem_image.mp hmem).choose, mem_univ _⟩ : ↥(univ : Finset (Fin m_pat))) = t :=
                Subtype.ext ht_eq
              apply Subtype.ext
              simp only [hmem, ↓reduceDIte]
              exact congrArg (fun x => (rc1 x).1) hsub_eq
            · funext rc
              have hnot : rc.1 ∉ Ch := (mem_sdiff.mp rc.2).2
              simp [hnot]
          right_inv := fun r => by
            funext rc
            by_cases h : rc ∈ Ch
            · have ht : chosenBlocks w pat (mem_image.mp h).choose = rc :=
                (mem_image.mp h).choose_spec.2
              apply Subtype.ext
              simp only [h, ↓reduceDIte]
              exact congrArg (fun x => (r x).1) ht
            · simp [h] }
      have hrep_eq : ∀ (r1 : RepCh) (r2 : RepUnch),
          repSet pat (repSplit (r1, r2)) =
          ((∅ : Finset (Fin m_pat)).biUnion (patBlk pat)) ∪
            (univ.image fun a : ↥(univ : Finset (Fin m_pat)) => (r1 a).1) := by
        intro r1 r2
        rw [biUnion_empty, empty_union]
        ext v; simp only [repSet, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨⟨t, mem_univ t⟩, ?_⟩
          have hmem : chosenBlocks w pat t ∈ Ch := mem_image_of_mem _ (mem_univ t)
          have ht_eq : (mem_image.mp hmem).choose = t := hinj_cb (mem_image.mp hmem).choose_spec.2
          have hsub_eq : (⟨t, mem_univ t⟩ : ↥(univ : Finset (Fin m_pat))) =
              ⟨(mem_image.mp hmem).choose, mem_univ _⟩ := Subtype.ext ht_eq.symm
          simp only [repSplit, Equiv.coe_fn_mk, hmem, ↓reduceDIte]
          exact congrArg (fun x => (r1 x).1) hsub_eq
        · rintro ⟨t, rfl⟩
          refine ⟨t.1, ?_⟩
          have hmem : chosenBlocks w pat t.1 ∈ Ch := mem_image_of_mem _ (mem_univ t.1)
          have ht_eq : (mem_image.mp hmem).choose = t.1 := hinj_cb (mem_image.mp hmem).choose_spec.2
          have hsub_eq : (⟨(mem_image.mp hmem).choose, mem_univ _⟩ : ↥(univ : Finset (Fin m_pat))) = t :=
            Subtype.ext ht_eq
          simp only [repSplit, Equiv.coe_fn_mk, hmem, ↓reduceDIte]
          exact congrArg (fun x => (r1 x).1) hsub_eq
      have hcard_split : cardRep =
          (∏ t : Fin m_pat, ((patBlk pat t).card : ℝ)) * (Fintype.card RepUnch : ℝ) := by
        unfold cardRep
        rw [← Fintype.card_congr repSplit, Fintype.card_prod, Nat.cast_mul]
        congr 1
        have hc : Fintype.card RepCh = ∏ t : Fin m_pat, (patBlk pat t).card := by
          unfold RepCh
          rw [Fintype.card_pi]
          simp only [Fintype.card_coe]
          exact Finset.prod_coe_sort univ (fun t => (patBlk pat t).card)
        rw [hc, Nat.cast_prod]
      have hUnch_pos : (Fintype.card RepUnch : ℝ) ≠ 0 := by
        have hpos_nat : 0 < Fintype.card RepUnch := by
          unfold RepUnch; rw [Fintype.card_pi]
          exact Finset.prod_pos fun rc _ => by simpa using hpos rc.1.1 rc.1.2
        exact Nat.cast_ne_zero.mpr hpos_nat.ne'
      rw [← Equiv.sum_comp repSplit, Fintype.sum_prod_type]
      simp_rw [hrep_eq, Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        hcard_split]
      rw [mul_comm (Fintype.card RepUnch : ℝ), mul_div_mul_right _ _ hUnch_pos]
    -- Group `∑ pat` by `k = (succRows pat).card` and apply `sum_patternWeight_eq_trials`!
    have hstep4 :
        (∑ pat : Fin h₀ × Fin N → Bool,
          patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) (min (succRows pat).card w) 0) =
        trials (1 - (1 - γ) ^ N) h₀ (fun k => F k (min k w) 0) := by
      rw [← sum_patternWeight_eq_trials γ (fun k => F k (min k w) 0)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun pat : Fin h₀ × Fin N → Bool => (succRows pat).card)
        (t := range (h₀ + 1)) (fun pat _ => mem_range.mpr (Nat.lt_succ_of_le (by
          have := card_le_univ (succRows pat); simpa using this)))]
      conv_rhs =>
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun pat : Fin h₀ × Fin N → Bool => (succRows pat).card)
          (t := range (h₀ + 1)) (fun pat _ => mem_range.mpr (Nat.lt_succ_of_le (by
            have := card_le_univ (succRows pat); simpa using this)))]
      apply sum_congr rfl; intro k _
      change (∑ pat ∈ Pat k, patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) (min (succRows pat).card w) 0) =
        ∑ pat ∈ Pat k, patternWeight γ pat * F (succRows pat).card (min (succRows pat).card w) 0
      have hl : (∑ pat ∈ Pat k, patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) (min (succRows pat).card w) 0) =
          ∑ pat ∈ Pat k, patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) (min k w) 0 :=
        sum_congr rfl fun pat hpat =>
          congrArg (fun j => patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) j 0)
            (congrArg (fun x => min x w) (mem_filter.mp hpat).2)
      have hr : (∑ pat ∈ Pat k, patternWeight γ pat * F (succRows pat).card (min (succRows pat).card w) 0) =
          Z k * F k (min k w) 0 := by
        rw [sum_congr rfl fun pat hpat => by rw [(mem_filter.mp hpat).2], ← Finset.sum_mul]
      rw [hl, hr]
      unfold F
      by_cases hZ0 : Z k = 0
      · rw [if_pos hZ0, hZ0, zero_mul]
        -- Since every `patternWeight γ pat ≥ 0` and their sum `Z k = 0`, every term is `0`!
        have hall0 : ∀ pat ∈ Pat k, patternWeight γ pat = 0 := by
          intro pat hpat
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hpw_nn p)).mp hZ0 pat hpat
        exact sum_eq_zero fun pat hpat => by rw [hall0 pat hpat, zero_mul]
      · rw [if_neg hZ0, mul_div_cancel₀ _ hZ0]
    calc (∑ S_old ∈ Y.powerset, maskWeightOn Y γ S_old * meanResidual L d B (Y \ S_old) i0)
        ≤ (∑ rep : Rep, ∑ S_old ∈ Y.powerset,
            maskWeightOn Y γ S_old * meanResidual L d B (Y \ repSet (patOf S_old rep) rep) i0) / cardRep := hstep1
      _ = ∑ pat : Fin h₀ × Fin N → Bool,
            patternWeight γ pat * symBlockErr L d B Y i0 (patBlk pat) (min (succRows pat).card w) 0 := by
          rw [hstep2]; apply sum_congr rfl; intro pat _; rw [hstep3 pat]
      _ = trials (1 - (1 - γ) ^ N) h₀ (fun k => F k (min k w) 0) := hstep4

end
end Paper.Seeded.SingleSiteConcrete
