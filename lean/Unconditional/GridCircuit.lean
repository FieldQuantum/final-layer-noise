import Unconditional.UnitaryHaar
import Unconditional.ChannelTheory
import Unconditional.LocalPair
import FinalLayer.ManySwap
import FinalLayer.Rotations
import FinalLayer.Boundary

/-! Concrete 2D L×L open-grid 4-matching nearest-neighbor Haar-random quantum circuit,
unitarity, disjoint-gate commutation, output single-qubit rotation absorption into
last gates, Born distribution, and Walsh statistics. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section

/-! ### 1. Local 1-qubit and 2-qubit gate actions on `Config V → ℂ` -/

def setPair {V : Type} [DecidableEq V] (x : Config V) (e : V × V) (ab : EdgeSpace) : Config V :=
  fun v => if v = e.1 then ab.1 else if v = e.2 then ab.2 else x v

def setSite {V : Type} [DecidableEq V] (x : Config V) (v : V) (q : Qubit) : Config V :=
  Function.update x v q

def applyGate1 {V : Type} [DecidableEq V] (v : V) (W : Gate Qubit)
    (ψ : Config V → ℂ) (x : Config V) : ℂ :=
  ∑ q : Qubit, W.val (x v) q * ψ (setSite x v q)

def applyGate2 {V : Type} [DecidableEq V] (e : V × V) (U : Gate EdgeSpace)
    (ψ : Config V → ℂ) (x : Config V) : ℂ :=
  ∑ ab : EdgeSpace, U.val (x e.1, x e.2) ab * ψ (setPair x e ab)

def tensorGate (W₁ W₂ : Gate Qubit) : Gate EdgeSpace :=
  ⟨W₁.val ⊗ₖ W₂.val, by
    have hstar : star (W₁.val ⊗ₖ W₂.val) = star W₁.val ⊗ₖ star W₂.val := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.star_apply, Matrix.kronecker_apply, StarMul.star_mul, mul_comm]
    rw [unitary.mem_iff, hstar, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      W₁.2.1, W₂.2.1, W₁.2.2, W₂.2.2, one_kronecker_one]
    exact ⟨rfl, rfl⟩⟩

theorem setPair_eq {V : Type} [DecidableEq V] (x : Config V) (e : V × V) (he : e.1 ≠ e.2)
    (ab : EdgeSpace) :
    setPair x e ab e.1 = ab.1 ∧ setPair x e ab e.2 = ab.2 := by
  simp [setPair, he.symm]

theorem setPair_self {V : Type} [DecidableEq V] (x : Config V) (e : V × V) :
    setPair x e (x e.1, x e.2) = x := by
  ext v; unfold setPair
  by_cases h1 : v = e.1
  · subst h1; simp
  · by_cases h2 : v = e.2
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem setPair_setPair {V : Type} [DecidableEq V] (x : Config V) (e : V × V)
    (ab cd : EdgeSpace) :
    setPair (setPair x e ab) e cd = setPair x e cd := by
  ext v; unfold setPair
  by_cases h1 : v = e.1
  · simp [h1]
  · by_cases h2 : v = e.2 <;> simp [h1, h2]

theorem setPair_comm {V : Type} [DecidableEq V] (x : Config V) {e₁ e₂ : V × V}
    (h11 : e₁.1 ≠ e₂.1) (h12 : e₁.1 ≠ e₂.2) (h21 : e₁.2 ≠ e₂.1) (h22 : e₁.2 ≠ e₂.2)
    (ab cd : EdgeSpace) :
    setPair (setPair x e₁ ab) e₂ cd = setPair (setPair x e₂ cd) e₁ ab := by
  ext v; unfold setPair
  by_cases ha : v = e₁.1
  · subst ha; simp [h11, h12]
  · by_cases hb : v = e₁.2
    · subst hb; simp [ha, h21, h22]
    · by_cases hc : v = e₂.1
      · subst hc; simp [ha, hb]
      · by_cases hd : v = e₂.2
        · subst hd; simp [ha, hb, hc]
        · simp [ha, hb, hc, hd]

theorem applyGate2_mul {V : Type} [DecidableEq V] (e : V × V) (he : e.1 ≠ e.2)
    (U W : Gate EdgeSpace) (ψ : Config V → ℂ) :
    applyGate2 e U (applyGate2 e W ψ) = applyGate2 e (U * W) ψ := by
  ext x
  unfold applyGate2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro cd _
  have hterm : ∀ ab : EdgeSpace,
      U.val (x e.1, x e.2) ab *
        (W.val (setPair x e ab e.1, setPair x e ab e.2) cd * ψ (setPair (setPair x e ab) e cd)) =
      (U.val (x e.1, x e.2) ab * W.val ab cd) * ψ (setPair x e cd) := by
    intro ab
    rw [(setPair_eq x e he ab).1, (setPair_eq x e he ab).2, setPair_setPair]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  rfl

theorem applyGate2_one {V : Type} [DecidableEq V] (e : V × V) (ψ : Config V → ℂ) :
    applyGate2 e 1 ψ = ψ := by
  ext x
  unfold applyGate2
  change ∑ ab : EdgeSpace, (1 : Mat EdgeSpace) (x e.1, x e.2) ab * ψ (setPair x e ab) = ψ x
  rw [Finset.sum_eq_single (x e.1, x e.2)]
  · simp [setPair_self]
  · intro ab _ hab; simp [Matrix.one_apply, hab.symm]
  · intro h; exact absurd (mem_univ _) h

theorem applyGate1_one {V : Type} [DecidableEq V] (v : V) (ψ : Config V → ℂ) :
    applyGate1 v 1 ψ = ψ := by
  ext x
  unfold applyGate1
  change ∑ q : Qubit, (1 : Mat Qubit) (x v) q * ψ (setSite x v q) = ψ x
  rw [Finset.sum_eq_single (x v)]
  · simp [setSite]
  · intro q _ hq; simp [Matrix.one_apply, hq.symm]
  · intro h; exact absurd (mem_univ _) h

theorem applyGate2_comm {V : Type} [DecidableEq V] {e₁ e₂ : V × V}
    (h11 : e₁.1 ≠ e₂.1) (h12 : e₁.1 ≠ e₂.2) (h21 : e₁.2 ≠ e₂.1) (h22 : e₁.2 ≠ e₂.2)
    (U₁ U₂ : Gate EdgeSpace) (ψ : Config V → ℂ) :
    applyGate2 e₁ U₁ (applyGate2 e₂ U₂ ψ) = applyGate2 e₂ U₂ (applyGate2 e₁ U₁ ψ) := by
  ext x
  unfold applyGate2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro cd _
  apply sum_congr rfl; intro ab _
  have hs1 : setPair x e₁ ab e₂.1 = x e₂.1 ∧ setPair x e₁ ab e₂.2 = x e₂.2 := by
    simp [setPair, h11.symm, h12.symm, h21.symm, h22.symm]
  have hs2 : setPair x e₂ cd e₁.1 = x e₁.1 ∧ setPair x e₂ cd e₁.2 = x e₁.2 := by
    simp [setPair, h11, h12, h21, h22]
  rw [hs1.1, hs1.2, hs2.1, hs2.2, setPair_comm x h11 h12 h21 h22]
  ring

theorem applyGate1_comm {V : Type} [DecidableEq V] {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (W₁ W₂ : Gate Qubit) (ψ : Config V → ℂ) :
    applyGate1 v₁ W₁ (applyGate1 v₂ W₂ ψ) = applyGate1 v₂ W₂ (applyGate1 v₁ W₁ ψ) := by
  ext x
  unfold applyGate1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro q₂ _
  apply sum_congr rfl; intro q₁ _
  have h1 : setSite x v₁ q₁ v₂ = x v₂ := Function.update_of_ne hne.symm _ _
  have h2 : setSite x v₂ q₂ v₁ = x v₁ := Function.update_of_ne hne _ _
  have h3 : setSite (setSite x v₁ q₁) v₂ q₂ = setSite (setSite x v₂ q₂) v₁ q₁ :=
    Function.update_comm hne _ _ _
  rw [h1, h2, h3]
  ring

theorem applyGate1_comm_gate2 {V : Type} [DecidableEq V] {v : V} {e : V × V}
    (h1 : v ≠ e.1) (h2 : v ≠ e.2) (W : Gate Qubit) (U : Gate EdgeSpace) (ψ : Config V → ℂ) :
    applyGate1 v W (applyGate2 e U ψ) = applyGate2 e U (applyGate1 v W ψ) := by
  ext x
  unfold applyGate1 applyGate2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro ab _
  apply sum_congr rfl; intro q _
  have hs1 : setSite x v q e.1 = x e.1 ∧ setSite x v q e.2 = x e.2 :=
    ⟨Function.update_of_ne h1.symm _ _, Function.update_of_ne h2.symm _ _⟩
  have hs2 : setPair x e ab v = x v := by simp [setPair, h1, h2]
  have hs3 : setPair (setSite x v q) e ab = setSite (setPair x e ab) v q := by
    ext w
    by_cases hw : w = v
    · subst hw; simp [setPair, setSite, h1, h2]
    · by_cases hw1 : w = e.1
      · subst hw1; simp [setPair, setSite, hw]
      · by_cases hw2 : w = e.2
        · subst hw2; simp [setPair, setSite, hw, hw1]
        · simp [setPair, setSite, hw, hw1, hw2]
  rw [hs1.1, hs1.2, hs2, hs3]
  ring

theorem applyGate1_pair_eq_tensor {V : Type} [DecidableEq V] {e : V × V} (he : e.1 ≠ e.2)
    (W₁ W₂ : Gate Qubit) (ψ : Config V → ℂ) :
    applyGate1 e.1 W₁ (applyGate1 e.2 W₂ ψ) = applyGate2 e (tensorGate W₁ W₂) ψ := by
  ext x
  unfold applyGate1 applyGate2
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  apply sum_congr rfl; intro ab _
  have h1 : setSite x e.1 ab.1 e.2 = x e.2 := Function.update_of_ne he.symm _ _
  have h2 : setSite (setSite x e.1 ab.1) e.2 ab.2 = setPair x e ab := by
    ext w
    by_cases hw2 : w = e.2
    · subst hw2; simp [setSite, setPair, he.symm]
    · by_cases hw1 : w = e.1
      · subst hw1; simp [setSite, setPair, hw2]
      · simp [setSite, setPair, hw1, hw2]
  rw [h1, h2]
  change W₁.val (x e.1) ab.1 * (W₂.val (x e.2) ab.2 * ψ (setPair x e ab)) =
    (W₁.val (x e.1) ab.1 * W₂.val (x e.2) ab.2) * ψ (setPair x e ab)
  ring

theorem applyGate1_absorb_gate2 {V : Type} [DecidableEq V] {e : V × V} (he : e.1 ≠ e.2)
    (W₁ W₂ : Gate Qubit) (U : Gate EdgeSpace) (ψ : Config V → ℂ) :
    applyGate1 e.1 W₁ (applyGate1 e.2 W₂ (applyGate2 e U ψ)) =
      applyGate2 e (tensorGate W₁ W₂ * U) ψ := by
  rw [applyGate1_pair_eq_tensor he, applyGate2_mul e he]

theorem applyGate2_norm_sq {V : Type} [DecidableEq V] [Fintype V]
    (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ : Config V → ℂ) :
    ∑ x : Config V, ‖applyGate2 e U ψ x‖ ^ 2 = ∑ x : Config V, ‖ψ x‖ ^ 2 := by
  let Rest := {v : V // v ≠ e.1 ∧ v ≠ e.2}
  let eC : (EdgeSpace × (Rest → Qubit)) ≃ Config V :=
    { toFun := fun ⟨ab, r⟩ v =>
        if h1 : v = e.1 then ab.1
        else if h2 : v = e.2 then ab.2
        else r ⟨v, h1, h2⟩
      invFun := fun x => ((x e.1, x e.2), fun v => x v.1)
      left_inv := fun ⟨⟨a, b⟩, r⟩ => by
        ext
        · simp
        · simp [he.symm]
        · rename_i v; simp [v.2.1, v.2.2]
      right_inv := fun x => by
        ext v
        by_cases h1 : v = e.1
        · subst h1; simp
        · by_cases h2 : v = e.2
          · subst h2; simp [h1]
          · simp [h1, h2] }
  rw [← eC.sum_comp, ← eC.sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl; intro r _
  have hcomplex :
      (∑ ab : EdgeSpace, star (applyGate2 e U ψ (eC (ab, r))) * applyGate2 e U ψ (eC (ab, r))) =
      ∑ cd : EdgeSpace, star (ψ (eC (cd, r))) * ψ (eC (cd, r)) := by
    have heval : ∀ ab : EdgeSpace,
        applyGate2 e U ψ (eC (ab, r)) =
          ∑ cd : EdgeSpace, U.val ab cd * ψ (eC (cd, r)) := by
      intro ab
      unfold applyGate2
      have hcoord : (eC (ab, r) e.1, eC (ab, r) e.2) = ab := by
        simp [eC, he.symm]
      rw [hcoord]
      apply sum_congr rfl; intro cd _
      congr 1; congr 1; ext v
      by_cases h1 : v = e.1
      · subst h1; simp [setPair, eC]
      · by_cases h2 : v = e.2
        · subst h2; simp [setPair, eC, h1]
        · simp [setPair, eC, h1, h2]
    simp_rw [heval, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext cd₁
      rw [Finset.sum_comm]
    have hunit : ∀ cd₁ cd₂ : EdgeSpace,
        (∑ ab : EdgeSpace,
          star (ψ (eC (cd₁, r))) * star (U.val ab cd₁) * (U.val ab cd₂ * ψ (eC (cd₂, r)))) =
        if cd₁ = cd₂ then star (ψ (eC (cd₁, r))) * ψ (eC (cd₁, r)) else 0 := by
      intro cd₁ cd₂
      have hfactor : ∀ ab : EdgeSpace,
          star (ψ (eC (cd₁, r))) * star (U.val ab cd₁) * (U.val ab cd₂ * ψ (eC (cd₂, r))) =
          (star (ψ (eC (cd₁, r))) * ψ (eC (cd₂, r))) * (star (U.val ab cd₁) * U.val ab cd₂) := by
        intro ab; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hu : (∑ ab : EdgeSpace, star (U.val ab cd₁) * U.val ab cd₂) =
          (star U.val * U.val) cd₁ cd₂ := by
        rw [Matrix.mul_apply]; apply sum_congr rfl; intro ab _; simp [Matrix.star_apply]
      rw [hu, U.2.1, Matrix.one_apply]
      by_cases h : cd₁ = cd₂
      · subst h; simp
      · simp [h]
    have hcomm_star :
        (∑ cd₁, ∑ y, ∑ x,
          star (U.val x cd₁) * star (ψ (eC (cd₁, r))) * (U.val x y * ψ (eC (y, r)))) =
        ∑ cd₁, ∑ cd₂, ∑ ab : EdgeSpace,
          star (ψ (eC (cd₁, r))) * star (U.val ab cd₁) * (U.val ab cd₂ * ψ (eC (cd₂, r))) := by
      apply sum_congr rfl; intro cd₁ _
      apply sum_congr rfl; intro cd₂ _
      apply sum_congr rfl; intro ab _
      ring
    rw [hcomm_star]
    simp_rw [hunit]
    simp
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact hre

theorem applyGate2_continuous {V α : Type} [DecidableEq V] [TopologicalSpace α]
    (e : V × V) {U : α → Gate EdgeSpace} {ψ : α → Config V → ℂ}
    (hU : Continuous U) (hψ : ∀ x, Continuous (fun a => ψ a x)) (x : Config V) :
    Continuous (fun a => applyGate2 e (U a) (ψ a) x) := by
  unfold applyGate2
  refine continuous_finset_sum univ fun ab _ => ?_
  have hentry : Continuous (fun a => (U a).val (x e.1, x e.2) ab) := by
    have hval : Continuous (fun g : Gate EdgeSpace => g.val (x e.1, x e.2) ab) :=
      (continuous_apply ab).comp ((continuous_apply (x e.1, x e.2)).comp continuous_subtype_val)
    exact hval.comp hU
  exact hentry.mul (hψ (setPair x e ab))

/-! ### 2. Concrete L×L open grid and 4-matching nearest-neighbor schedule -/

abbrev Site (L : ℕ) := Fin L × Fin L

def sitePoint {L : ℕ} (x : Site L) : Point := (x.1.1, x.2.1)

theorem sitePoint_injective {L : ℕ} : Function.Injective (sitePoint (L := L)) := by
  intro a b h
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Manhattan (L₁) distance on `Site L`. -/
def siteDist {L : ℕ} (x y : Site L) : ℕ :=
  Int.natAbs ((x.1.1 : ℤ) - y.1.1) + Int.natAbs ((x.2.1 : ℤ) - y.2.1)

theorem siteDist_symm {L : ℕ} (x y : Site L) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← Int.natAbs_neg ((x.1.1 : ℤ) - y.1.1), neg_sub,
    ← Int.natAbs_neg ((x.2.1 : ℤ) - y.2.1), neg_sub]

theorem siteDist_self {L : ℕ} (x : Site L) : siteDist x x = 0 := by
  simp [siteDist]

theorem siteDist_triangle {L : ℕ} (x y z : Site L) :
    siteDist x z ≤ siteDist x y + siteDist y z := by
  unfold siteDist
  have h1 : Int.natAbs ((x.1.1 : ℤ) - z.1.1) ≤
      Int.natAbs ((x.1.1 : ℤ) - y.1.1) + Int.natAbs ((y.1.1 : ℤ) - z.1.1) := by
    have h := Int.natAbs_add_le ((x.1.1 : ℤ) - y.1.1) ((y.1.1 : ℤ) - z.1.1)
    rwa [sub_add_sub_cancel] at h
  have h2 : Int.natAbs ((x.2.1 : ℤ) - z.2.1) ≤
      Int.natAbs ((x.2.1 : ℤ) - y.2.1) + Int.natAbs ((y.2.1 : ℤ) - z.2.1) := by
    have h := Int.natAbs_add_le ((x.2.1 : ℤ) - y.2.1) ((y.2.1 : ℤ) - z.2.1)
    rwa [sub_add_sub_cancel] at h
  omega

/-- Decidable membership predicate for the 4 planar nearest-neighbor matchings on `Site L`:
- `phase = 0` (`H1`): `((r, c), (r, c+1))` with `c` even
- `phase = 1` (`H2`): `((r, c), (r, c+1))` with `c` odd
- `phase = 2` (`V1`): `((r, c), (r+1, c))` with `r` even
- `phase = 3` (`V2`): `((r, c), (r+1, c))` with `r` odd -/
def isMatchingEdge {L : ℕ} (phase : Fin 4) (e : Site L × Site L) : Bool :=
  match phase.1 with
  | 0 => (e.1.1 == e.2.1) && (e.1.2.1 % 2 == 0) && (e.2.2.1 == e.1.2.1 + 1)
  | 1 => (e.1.1 == e.2.1) && (e.1.2.1 % 2 == 1) && (e.2.2.1 == e.1.2.1 + 1)
  | 2 => (e.1.2 == e.2.2) && (e.1.1.1 % 2 == 0) && (e.2.1.1 == e.1.1.1 + 1)
  | _ => (e.1.2 == e.2.2) && (e.1.1.1 % 2 == 1) && (e.2.1.1 == e.1.1.1 + 1)

def matchingSet (L : ℕ) (phase : Fin 4) : Finset (Site L × Site L) :=
  univ.filter fun e => isMatchingEdge phase e = true

theorem matchingSet_proper {L : ℕ} (phase : Fin 4) {e : Site L × Site L}
    (he : e ∈ matchingSet L phase) :
    e.1 ≠ e.2 ∧ side (sitePoint e.1) (sitePoint e.2) ∧ siteDist e.1 e.2 = 1 := by
  simp only [matchingSet, mem_filter, mem_univ, true_and] at he
  fin_cases phase <;>
    simp only [isMatchingEdge, Bool.and_eq_true, beq_iff_eq] at he
  · obtain ⟨⟨hr, _⟩, hc⟩ := he
    refine ⟨fun h => by rw [h] at hc; omega, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, Or.inl (congrArg Fin.val hr)⟩ <;> simp [sitePoint] <;> omega
    · simp [siteDist, hr, hc]
  · obtain ⟨⟨hr, _⟩, hc⟩ := he
    refine ⟨fun h => by rw [h] at hc; omega, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, Or.inl (congrArg Fin.val hr)⟩ <;> simp [sitePoint] <;> omega
    · simp [siteDist, hr, hc]
  · obtain ⟨⟨hc, _⟩, hr⟩ := he
    refine ⟨fun h => by rw [h] at hr; omega, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, Or.inr (congrArg Fin.val hc)⟩ <;> simp [sitePoint] <;> omega
    · simp [siteDist, hr, hc]
  · obtain ⟨⟨hc, _⟩, hr⟩ := he
    refine ⟨fun h => by rw [h] at hr; omega, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, Or.inr (congrArg Fin.val hc)⟩ <;> simp [sitePoint] <;> omega
    · simp [siteDist, hr, hc]

theorem matchingSet_disjoint {L : ℕ} (phase : Fin 4) {e₁ e₂ : Site L × Site L}
    (h₁ : e₁ ∈ matchingSet L phase) (h₂ : e₂ ∈ matchingSet L phase) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  simp only [matchingSet, mem_filter, mem_univ, true_and] at h₁ h₂
  fin_cases phase <;>
    simp only [isMatchingEdge, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  · obtain ⟨⟨hr1, hm1⟩, hc1⟩ := h₁
    obtain ⟨⟨hr2, hm2⟩, hc2⟩ := h₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne; apply Prod.ext h; apply Prod.ext (hr1.symm.trans (by rw [h]; exact hr2))
      apply Fin.ext; rw [hc1, hc2, h]
    · intro h; rw [h] at hm1; omega
    · intro h; rw [← h] at hm2; omega
    · intro h; apply hne
      have hc : e₁.1.2 = e₂.1.2 := Fin.ext (by
        have h' : e₁.2.2.1 = e₂.2.2.1 := congrArg (fun p : Site L => p.2.1) h
        omega)
      have hr : e₁.1.1 = e₂.1.1 := hr1.trans ((congrArg Prod.fst h).trans hr2.symm)
      exact Prod.ext (Prod.ext hr hc) h
  · obtain ⟨⟨hr1, hm1⟩, hc1⟩ := h₁
    obtain ⟨⟨hr2, hm2⟩, hc2⟩ := h₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne; apply Prod.ext h; apply Prod.ext (hr1.symm.trans (by rw [h]; exact hr2))
      apply Fin.ext; rw [hc1, hc2, h]
    · intro h; rw [h] at hm1; omega
    · intro h; rw [← h] at hm2; omega
    · intro h; apply hne
      have hc : e₁.1.2 = e₂.1.2 := Fin.ext (by
        have h' : e₁.2.2.1 = e₂.2.2.1 := congrArg (fun p : Site L => p.2.1) h
        omega)
      have hr : e₁.1.1 = e₂.1.1 := hr1.trans ((congrArg Prod.fst h).trans hr2.symm)
      exact Prod.ext (Prod.ext hr hc) h
  · obtain ⟨⟨hc1, hm1⟩, hr1⟩ := h₁
    obtain ⟨⟨hc2, hm2⟩, hr2⟩ := h₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne; apply Prod.ext h
      apply Prod.ext (Fin.ext (by rw [hr1, hr2, h])) (hc1.symm.trans (by rw [h]; exact hc2))
    · intro h; rw [h] at hm1; omega
    · intro h; rw [← h] at hm2; omega
    · intro h; apply hne
      have hr : e₁.1.1 = e₂.1.1 := Fin.ext (by
        have h' : e₁.2.1.1 = e₂.2.1.1 := congrArg (fun p : Site L => p.1.1) h
        omega)
      have hc : e₁.1.2 = e₂.1.2 := hc1.trans ((congrArg Prod.snd h).trans hc2.symm)
      exact Prod.ext (Prod.ext hr hc) h
  · obtain ⟨⟨hc1, hm1⟩, hr1⟩ := h₁
    obtain ⟨⟨hc2, hm2⟩, hr2⟩ := h₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hne; apply Prod.ext h
      apply Prod.ext (Fin.ext (by rw [hr1, hr2, h])) (hc1.symm.trans (by rw [h]; exact hc2))
    · intro h; rw [h] at hm1; omega
    · intro h; rw [← h] at hm2; omega
    · intro h; apply hne
      have hr : e₁.1.1 = e₂.1.1 := Fin.ext (by
        have h' : e₁.2.1.1 = e₂.2.1.1 := congrArg (fun p : Site L => p.1.1) h
        omega)
      have hc : e₁.1.2 = e₂.1.2 := hc1.trans ((congrArg Prod.snd h).trans hc2.symm)
      exact Prod.ext (Prod.ext hr hc) h

/-- Every undirected nearest-neighbor edge of the `L × L` open grid belongs to
one of the 4 planar matchings. -/
theorem matchingSet_covers_sides {L : ℕ} {x y : Site L} (hne : x ≠ y)
    (hs : side (sitePoint x) (sitePoint y)) :
    ∃ phase : Fin 4, (x, y) ∈ matchingSet L phase ∨ (y, x) ∈ matchingSet L phase := by
  obtain ⟨⟨h1, h2⟩, haxis⟩ := hs
  simp only [sitePoint] at h1 h2 haxis
  rcases haxis with hr | hc
  · have hreq : x.1 = y.1 := Fin.ext hr
    have hcne : x.2.1 ≠ y.2.1 := fun h => hne (Prod.ext hreq (Fin.ext h))
    have hcases : y.2.1 = x.2.1 + 1 ∨ x.2.1 = y.2.1 + 1 := by omega
    rcases hcases with hxy | hyx
    · by_cases hp : x.2.1 % 2 = 0
      · exact ⟨0, Or.inl (by simp [matchingSet, isMatchingEdge, hreq, hp, hxy])⟩
      · have hp1 : x.2.1 % 2 = 1 := by omega
        exact ⟨1, Or.inl (by simp [matchingSet, isMatchingEdge, hreq, hp1, hxy])⟩
    · by_cases hp : y.2.1 % 2 = 0
      · exact ⟨0, Or.inr (by simp [matchingSet, isMatchingEdge, hreq.symm, hp, hyx])⟩
      · have hp1 : y.2.1 % 2 = 1 := by omega
        exact ⟨1, Or.inr (by simp [matchingSet, isMatchingEdge, hreq.symm, hp1, hyx])⟩
  · have hceq : x.2 = y.2 := Fin.ext hc
    have hrne : x.1.1 ≠ y.1.1 := fun h => hne (Prod.ext (Fin.ext h) hceq)
    have hcases : y.1.1 = x.1.1 + 1 ∨ x.1.1 = y.1.1 + 1 := by omega
    rcases hcases with hxy | hyx
    · by_cases hp : x.1.1 % 2 = 0
      · exact ⟨2, Or.inl (by simp [matchingSet, isMatchingEdge, hceq, hp, hxy])⟩
      · have hp1 : x.1.1 % 2 = 1 := by omega
        exact ⟨3, Or.inl (by simp [matchingSet, isMatchingEdge, hceq, hp1, hxy])⟩
    · by_cases hp : y.1.1 % 2 = 0
      · exact ⟨2, Or.inr (by simp [matchingSet, isMatchingEdge, hceq.symm, hp, hyx])⟩
      · have hp1 : y.1.1 % 2 = 1 := by omega
        exact ⟨3, Or.inr (by simp [matchingSet, isMatchingEdge, hceq.symm, hp1, hyx])⟩

theorem matchingSet_touches_every_site {L : ℕ} (hL : 2 ≤ L) (x : Site L) :
    ∃ phase : Fin 4, ∃ e ∈ matchingSet L phase, e.1 = x ∨ e.2 = x := by
  by_cases h0 : x.2.1 + 1 < L
  · let y : Site L := (x.1, ⟨x.2.1 + 1, h0⟩)
    have hne : x ≠ y := fun h => by
      have := congrArg (fun p : Site L => p.2.1) h; dsimp [y] at this; omega
    have hs : side (sitePoint x) (sitePoint y) := by
      refine ⟨⟨?_, ?_⟩, Or.inl rfl⟩ <;> (simp [sitePoint, y]; try omega)
    obtain ⟨ph, hph | hph⟩ := matchingSet_covers_sides hne hs
    · exact ⟨ph, (x, y), hph, Or.inl rfl⟩
    · exact ⟨ph, (y, x), hph, Or.inr rfl⟩
  · have hpos : 0 < x.2.1 := by omega
    let y : Site L := (x.1, ⟨x.2.1 - 1, by omega⟩)
    have hne : y ≠ x := fun h => by
      have := congrArg (fun p : Site L => p.2.1) h; dsimp [y] at this; omega
    have hs : side (sitePoint y) (sitePoint x) := by
      refine ⟨⟨?_, ?_⟩, Or.inl rfl⟩ <;> (simp [sitePoint, y]; try omega)
    obtain ⟨ph, hph | hph⟩ := matchingSet_covers_sides hne hs
    · exact ⟨ph, (y, x), hph, Or.inr rfl⟩
    · exact ⟨ph, (x, y), hph, Or.inl rfl⟩

/-! ### 3. Concrete depth-d 4-matching Haar-random circuit space and state -/

def layerPhase (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt t (by decide)⟩

/-- A gate slot in a depth-`d` 4-matching circuit on the `L × L` open grid. -/
abbrev GatePos (L d : ℕ) :=
  Σ t : Fin d, {e : Site L × Site L // e ∈ matchingSet L (layerPhase t.1)}

/-- Parameter space of all 2-qubit gates in the depth-`d` circuit. -/
abbrev CircuitSpace (L d : ℕ) := GatePos L d → Gate EdgeSpace

/-- Independent product Haar measure on `CircuitSpace L d`. -/
def circuitMeasure (L d : ℕ) : Measure (CircuitSpace L d) :=
  Measure.pi (fun _ : GatePos L d => haarGate EdgeSpace)

instance circuitMeasure_isProb (L d : ℕ) : IsProbabilityMeasure (circuitMeasure L d) := by
  unfold circuitMeasure
  infer_instance

/-- Deterministic list of edges in a matching via `Finset.toList`. -/
def matchingList (L : ℕ) (phase : Fin 4) : List (Site L × Site L) :=
  (matchingSet L phase).toList

theorem mem_matchingList_iff {L : ℕ} (phase : Fin 4) (e : Site L × Site L) :
    e ∈ matchingList L phase ↔ e ∈ matchingSet L phase :=
  Finset.mem_toList

theorem matchingList_nodup (L : ℕ) (phase : Fin 4) :
    (matchingList L phase).Nodup :=
  Finset.nodup_toList _

/-- Apply a list of gates sequentially (left-to-right). -/
def applyGateList {V : Type} [DecidableEq V] :
    List ((V × V) × Gate EdgeSpace) → (Config V → ℂ) → (Config V → ℂ)
  | [], ψ => ψ
  | (e, U) :: rest, ψ => applyGateList rest (applyGate2 e U ψ)

theorem applyGateList_append {V : Type} [DecidableEq V]
    (l₁ l₂ : List ((V × V) × Gate EdgeSpace)) (ψ : Config V → ℂ) :
    applyGateList (l₁ ++ l₂) ψ = applyGateList l₂ (applyGateList l₁ ψ) := by
  induction l₁ generalizing ψ with
  | nil => rfl
  | cons h t ih => exact ih _

theorem applyGateList_norm_sq {V : Type} [DecidableEq V] [Fintype V]
    (l : List ((V × V) × Gate EdgeSpace))
    (hprop : ∀ p ∈ l, p.1.1 ≠ p.1.2) (ψ : Config V → ℂ) :
    ∑ x : Config V, ‖applyGateList l ψ x‖ ^ 2 = ∑ x : Config V, ‖ψ x‖ ^ 2 := by
  induction l generalizing ψ with
  | nil => rfl
  | cons hd tl ih =>
    rw [applyGateList, ih (fun p hp => hprop p (List.mem_cons_of_mem hd hp)),
      applyGate2_norm_sq hd.1 (hprop hd (List.mem_cons_self)) hd.2 ψ]

theorem applyGateList_continuous {V α : Type} [DecidableEq V] [TopologicalSpace α]
    (l : List ((V × V) × (α → Gate EdgeSpace)))
    (hU : ∀ p ∈ l, Continuous p.2)
    {ψ : α → Config V → ℂ} (hψ : ∀ x, Continuous (fun a => ψ a x)) (x : Config V) :
    Continuous (fun a => applyGateList (l.map fun p => (p.1, p.2 a)) (ψ a) x) := by
  induction l generalizing ψ x with
  | nil => exact hψ x
  | cons hd tl ih =>
    simp only [List.map_cons, applyGateList]
    exact ih (fun p hp => hU p (List.mem_cons_of_mem hd hp))
      (fun y => applyGate2_continuous hd.1 (hU hd (List.mem_cons_self)) hψ y) x

/-- Apply a single layer `t : Fin d` of the circuit `u : CircuitSpace L d`. -/
def layerGates {L d : ℕ} (t : Fin d) (u : CircuitSpace L d) :
    List ((Site L × Site L) × Gate EdgeSpace) :=
  (matchingList L (layerPhase t.1)).attach.map fun ⟨e, he⟩ =>
    (e, u ⟨t, ⟨e, (mem_matchingList_iff _ _).mp he⟩⟩)

def applyLayer {L d : ℕ} (t : Fin d) (u : CircuitSpace L d)
    (ψ : Config (Site L) → ℂ) : Config (Site L) → ℂ :=
  applyGateList (layerGates t u) ψ

/-- All-zero initial computational basis state `|0^n⟩`. -/
def zeroState (V : Type) [Fintype V] : Config V → ℂ :=
  fun x => if ∀ v : V, x v = 0 then 1 else 0

theorem zeroState_norm_sq (V : Type) [Fintype V] [DecidableEq V] :
    ∑ x : Config V, ‖zeroState V x‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (fun _ : V => (0 : Qubit))]
  · simp [zeroState]
  · intro x _ hx
    have hne : ¬ ∀ v : V, x v = 0 := fun h => hx (funext h)
    simp [zeroState, hne]
  · intro h; exact absurd (mem_univ _) h

/-- State after applying the first `k ≤ d` layers of circuit `u`. -/
def circuitStateUpTo {L d : ℕ} (u : CircuitSpace L d) :
    ∀ k : ℕ, k ≤ d → (Config (Site L) → ℂ)
  | 0, _ => zeroState (Site L)
  | k + 1, hk => applyLayer ⟨k, hk⟩ u (circuitStateUpTo u k (Nat.le_of_succ_le hk))

/-- Output state `U |0^n⟩` of the depth-`d` 4-matching circuit `u`. -/
def circuitState {L d : ℕ} (u : CircuitSpace L d) : Config (Site L) → ℂ :=
  circuitStateUpTo u d le_rfl

theorem applyLayer_norm_sq {L d : ℕ} (t : Fin d) (u : CircuitSpace L d)
    (ψ : Config (Site L) → ℂ) :
    ∑ x : Config (Site L), ‖applyLayer t u ψ x‖ ^ 2 = ∑ x : Config (Site L), ‖ψ x‖ ^ 2 := by
  apply applyGateList_norm_sq
  intro p hp
  simp only [layerGates, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
  obtain ⟨e, he, rfl⟩ := hp
  exact (matchingSet_proper _ ((mem_matchingList_iff _ _).mp he)).1

theorem circuitStateUpTo_norm_sq {L d : ℕ} (u : CircuitSpace L d) (k : ℕ) (hk : k ≤ d) :
    ∑ x : Config (Site L), ‖circuitStateUpTo u k hk x‖ ^ 2 = 1 := by
  induction k with
  | zero => exact zeroState_norm_sq (Site L)
  | succ k ih =>
    rw [circuitStateUpTo, applyLayer_norm_sq, ih (Nat.le_of_succ_le hk)]

theorem circuitState_norm_sq {L d : ℕ} (u : CircuitSpace L d) :
    ∑ x : Config (Site L), ‖circuitState u x‖ ^ 2 = 1 :=
  circuitStateUpTo_norm_sq u d le_rfl

theorem circuitState_continuous {L d : ℕ} (x : Config (Site L)) :
    Continuous (fun u : CircuitSpace L d => circuitState u x) := by
  suffices h : ∀ k (hk : k ≤ d) (y : Config (Site L)),
      Continuous (fun u : CircuitSpace L d => circuitStateUpTo u k hk y) from h d le_rfl x
  intro k
  induction k with
  | zero => intro _ y; exact continuous_const
  | succ k ih =>
    intro hk y
    unfold circuitStateUpTo applyLayer layerGates
    let l : List ((Site L × Site L) × (CircuitSpace L d → Gate EdgeSpace)) :=
      (matchingList L (layerPhase k)).attach.map fun ⟨e, he⟩ =>
        (e, fun u => u ⟨⟨k, hk⟩, ⟨e, (mem_matchingList_iff _ _).mp he⟩⟩)
    have hl : ∀ u : CircuitSpace L d,
        (matchingList L (layerPhase k)).attach.map (fun ⟨e, he⟩ =>
          (e, u ⟨⟨k, hk⟩, ⟨e, (mem_matchingList_iff _ _).mp he⟩⟩)) =
        l.map (fun p => (p.1, p.2 u)) := fun u => by simp [l]
    simp_rw [hl]
    refine applyGateList_continuous l ?_ (ih (Nat.le_of_succ_le hk)) y
    intro p hp
    simp only [l, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact continuous_apply _

/-- Ideal Born probability distribution `p_U(b) = |⟨b|U|0^n⟩|²` on `Site L → Bool`. -/
def circuitBorn {L d : ℕ} (u : CircuitSpace L d) (b : Site L → Bool) : ℝ :=
  ‖circuitState u (fun v => bitToQubit (b v))‖ ^ 2

theorem circuitBorn_nonneg {L d : ℕ} (u : CircuitSpace L d) (b : Site L → Bool) :
    0 ≤ circuitBorn u b := sq_nonneg _

theorem circuitBorn_sum_one {L d : ℕ} (u : CircuitSpace L d) :
    ∑ b : Site L → Bool, circuitBorn u b = 1 := by
  let eB : (Site L → Bool) ≃ Config (Site L) :=
    Equiv.piCongrRight fun _ => bitQubitEquiv
  have h1 : (∑ b : Site L → Bool, circuitBorn u b) =
      ∑ x : Config (Site L), ‖circuitState u x‖ ^ 2 := by
    rw [← eB.sum_comp]
    rfl
  rw [h1, circuitState_norm_sq]

theorem circuitBorn_le_one {L d : ℕ} (u : CircuitSpace L d) (b : Site L → Bool) :
    circuitBorn u b ≤ 1 := by
  rw [← circuitBorn_sum_one u]
  exact single_le_sum (fun y _ => circuitBorn_nonneg u y) (mem_univ b)

theorem circuitBorn_continuous {L d : ℕ} (b : Site L → Bool) :
    Continuous (fun u : CircuitSpace L d => circuitBorn u b) :=
  ((circuitState_continuous _).norm).pow 2

theorem circuitBorn_stat {L d : ℕ} (b : Site L → Bool) :
    Statistic (fun u : CircuitSpace L d => circuitBorn u b) :=
  ⟨(circuitBorn_continuous b).measurable, 1, fun u => by
    rw [abs_of_nonneg (circuitBorn_nonneg u b)]; exact circuitBorn_le_one u b⟩

theorem circuitWalsh_stat {L d : ℕ} (S : Finset (Site L)) :
    Statistic (fun u : CircuitSpace L d => walsh (circuitBorn u) S) :=
  stat_sum fun b => stat_mul (circuitBorn_stat b) (stat_const (character b S))

/-! ### 4. Output single-qubit rotation absorption into last gates -/

/-- Whether gate slot `g : GatePos L d` is the last gate touching site `v`. -/
def touchesGate {L d : ℕ} (g : GatePos L d) (v : Site L) : Prop :=
  g.2.1.1 = v ∨ g.2.1.2 = v

instance touchesGate_dec {L d : ℕ} (g : GatePos L d) (v : Site L) :
    Decidable (touchesGate g v) := by
  unfold touchesGate; infer_instance

/-- Maximum layer index `t < d` at which site `v` is touched by some gate (for `L ≥ 2, d ≥ 4`). -/
def lastLayer {L d : ℕ} (v : Site L) : ℕ :=
  ((univ : Finset (GatePos L d)).filter (fun g => touchesGate g v)).sup (fun g => g.1.1)

theorem exists_touching_gate {L d : ℕ} (hL : 2 ≤ L) (hd : 4 ≤ d) (v : Site L) :
    ∃ g : GatePos L d, touchesGate g v := by
  obtain ⟨ph, e, he, hv⟩ := matchingSet_touches_every_site hL v
  have hlt : ph.1 < d := lt_of_lt_of_le ph.2 hd
  have hmod : layerPhase ph.1 = ph := Fin.ext (Nat.mod_eq_of_lt ph.2)
  exact ⟨⟨⟨ph.1, hlt⟩, ⟨e, hmod.symm ▸ he⟩⟩, hv⟩

/-- A single-qubit gate commutes past an entire layer if no edge in the layer touches `v`. -/
theorem applyGate1_comm_layer {L d : ℕ} (t : Fin d) (u : CircuitSpace L d)
    (v : Site L) (W : Gate Qubit)
    (hno : ∀ e ∈ matchingSet L (layerPhase t.1), e.1 ≠ v ∧ e.2 ≠ v)
    (ψ : Config (Site L) → ℂ) :
    applyGate1 v W (applyLayer t u ψ) = applyLayer t u (applyGate1 v W ψ) := by
  unfold applyLayer layerGates
  suffices h : ∀ (l : List ((Site L × Site L) × Gate EdgeSpace)),
      (∀ p ∈ l, p.1.1 ≠ v ∧ p.1.2 ≠ v) →
      ∀ φ, applyGate1 v W (applyGateList l φ) = applyGateList l (applyGate1 v W φ) by
    apply h
    intro p hp
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact hno e ((mem_matchingList_iff _ _).mp he)
  intro l
  induction l with
  | nil => intro _ φ; rfl
  | cons hd tl ih =>
    intro hne φ
    simp only [applyGateList]
    rw [ih (fun p hp => hne p (List.mem_cons_of_mem hd hp)),
      applyGate1_comm_gate2 (hne hd (List.mem_cons_self)).1.symm
        (hne hd (List.mem_cons_self)).2.symm]

/-- Commute an arbitrary product of single-qubit unitaries `W : Site L → Gate Qubit`
into left-multiplication on the last gate touching each site (for `L ≥ 2, d ≥ 4`). -/
def isLastAt {L d : ℕ} (g : GatePos L d) (v : Site L) : Bool :=
  decide (touchesGate g v ∧ g.1.1 = lastLayer (L := L) (d := d) v)

def absorbRotation {L d : ℕ} (W : Site L → Gate Qubit) (g : GatePos L d) : Gate EdgeSpace :=
  tensorGate
    (if isLastAt g g.2.1.1 then W g.2.1.1 else 1)
    (if isLastAt g g.2.1.2 then W g.2.1.2 else 1)

/-- Applying `applyGate1` over a finset of sites (order-independent by `applyGate1_comm`). -/
def applyGate1List {V : Type} [DecidableEq V] (W : V → Gate Qubit) :
    List V → (Config V → ℂ) → (Config V → ℂ)
  | [], ψ => ψ
  | v :: vs, ψ => applyGate1 v (W v) (applyGate1List W vs ψ)

theorem applyGate1List_eq_prodUnit {V : Type} [DecidableEq V] [Fintype V]
    (W : V → Gate Qubit) (l : List V) (hnodup : l.Nodup) (hfull : ∀ v : V, v ∈ l)
    (ψ : Config V → ℂ) (x : Config V) :
    applyGate1List W l ψ x =
      ∑ y : Config V, (∏ v : V, (W v).val (x v) (y v)) * ψ y := by
  -- Prove the general subset version by induction on `l`!
  suffices hsub : ∀ (m : List V), m.Nodup → ∀ (φ : Config V → ℂ) (z : Config V),
      applyGate1List W m φ z =
        ∑ f : {v : V // v ∈ m} → Qubit,
          (∏ v : {v : V // v ∈ m}, (W v.1).val (z v.1) (f v)) *
          φ (fun w => if hw : w ∈ m then f ⟨w, hw⟩ else z w) by
    rw [hsub l hnodup ψ x]
    let eF : ({v : V // v ∈ l} → Qubit) ≃ Config V :=
      { toFun := fun f w => f ⟨w, hfull w⟩
        invFun := fun y v => y v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← eF.sum_comp]
    apply sum_congr rfl; intro f _
    congr 1
    · exact Finset.prod_bij (fun v _ => v.1) (fun _ _ => mem_univ _)
        (fun a _ b _ h => Subtype.ext h)
        (fun v _ => ⟨⟨v, hfull v⟩, mem_univ _, rfl⟩)
        (fun v _ => rfl)
    · congr 1; ext w; simp [eF, hfull w]
  intro m
  induction m with
  | nil =>
    intro _ φ z
    simp only [applyGate1List]
    have huniv : (univ : Finset ({v : V // v ∈ ([] : List V)} → Qubit)) = {fun v => False.elim (List.not_mem_nil v.2)} := by
      ext f; simp only [mem_univ, mem_singleton, true_iff]; ext ⟨v, hv⟩; exact False.elim (List.not_mem_nil hv)
    rw [huniv, Finset.sum_singleton,
      Finset.prod_eq_one (fun ⟨v, hv⟩ _ => False.elim (List.not_mem_nil hv)), one_mul]
    congr 1
  | cons a tl ih =>
    intro hnd φ z
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd_tl⟩ := hnd
    rw [applyGate1List, applyGate1]
    simp_rw [ih hnd_tl φ]
    let eS : (Qubit × ({v : V // v ∈ tl} → Qubit)) ≃ ({v : V // v ∈ a :: tl} → Qubit) :=
      { toFun := fun ⟨q, f⟩ v =>
          if hv : v.1 = a then q
          else f ⟨v.1, (List.mem_cons.mp v.2).resolve_left hv⟩
        invFun := fun g => (g ⟨a, List.mem_cons_self⟩,
          fun v => g ⟨v.1, List.mem_cons_of_mem a v.2⟩)
        left_inv := fun ⟨q, f⟩ => by
          ext
          · simp
          · rename_i v; have hne : v.1 ≠ a := fun h => ha (h ▸ v.2); simp [hne]
        right_inv := fun g => by
          ext ⟨v, hv⟩
          by_cases h : v = a
          · subst h; simp
          · simp [h] }
    rw [← eS.sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro f _
    rw [← mul_assoc]
    congr 1
    · let aSub : {v : V // v ∈ a :: tl} := ⟨a, List.mem_cons_self⟩
      conv_rhs => rw [← Finset.mul_prod_erase univ _ (mem_univ aSub)]
      congr 1
      · simp [aSub, eS]
      · refine Finset.prod_bij (fun v _ => ⟨v.1, List.mem_cons_of_mem a v.2⟩)
          (fun v _ => Finset.mem_erase.mpr ⟨fun h => ha ((show v.1 = a from congrArg Subtype.val h) ▸ v.2), mem_univ _⟩)
          (fun v₁ _ v₂ _ h => Subtype.ext (show v₁.1 = v₂.1 from
            congrArg (fun q : {v : V // v ∈ a :: tl} => q.1) h))
          (fun w hw => ⟨⟨w.1, (List.mem_cons.mp w.2).resolve_left
            (fun h => (Finset.ne_of_mem_erase hw) (Subtype.ext h))⟩, mem_univ _, rfl⟩)
          (fun v _ => ?_)
        have hne : v.1 ≠ a := fun h => ha (h ▸ v.2)
        simp [setSite, Function.update_of_ne hne, eS, hne]
    · congr 1; ext w
      by_cases hw : w = a
      · subst hw; simp [ha, setSite, eS]
      · by_cases htl : w ∈ tl
        · simp [hw, htl, eS]
        · simp [hw, htl, setSite, Function.update_of_ne hw]

private theorem applyGate1_comm_list {V : Type} [DecidableEq V] (W : V → Gate Qubit)
    (v : V) (l : List V) (hnot : v ∉ l) (ψ : Config V → ℂ) :
    applyGate1 v (W v) (applyGate1List W l ψ) = applyGate1List W l (applyGate1 v (W v) ψ) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at hnot
    simp only [applyGate1List]
    rw [applyGate1_comm hnot.1, ih hnot.2]

private theorem applyGate1List_perm {V : Type} [DecidableEq V] (W : V → Gate Qubit)
    {l₁ l₂ : List V} (hperm : l₁.Perm l₂) (ψ : Config V → ℂ) :
    applyGate1List W l₁ ψ = applyGate1List W l₂ ψ := by
  induction hperm generalizing ψ with
  | nil => rfl
  | cons x _ ih => simp only [applyGate1List]; rw [ih]
  | swap x y l =>
    simp only [applyGate1List]
    by_cases hxy : x = y
    · subst hxy; rfl
    · exact applyGate1_comm (Ne.symm hxy) (W y) (W x) _
  | trans _ _ ih1 ih2 => exact (ih1 ψ).trans (ih2 ψ)

private theorem applyGate1_layer_step {L d : ℕ} (t : Fin d) (u : CircuitSpace L d)
    (W : Site L → Gate Qubit)
    (l : List (Site L × Site L)) (hsub : ∀ e ∈ l, e ∈ matchingSet L (layerPhase t.1))
    (hnd : l.Nodup)
    (S : Finset (Site L)) (hS_after : ∀ v ∈ S, ∀ e (he : e ∈ l), (e.1 = v ∨ e.2 = v) →
      isLastAt (⟨t, ⟨e, hsub e he⟩⟩ : GatePos L d) v = true)
    (hS_before : ∀ e (he : e ∈ l),
      (isLastAt (⟨t, ⟨e, hsub e he⟩⟩ : GatePos L d) e.1 = true → e.1 ∈ S) ∧
      (isLastAt (⟨t, ⟨e, hsub e he⟩⟩ : GatePos L d) e.2 = true → e.2 ∈ S)) :
    ∀ (sv : List (Site L)), sv.Nodup → (∀ v, v ∈ sv ↔ v ∈ S) →
    ∀ (sv' : List (Site L)), sv'.Nodup →
      (∀ v, v ∈ sv' ↔ v ∈ S ∧ ∀ e ∈ l, e.1 ≠ v ∧ e.2 ≠ v) →
    ∀ ψ,
      applyGate1List W sv
        (applyGateList (l.attach.map fun ⟨e, he⟩ => (e, u ⟨t, ⟨e, hsub e he⟩⟩)) ψ) =
      applyGateList (l.attach.map fun ⟨e, he⟩ =>
        (e, absorbRotation W ⟨t, ⟨e, hsub e he⟩⟩ * u ⟨t, ⟨e, hsub e he⟩⟩))
        (applyGate1List W sv' ψ) := by
  -- Induction on `l`!
  induction l generalizing S with
  | nil =>
    intro sv hnd1 h1 sv' hnd2 h2 ψ
    simp only [List.attach_nil, List.map_nil, applyGateList]
    have hperm : sv.Perm sv' := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun v => by
      rw [h1, h2]; simp
    exact applyGate1List_perm W hperm ψ
  | cons e tl ih =>
    intro sv hnd1 h1 sv' hnd2 h2 ψ
    rw [List.nodup_cons] at hnd
    obtain ⟨he_not_tl, hnd_tl⟩ := hnd
    have he_mem : e ∈ matchingSet L (layerPhase t.1) := hsub e (List.mem_cons_self)
    have he_prop : e.1 ≠ e.2 := (matchingSet_proper _ he_mem).1
    have hdisj_tl : ∀ e' ∈ tl, e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2 :=
      fun e' he' => matchingSet_disjoint _ he_mem (hsub e' (List.mem_cons_of_mem e he'))
        (fun h => he_not_tl (h ▸ he'))
    -- Define `S₁ = S \ {e.1, e.2}` (removing `e.1` iff `isLastAt` and `e.2` iff `isLastAt`).
    let g0 : GatePos L d := ⟨t, ⟨e, he_mem⟩⟩
    let S₁ : Finset (Site L) := (S.erase e.1).erase e.2
    let W1 : Gate Qubit := if isLastAt g0 e.1 then W e.1 else 1
    let W2 : Gate Qubit := if isLastAt g0 e.2 then W e.2 else 1
    -- Decompose `applyGate1List W sv` into `applyGate1List W sv₁` followed by `W1` on `e.1` and `W2` on `e.2`!
    have hsv_eq : ∀ φ,
        applyGate1List W sv φ =
          applyGate1List W S₁.toList (applyGate1 e.1 W1 (applyGate1 e.2 W2 φ)) := by
      intro φ
      -- Build the explicit list for `S` by prepending `e.1` (if in `S`) and `e.2` (if in `S`) to `S₁.toList`!
      have he1_iff : e.1 ∈ S ↔ isLastAt g0 e.1 = true :=
        ⟨fun h => hS_after e.1 h e (List.mem_cons_self) (Or.inl rfl),
         fun h => (hS_before e (List.mem_cons_self)).1 h⟩
      have he2_iff : e.2 ∈ S ↔ isLastAt g0 e.2 = true :=
        ⟨fun h => hS_after e.2 h e (List.mem_cons_self) (Or.inr rfl),
         fun h => (hS_before e (List.mem_cons_self)).2 h⟩
      let l_pre : List (Site L) :=
        S₁.toList ++ (if isLastAt g0 e.1 then [e.1] else []) ++ (if isLastAt g0 e.2 then [e.2] else [])
      have hnd_pre : l_pre.Nodup := by
        have h1' : S₁.toList.Nodup := Finset.nodup_toList S₁
        have he1_n : e.1 ∉ S₁.toList := by simp [S₁]
        have he2_n : e.2 ∉ S₁.toList := by simp [S₁]
        dsimp only [l_pre]
        cases isLastAt g0 e.1 <;> cases isLastAt g0 e.2 <;>
          simp [List.nodup_append, h1', he1_n, he2_n, he_prop, he_prop.symm]
      have hmem_pre : ∀ v, v ∈ sv ↔ v ∈ l_pre := by
        intro v; rw [h1]
        dsimp only [l_pre]
        by_cases h1b : isLastAt g0 e.1 = true <;> by_cases h2b : isLastAt g0 e.2 = true <;>
          simp only [h1b, h2b, ↓reduceIte, Bool.false_eq_true, List.mem_append, List.mem_singleton,
            List.not_mem_nil, or_false, Finset.mem_toList, S₁, mem_erase]
        · constructor
          · intro hv
            by_cases hv2 : v = e.2
            · exact Or.inr hv2
            · by_cases hv1 : v = e.1
              · exact Or.inl (Or.inr hv1)
              · exact Or.inl (Or.inl ⟨hv2, hv1, hv⟩)
          · rintro ((⟨_, _, hv⟩ | rfl) | rfl)
            · exact hv
            · exact he1_iff.mpr h1b
            · exact he2_iff.mpr h2b
        · constructor
          · intro hv
            by_cases hv1 : v = e.1
            · exact Or.inr hv1
            · have hv2 : v ≠ e.2 := fun h => by
                have := he2_iff.mp (h ▸ hv); simp [h2b] at this
              exact Or.inl ⟨hv2, hv1, hv⟩
          · rintro (⟨_, _, hv⟩ | rfl)
            · exact hv
            · exact he1_iff.mpr h1b
        · constructor
          · intro hv
            by_cases hv2 : v = e.2
            · exact Or.inr hv2
            · have hv1 : v ≠ e.1 := fun h => by
                have := he1_iff.mp (h ▸ hv); simp [h1b] at this
              exact Or.inl ⟨hv2, hv1, hv⟩
          · rintro (⟨_, _, hv⟩ | rfl)
            · exact hv
            · exact he2_iff.mpr h2b
        · constructor
          · intro hv
            have hv1 : v ≠ e.1 := fun h => by
              have := he1_iff.mp (h ▸ hv); simp [h1b] at this
            have hv2 : v ≠ e.2 := fun h => by
              have := he2_iff.mp (h ▸ hv); simp [h2b] at this
            exact ⟨hv2, hv1, hv⟩
          · rintro ⟨_, _, hv⟩; exact hv
      have hperm : sv.Perm l_pre := (List.perm_ext_iff_of_nodup hnd1 hnd_pre).mpr hmem_pre
      rw [applyGate1List_perm W hperm φ]
      have happend : ∀ l₁ l₂ (ψ₀ : Config (Site L) → ℂ),
          applyGate1List W (l₁ ++ l₂) ψ₀ = applyGate1List W l₁ (applyGate1List W l₂ ψ₀) := by
        intro l₁ l₂ ψ₀
        induction l₁ with
        | nil => rfl
        | cons a t iha => simp only [List.cons_append, applyGate1List, iha]
      dsimp only [l_pre, W1, W2]
      rw [happend, happend]
      cases isLastAt g0 e.1 <;> cases isLastAt g0 e.2 <;>
        simp [applyGate1List, applyGate1_one]
    -- Commute `W1` on `e.1` and `W2` on `e.2` past `tl`, then absorb into `e`!
    have hcomm_tl : ∀ (v : Site L) (Wv : Gate Qubit),
        (∀ e' ∈ tl, e'.1 ≠ v ∧ e'.2 ≠ v) →
        ∀ φ, applyGate1 v Wv
          (applyGateList (tl.attach.map fun ⟨e', he'⟩ => (e', u ⟨t, ⟨e', hsub e' (List.mem_cons_of_mem e he')⟩⟩)) φ) =
          applyGateList (tl.attach.map fun ⟨e', he'⟩ => (e', u ⟨t, ⟨e', hsub e' (List.mem_cons_of_mem e he')⟩⟩))
            (applyGate1 v Wv φ) := by
      intro v Wv hnv φ
      suffices h : ∀ (l0 : List ((Site L × Site L) × Gate EdgeSpace)),
          (∀ p ∈ l0, p.1.1 ≠ v ∧ p.1.2 ≠ v) →
          ∀ φ₀, applyGate1 v Wv (applyGateList l0 φ₀) = applyGateList l0 (applyGate1 v Wv φ₀) by
        apply h
        intro p hp
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
        obtain ⟨e', he', rfl⟩ := hp
        exact hnv e' he'
      intro l0
      induction l0 with
      | nil => intro _ _; rfl
      | cons hd t0 iht =>
        intro hn0 φ₀
        simp only [applyGateList]
        rw [iht (fun p hp => hn0 p (List.mem_cons_of_mem hd hp)),
          applyGate1_comm_gate2 (hn0 hd (List.mem_cons_self)).1.symm
            (hn0 hd (List.mem_cons_self)).2.symm]
    simp only [List.attach_cons, List.map_cons, List.map_map, applyGateList]
    -- Rewrite LHS with `hsv_eq`, commute `W1, W2` past `tl`, absorb into `e`, then apply `ih`!
    have hmap_eq :
        (List.map ((fun x : {x // x ∈ e :: tl} => (x.1, u ⟨t, ⟨x.1, hsub x.1 x.2⟩⟩)) ∘
          fun x : {x // x ∈ tl} => ⟨x.1, List.mem_cons_of_mem e x.2⟩) tl.attach) =
        tl.attach.map fun ⟨e', he'⟩ => (e', u ⟨t, ⟨e', hsub e' (List.mem_cons_of_mem e he')⟩⟩) := by
      rfl
    have hmap_eq2 :
        (List.map ((fun x : {x // x ∈ e :: tl} =>
            (x.1, absorbRotation W ⟨t, ⟨x.1, hsub x.1 x.2⟩⟩ * u ⟨t, ⟨x.1, hsub x.1 x.2⟩⟩)) ∘
          fun x : {x // x ∈ tl} => ⟨x.1, List.mem_cons_of_mem e x.2⟩) tl.attach) =
        tl.attach.map fun ⟨e', he'⟩ =>
          (e', absorbRotation W ⟨t, ⟨e', hsub e' (List.mem_cons_of_mem e he')⟩⟩ *
            u ⟨t, ⟨e', hsub e' (List.mem_cons_of_mem e he')⟩⟩) := by
      rfl
    rw [hmap_eq, hmap_eq2, hsv_eq,
      hcomm_tl e.2 W2 (fun e' he' => ⟨(hdisj_tl e' he').2.2.1.symm, (hdisj_tl e' he').2.2.2.symm⟩),
      hcomm_tl e.1 W1 (fun e' he' => ⟨(hdisj_tl e' he').1.symm, (hdisj_tl e' he').2.1.symm⟩),
      applyGate1_absorb_gate2 he_prop W1 W2]
    -- Apply `ih` to `S₁`, `tl`, `S₁.toList`, `sv'`, and `applyGate2 e (tensorGate W1 W2 * u g0) ψ`!
    have hih := ih (fun e' he' => hsub e' (List.mem_cons_of_mem e he')) hnd_tl S₁
      (fun v hv e' he' htouch => hS_after v (mem_erase.mp (mem_erase.mp hv).2).2 e'
        (List.mem_cons_of_mem e he') htouch)
      (fun e' he' => ⟨fun hl => mem_erase.mpr ⟨(hdisj_tl e' he').2.2.1.symm,
          mem_erase.mpr ⟨(hdisj_tl e' he').1.symm,
            (hS_before e' (List.mem_cons_of_mem e he')).1 hl⟩⟩,
        fun hl => mem_erase.mpr ⟨(hdisj_tl e' he').2.2.2.symm,
          mem_erase.mpr ⟨(hdisj_tl e' he').2.1.symm,
            (hS_before e' (List.mem_cons_of_mem e he')).2 hl⟩⟩⟩)
      S₁.toList (Finset.nodup_toList S₁) (fun v => Finset.mem_toList)
      sv' hnd2 (fun v => by
        rw [h2]
        simp only [S₁, mem_erase, List.mem_cons, forall_eq_or_imp]
        tauto)
      (applyGate2 e (tensorGate W1 W2 * u g0) ψ)
    rw [hih]
    -- Finally commute `applyGate1List W sv'` past `applyGate2 e (...)`!
    have hcomm_sv' : ∀ (l0 : List (Site L)),
        (∀ v ∈ l0, e.1 ≠ v ∧ e.2 ≠ v) →
        ∀ U0 φ, applyGate1List W l0 (applyGate2 e U0 φ) = applyGate2 e U0 (applyGate1List W l0 φ) := by
      intro l0
      induction l0 with
      | nil => intro _ _ _; rfl
      | cons v vt ihv =>
        intro hn U0 φ
        simp only [applyGate1List]
        rw [ihv (fun w hw => hn w (List.mem_cons_of_mem v hw)),
          applyGate1_comm_gate2 (hn v (List.mem_cons_self)).1.symm
            (hn v (List.mem_cons_self)).2.symm]
    rw [hcomm_sv' sv' (fun v hv => ((h2 v).mp hv).2 e (List.mem_cons_self)) _ ψ]
    rfl

/-- Main output-rotation absorption theorem: for `2 ≤ L` and `4 ≤ d`, applying any product of
single-qubit unitaries `W : Site L → Gate Qubit` to the output state `circuitState u` is
identical to left-multiplying each gate slot `g` by `absorbRotation W g`. -/
theorem circuitState_absorb_rotations {L d : ℕ} (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (u : CircuitSpace L d) :
    (fun x : Config (Site L) =>
      ∑ y : Config (Site L), (∏ v : Site L, (W v).val (x v) (y v)) * circuitState u y) =
    circuitState (fun g => absorbRotation W g * u g) := by
  -- Induction on layer `k`: after layer `k`, the pending rotations are those sites with `lastLayer v < k`!
  let pending : ℕ → Finset (Site L) := fun k => univ.filter fun v => lastLayer (L := L) (d := d) v < k
  have hstep : ∀ k (hk : k ≤ d),
      applyGate1List W (pending k).toList (circuitStateUpTo u k hk) =
        circuitStateUpTo (fun g => absorbRotation W g * u g) k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : pending 0 = ∅ := by ext v; simp [pending]
      rw [hemp, Finset.toList_empty]; rfl
    | succ k ih =>
      intro hk
      unfold circuitStateUpTo applyLayer layerGates
      let t : Fin d := ⟨k, hk⟩
      let l := matchingList L (layerPhase k)
      have hsub : ∀ e ∈ l, e ∈ matchingSet L (layerPhase t.1) :=
        fun e he => (mem_matchingList_iff _ _).mp he
      have hnd : l.Nodup := matchingList_nodup L (layerPhase k)
      have hS_after : ∀ v ∈ pending (k + 1), ∀ e (he : e ∈ l), (e.1 = v ∨ e.2 = v) →
          isLastAt (⟨t, ⟨e, hsub e he⟩⟩ : GatePos L d) v = true := by
        intro v hv e he htouch
        simp only [pending, mem_filter, mem_univ, true_and] at hv
        let g : GatePos L d := ⟨t, ⟨e, hsub e he⟩⟩
        have hle : g.1.1 ≤ lastLayer (L := L) (d := d) v := by
          unfold lastLayer
          exact Finset.le_sup (f := fun g' : GatePos L d => g'.1.1)
            (mem_filter.mpr ⟨mem_univ g, htouch⟩)
        have heq : t.1 = lastLayer (L := L) (d := d) v := by dsimp [g, t] at hle ⊢; omega
        simp [isLastAt, touchesGate, htouch, heq]
      have hS_before : ∀ e (he : e ∈ l),
          (isLastAt (⟨t, ⟨e, hsub e he⟩⟩ : GatePos L d) e.1 = true → e.1 ∈ pending (k + 1)) ∧
          (isLastAt (⟨t, ⟨e, hsub e he⟩⟩ : GatePos L d) e.2 = true → e.2 ∈ pending (k + 1)) := by
        intro e he
        constructor <;> intro h <;>
          simp only [isLastAt, decide_eq_true_eq] at h <;>
          simp only [pending, mem_filter, mem_univ, true_and] <;>
          (have := h.2; dsimp [t] at this; omega)
      have hnext_iff : ∀ v : Site L,
          v ∈ (pending k).toList ↔ v ∈ pending (k + 1) ∧ ∀ e ∈ l, e.1 ≠ v ∧ e.2 ≠ v := by
        intro v
        simp only [Finset.mem_toList, pending, mem_filter, mem_univ, true_and]
        constructor
        · intro hlt
          refine ⟨by omega, fun e he => ?_⟩
          constructor <;> intro heq
          · let g : GatePos L d := ⟨t, ⟨e, hsub e he⟩⟩
            have hle : g.1.1 ≤ lastLayer (L := L) (d := d) v :=
              Finset.le_sup (f := fun g' : GatePos L d => g'.1.1)
                (mem_filter.mpr ⟨mem_univ g, Or.inl heq⟩)
            dsimp [g, t] at hle; omega
          · let g : GatePos L d := ⟨t, ⟨e, hsub e he⟩⟩
            have hle : g.1.1 ≤ lastLayer (L := L) (d := d) v :=
              Finset.le_sup (f := fun g' : GatePos L d => g'.1.1)
                (mem_filter.mpr ⟨mem_univ g, Or.inr heq⟩)
            dsimp [g, t] at hle; omega
        · rintro ⟨hlt, hno⟩
          by_contra hlt'
          have hge : k ≤ lastLayer (L := L) (d := d) v := not_lt.mp hlt'
          have heq : lastLayer (L := L) (d := d) v = k := by omega
          -- Since `v` is touched by some gate, `lastLayer v` is attained by some gate `g` at layer `k`!
          obtain ⟨g0, hg0⟩ := exists_touching_gate hL hd v
          have hne : ((univ : Finset (GatePos L d)).filter (fun g => touchesGate g v)).Nonempty :=
            ⟨g0, mem_filter.mpr ⟨mem_univ g0, hg0⟩⟩
          obtain ⟨g, hg_mem, hg_max⟩ := Finset.exists_mem_eq_sup _ hne (fun g : GatePos L d => g.1.1)
          have hgt : g.1.1 = k := by rw [← heq]; exact hg_max.symm
          have htouch := (mem_filter.mp hg_mem).2
          have he_in_l : g.2.1 ∈ l := by
            rw [mem_matchingList_iff]
            have hph : layerPhase g.1.1 = layerPhase k := by rw [hgt]
            exact hph ▸ g.2.2
          rcases htouch with h1 | h2
          · exact (hno g.2.1 he_in_l).1 h1
          · exact (hno g.2.1 he_in_l).2 h2
      have hlayer := applyGate1_layer_step t u W l hsub hnd (pending (k + 1)) hS_after hS_before
        (pending (k + 1)).toList (Finset.nodup_toList _) (fun _ => Finset.mem_toList)
        (pending k).toList (Finset.nodup_toList _) hnext_iff
        (circuitStateUpTo u k (Nat.le_of_succ_le hk))
      rw [hlayer, ih (Nat.le_of_succ_le hk)]
  have hfull : pending d = univ := by
    ext v; simp only [pending, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨g0, hg0⟩ := exists_touching_gate hL hd v
    have hne : ((univ : Finset (GatePos L d)).filter (fun g => touchesGate g v)).Nonempty :=
      ⟨g0, mem_filter.mpr ⟨mem_univ g0, hg0⟩⟩
    obtain ⟨g, _, hg_max⟩ := Finset.exists_mem_eq_sup _ hne (fun g : GatePos L d => g.1.1)
    change lastLayer (L := L) (d := d) v < d
    unfold lastLayer
    rw [hg_max]
    exact g.1.2
  ext x
  have h1 := applyGate1List_eq_prodUnit W (pending d).toList (Finset.nodup_toList _)
    (fun v => by rw [Finset.mem_toList, hfull]; exact mem_univ v) (circuitState u) x
  rw [← h1]
  exact congrFun (hstep d le_rfl) x

theorem circuitMeasure_absorb_rotations {L d : ℕ} (W : Site L → Gate Qubit) :
    MeasurePreserving (fun u : CircuitSpace L d => fun g => absorbRotation W g * u g)
      (circuitMeasure L d) (circuitMeasure L d) := by
  unfold circuitMeasure
  exact measurePreserving_pi _ _ fun g =>
    measurePreserving_mul_left (haarGate EdgeSpace) (absorbRotation W g)

end
end FinalLayer.Repaired
