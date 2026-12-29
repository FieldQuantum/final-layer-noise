import Unconditional.GridCircuit
import FinalLayer.JointPair

/-! Backward lightcones in the 2D 4-matching circuit, Heisenberg-picture
operator support propagation, disjoint-cone gate cancellation, and `LocalMoments`
factorization of Walsh coefficients across separated block sets. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real Matrix
open scoped ComplexConjugate
noncomputable section

/-! ### 1. Operator support and Heisenberg conjugation by 2-qubit gates -/

section OpSupport

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Operator `O : Mat (Config V)` acts as the identity outside `A : Finset V`:
it vanishes unless `x` and `y` agree outside `A`, and its entry depends only on
`x|_A, y|_A` (actually for `⟨0|O₁ O₂|0⟩ = ⟨0|O₁|0⟩⟨0|O₂|0⟩`, diagonal preservation
plus off-diagonal vanishing outside `A` already suffices; we record the full
tensor-with-identity condition so disjoint gates also cancel!). -/
def SupportedOn (A : Finset V) (O : Mat (Config V)) : Prop :=
  (∀ x y : Config V, (∃ v, v ∉ A ∧ x v ≠ y v) → O x y = 0) ∧
  (∀ x₁ x₂ y₁ y₂ : Config V,
    (∀ v ∈ A, x₁ v = x₂ v ∧ y₁ v = y₂ v) →
    (∀ v, v ∉ A → x₁ v = y₁ v ∧ x₂ v = y₂ v) →
    O x₁ y₁ = O x₂ y₂)

/-- Matrix representation of a 2-qubit gate `U` on edge `e` (assuming `e.1 ≠ e.2`). -/
def gate2Mat (e : V × V) (U : Gate EdgeSpace) : Mat (Config V) :=
  Matrix.of fun x y =>
    if ∀ v : V, v ≠ e.1 → v ≠ e.2 → x v = y v then
      U.val (x e.1, x e.2) (y e.1, y e.2)
    else 0

theorem gate2Mat_mulVec (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace)
    (ψ : Config V → ℂ) (x : Config V) :
    (gate2Mat e U *ᵥ ψ) x = applyGate2 e U ψ x := by
  unfold Matrix.mulVec dotProduct gate2Mat applyGate2
  simp only [Matrix.of_apply, ite_mul, zero_mul]
  let T : Finset (Config V) := univ.filter fun y => ∀ v : V, v ≠ e.1 → v ≠ e.2 → x v = y v
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => (y e.1, y e.2))
    (fun _ _ => mem_univ _)
    (fun y₁ hy₁ y₂ hy₂ heq => ?_)
    (fun ab _ => ⟨setPair x e ab, mem_filter.mpr ⟨mem_univ _, fun v h1 h2 => by
      simp [setPair, h1, h2]⟩, by simp [setPair, he.symm]⟩)
    (fun y hy => ?_)
  · funext v
    by_cases h1 : v = e.1
    · subst h1; exact congrArg Prod.fst heq
    · by_cases h2 : v = e.2
      · subst h2; exact congrArg Prod.snd heq
      · exact ((mem_filter.mp hy₁).2 v h1 h2).symm.trans ((mem_filter.mp hy₂).2 v h1 h2)
  · congr 1; congr 1; funext v
    by_cases h1 : v = e.1
    · subst h1; simp [setPair]
    · by_cases h2 : v = e.2
      · subst h2; simp [setPair, h1]
      · simp [setPair, h1, h2, (mem_filter.mp hy).2 v h1 h2]

theorem gate2Mat_star_mul (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace) :
    star (gate2Mat e U) * gate2Mat e U = 1 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [gate2Mat, Matrix.star_apply, Matrix.of_apply, apply_ite star, star_zero]
  by_cases hxz : ∀ v : V, v ≠ e.1 → v ≠ e.2 → x v = z v
  · have hterm : ∀ y : Config V,
        (if ∀ v, v ≠ e.1 → v ≠ e.2 → y v = x v then star (U.val (y e.1, y e.2) (x e.1, x e.2)) else 0) *
        (if ∀ v, v ≠ e.1 → v ≠ e.2 → y v = z v then U.val (y e.1, y e.2) (z e.1, z e.2) else 0) =
        if ∀ v, v ≠ e.1 → v ≠ e.2 → x v = y v then
          star (U.val (y e.1, y e.2) (x e.1, x e.2)) * U.val (y e.1, y e.2) (z e.1, z e.2)
        else 0 := by
      intro y
      by_cases hy : ∀ v, v ≠ e.1 → v ≠ e.2 → x v = y v
      · have h1 : ∀ v, v ≠ e.1 → v ≠ e.2 → y v = x v := fun v a b => (hy v a b).symm
        have h2 : ∀ v, v ≠ e.1 → v ≠ e.2 → y v = z v := fun v a b => (hy v a b).symm.trans (hxz v a b)
        rw [if_pos h1, if_pos h2, if_pos hy]
      · have h1 : ¬ ∀ v, v ≠ e.1 → v ≠ e.2 → y v = x v := fun h => hy (fun v a b => (h v a b).symm)
        rw [if_neg h1, zero_mul, if_neg hy]
    simp_rw [hterm, ← Finset.sum_filter]
    have hbij :
        (∑ y ∈ univ.filter (fun y : Config V => ∀ v, v ≠ e.1 → v ≠ e.2 → x v = y v),
          star (U.val (y e.1, y e.2) (x e.1, x e.2)) * U.val (y e.1, y e.2) (z e.1, z e.2)) =
        ∑ ab : EdgeSpace, star (U.val ab (x e.1, x e.2)) * U.val ab (z e.1, z e.2) := by
      refine Finset.sum_bij (fun y _ => (y e.1, y e.2)) (fun _ _ => mem_univ _)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          funext v
          by_cases h1 : v = e.1
          · subst h1; exact congrArg Prod.fst heq
          · by_cases h2 : v = e.2
            · subst h2; exact congrArg Prod.snd heq
            · exact ((mem_filter.mp hy₁).2 v h1 h2).symm.trans ((mem_filter.mp hy₂).2 v h1 h2))
        (fun ab _ => ⟨setPair x e ab, mem_filter.mpr ⟨mem_univ _, fun v h1 h2 => by
          simp [setPair, h1, h2]⟩, by simp [setPair, he.symm]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hu : (∑ ab : EdgeSpace, star (U.val ab (x e.1, x e.2)) * U.val ab (z e.1, z e.2)) =
        (star U.val * U.val) (x e.1, x e.2) (z e.1, z e.2) := by
      rw [Matrix.mul_apply]; apply sum_congr rfl; intro ab _; simp [Matrix.star_apply]
    rw [hu, U.2.1, Matrix.one_apply]
    have hiff : (x e.1, x e.2) = (z e.1, z e.2) ↔ x = z := by
      constructor
      · intro hp; funext v
        by_cases h1 : v = e.1
        · subst h1; exact congrArg Prod.fst hp
        · by_cases h2 : v = e.2
          · subst h2; exact congrArg Prod.snd hp
          · exact hxz v h1 h2
      · intro h; subst h; rfl
    simp [hiff]
  · have hne : x ≠ z := fun h => hxz (fun v _ _ => h ▸ rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero; intro y _
    by_cases h1 : ∀ v, v ≠ e.1 → v ≠ e.2 → y v = x v
    · have h2 : ¬ ∀ v, v ≠ e.1 → v ≠ e.2 → y v = z v := fun h =>
        hxz (fun v a b => (h1 v a b).symm.trans (h v a b))
      simp [h1, h2]
    · simp [h1]

theorem gate2Mat_mul_star (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace) :
    gate2Mat e U * star (gate2Mat e U) = 1 := by
  have hstar : star (gate2Mat e U) = gate2Mat e U⁻¹ := by
    ext x y
    simp only [gate2Mat, Matrix.star_apply, Matrix.of_apply, apply_ite star, star_zero]
    have hiff : (∀ v, v ≠ e.1 → v ≠ e.2 → y v = x v) ↔ (∀ v, v ≠ e.1 → v ≠ e.2 → x v = y v) :=
      ⟨fun h v a b => (h v a b).symm, fun h v a b => (h v a b).symm⟩
    simp only [hiff]
    split_ifs <;> rfl
  have h := gate2Mat_star_mul e he U⁻¹
  rw [← hstar, star_star] at h
  exact h

/-- Heisenberg conjugation of an operator by a 2-qubit gate `U` on edge `e`. -/
def conjGate2 (e : V × V) (U : Gate EdgeSpace) (O : Mat (Config V)) : Mat (Config V) :=
  star (gate2Mat e U) * O * gate2Mat e U

/-- Expectation value `⟨ψ | O | ψ⟩`. -/
def opExpect (ψ : Config V → ℂ) (O : Mat (Config V)) : ℂ :=
  dotProduct (star ψ) (O *ᵥ ψ)

theorem opExpect_applyGate2 (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace)
    (ψ : Config V → ℂ) (O : Mat (Config V)) :
    opExpect (applyGate2 e U ψ) O = opExpect ψ (conjGate2 e U O) := by
  have hmv : applyGate2 e U ψ = gate2Mat e U *ᵥ ψ := funext (fun x => (gate2Mat_mulVec e he U ψ x).symm)
  rw [hmv]
  unfold opExpect conjGate2
  calc dotProduct (star (gate2Mat e U *ᵥ ψ)) (O *ᵥ (gate2Mat e U *ᵥ ψ))
      = dotProduct (star ψ ᵥ* (gate2Mat e U)ᴴ) (O *ᵥ (gate2Mat e U *ᵥ ψ)) := by
          rw [Matrix.star_mulVec]
    _ = dotProduct (star ψ) ((gate2Mat e U)ᴴ *ᵥ (O *ᵥ (gate2Mat e U *ᵥ ψ))) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct (star ψ) ((star (gate2Mat e U) * O * gate2Mat e U) *ᵥ ψ) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.star_eq_conjTranspose]

theorem conjGate2_mul (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace)
    (O₁ O₂ : Mat (Config V)) :
    conjGate2 e U (O₁ * O₂) = conjGate2 e U O₁ * conjGate2 e U O₂ := by
  unfold conjGate2
  calc star (gate2Mat e U) * (O₁ * O₂) * gate2Mat e U
      = star (gate2Mat e U) * O₁ * (gate2Mat e U * star (gate2Mat e U)) * O₂ * gate2Mat e U := by
          rw [gate2Mat_mul_star e he U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (star (gate2Mat e U) * O₁ * gate2Mat e U) * (star (gate2Mat e U) * O₂ * gate2Mat e U) := by
          simp only [Matrix.mul_assoc]

private theorem conjGate2_entry (e : V × V) (he : e.1 ≠ e.2) (U : Gate EdgeSpace)
    (O : Mat (Config V)) (x y : Config V) :
    conjGate2 e U O x y =
      ∑ ab : EdgeSpace, ∑ cd : EdgeSpace,
        star (U.val ab (x e.1, x e.2)) * O (setPair x e ab) (setPair y e cd) *
          U.val cd (y e.1, y e.2) := by
  unfold conjGate2
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [gate2Mat, Matrix.star_apply, Matrix.of_apply, apply_ite star, star_zero]
  have h1 : ∀ a : Config V,
      (∑ b : Config V,
        (if ∀ v, v ≠ e.1 → v ≠ e.2 → a v = x v then star (U.val (a e.1, a e.2) (x e.1, x e.2)) else 0) *
          O a b *
        (if ∀ v, v ≠ e.1 → v ≠ e.2 → b v = y v then U.val (b e.1, b e.2) (y e.1, y e.2) else 0)) =
      if ∀ v, v ≠ e.1 → v ≠ e.2 → a v = x v then
        ∑ b ∈ univ.filter (fun b : Config V => ∀ v, v ≠ e.1 → v ≠ e.2 → b v = y v),
          star (U.val (a e.1, a e.2) (x e.1, x e.2)) * O a b * U.val (b e.1, b e.2) (y e.1, y e.2)
      else 0 := by
    intro a
    by_cases ha : ∀ v, v ≠ e.1 → v ≠ e.2 → a v = x v
    · rw [if_pos ha]
      simp only [if_pos ha, mul_ite, mul_zero, ← Finset.sum_filter]
    · simp only [if_neg ha, zero_mul, sum_const_zero]
  simp_rw [h1, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => (a e.1, a e.2)) (fun _ _ => mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ heq => by
      funext v
      by_cases h1' : v = e.1
      · subst h1'; exact congrArg Prod.fst heq
      · by_cases h2' : v = e.2
        · subst h2'; exact congrArg Prod.snd heq
        · exact ((mem_filter.mp ha₁).2 v h1' h2').trans ((mem_filter.mp ha₂).2 v h1' h2').symm)
    (fun ab _ => ⟨setPair x e ab, mem_filter.mpr ⟨mem_univ _, fun v h1' h2' => by
      simp [setPair, h1', h2']⟩, by simp [setPair, he.symm]⟩)
    (fun a ha => ?_)
  refine Finset.sum_bij (fun b _ => (b e.1, b e.2)) (fun _ _ => mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ heq => by
      funext v
      by_cases h1' : v = e.1
      · subst h1'; exact congrArg Prod.fst heq
      · by_cases h2' : v = e.2
        · subst h2'; exact congrArg Prod.snd heq
        · exact ((mem_filter.mp hb₁).2 v h1' h2').trans ((mem_filter.mp hb₂).2 v h1' h2').symm)
    (fun cd _ => ⟨setPair y e cd, mem_filter.mpr ⟨mem_univ _, fun v h1' h2' => by
      simp [setPair, h1', h2']⟩, by simp [setPair, he.symm]⟩)
    (fun b hb => ?_)
  have ha_eq : a = setPair x e (a e.1, a e.2) := by
    funext v
    by_cases h1' : v = e.1
    · subst h1'; simp [setPair]
    · by_cases h2' : v = e.2
      · subst h2'; simp [setPair, h1']
      · simp [setPair, h1', h2', (mem_filter.mp ha).2 v h1' h2']
  have hb_eq : b = setPair y e (b e.1, b e.2) := by
    funext v
    by_cases h1' : v = e.1
    · subst h1'; simp [setPair]
    · by_cases h2' : v = e.2
      · subst h2'; simp [setPair, h1']
      · simp [setPair, h1', h2', (mem_filter.mp hb).2 v h1' h2']
  rw [← ha_eq, ← hb_eq]

/-- A 2-qubit gate disjoint from the support of `O` leaves `O` completely unchanged. -/
theorem conjGate2_disjoint {A : Finset V} {O : Mat (Config V)} (hO : SupportedOn A O)
    {e : V × V} (he : e.1 ≠ e.2) (h1 : e.1 ∉ A) (h2 : e.2 ∉ A) (U : Gate EdgeSpace) :
    conjGate2 e U O = O := by
  ext x y
  rw [conjGate2_entry e he U O x y]
  by_cases hxy : ∀ v, v ∉ A → x v = y v
  · have hterm : ∀ ab cd : EdgeSpace,
        star (U.val ab (x e.1, x e.2)) * O (setPair x e ab) (setPair y e cd) *
          U.val cd (y e.1, y e.2) =
        if ab = cd then
          O x y * (star (U.val ab (x e.1, x e.2)) * U.val ab (y e.1, y e.2))
        else 0 := by
      intro ab cd
      by_cases hab : ab = cd
      · subst hab
        rw [if_pos rfl]
        have hOeq : O (setPair x e ab) (setPair y e ab) = O x y := by
          apply hO.2
          · intro v hv
            have hv1 : v ≠ e.1 := fun h => h1 (h ▸ hv)
            have hv2 : v ≠ e.2 := fun h => h2 (h ▸ hv)
            simp [setPair, hv1, hv2]
          · intro v hv
            constructor
            · by_cases hv1 : v = e.1
              · subst hv1; simp [setPair]
              · by_cases hv2 : v = e.2
                · subst hv2; simp [setPair, hv1]
                · simp [setPair, hv1, hv2, hxy v hv]
            · exact hxy v hv
        rw [hOeq]; ring
      · rw [if_neg hab]
        have hzero : O (setPair x e ab) (setPair y e cd) = 0 := by
          apply hO.1
          by_cases ha1 : ab.1 = cd.1
          · have ha2 : ab.2 ≠ cd.2 := fun h => hab (Prod.ext ha1 h)
            exact ⟨e.2, h2, by simp [setPair, he.symm, ha2]⟩
          · exact ⟨e.1, h1, by simp [setPair, ha1]⟩
        rw [hzero]; ring
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, ← Finset.mul_sum]
    have hu : (∑ ab : EdgeSpace, star (U.val ab (x e.1, x e.2)) * U.val ab (y e.1, y e.2)) =
        (star U.val * U.val) (x e.1, x e.2) (y e.1, y e.2) := by
      rw [Matrix.mul_apply]; apply sum_congr rfl; intro ab _; simp [Matrix.star_apply]
    rw [hu, U.2.1, Matrix.one_apply, if_pos (Prod.ext (hxy e.1 h1) (hxy e.2 h2)), mul_one]
  · push_neg at hxy
    obtain ⟨v, hvA, hvne⟩ := hxy
    rw [hO.1 x y ⟨v, hvA, hvne⟩]
    by_cases hve : v ≠ e.1 ∧ v ≠ e.2
    · apply Finset.sum_eq_zero; intro ab _
      apply Finset.sum_eq_zero; intro cd _
      have hz : O (setPair x e ab) (setPair y e cd) = 0 :=
        hO.1 _ _ ⟨v, hvA, by simp [setPair, hve.1, hve.2, hvne]⟩
      rw [hz]; ring
    · -- `v ∈ {e.1, e.2}`, so `(x e.1, x e.2) ≠ (y e.1, y e.2)` and if any `w ∉ A ∪ {e.1, e.2}` differs we get 0;
      -- otherwise `O (setPair x e ab) (setPair y e ab)` is constant (independent of `ab`)!
      by_cases hrest : ∀ w, w ∉ A → w ≠ e.1 → w ≠ e.2 → x w = y w
      · let y' : Config V := setPair y e (x e.1, x e.2)
        have hterm : ∀ ab cd : EdgeSpace,
            star (U.val ab (x e.1, x e.2)) * O (setPair x e ab) (setPair y e cd) *
              U.val cd (y e.1, y e.2) =
            if ab = cd then
              O x y' * (star (U.val ab (x e.1, x e.2)) * U.val ab (y e.1, y e.2))
            else 0 := by
          intro ab cd
          by_cases hab : ab = cd
          · subst hab
            rw [if_pos rfl]
            have hOeq : O (setPair x e ab) (setPair y e ab) = O x y' := by
              apply hO.2
              · intro w hw
                have hw1 : w ≠ e.1 := fun h => h1 (h ▸ hw)
                have hw2 : w ≠ e.2 := fun h => h2 (h ▸ hw)
                simp [setPair, y', hw1, hw2]
              · intro w hw
                by_cases hw1 : w = e.1
                · subst hw1; simp [setPair, y']
                · by_cases hw2 : w = e.2
                  · subst hw2; simp [setPair, y', hw1]
                  · simp [setPair, y', hw1, hw2, hrest w hw hw1 hw2]
            rw [hOeq]; ring
          · rw [if_neg hab]
            have hzero : O (setPair x e ab) (setPair y e cd) = 0 := by
              apply hO.1
              by_cases ha1 : ab.1 = cd.1
              · have ha2 : ab.2 ≠ cd.2 := fun h => hab (Prod.ext ha1 h)
                exact ⟨e.2, h2, by simp [setPair, he.symm, ha2]⟩
              · exact ⟨e.1, h1, by simp [setPair, ha1]⟩
            rw [hzero]; ring
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, ← Finset.mul_sum]
        have hu : (∑ ab : EdgeSpace, star (U.val ab (x e.1, x e.2)) * U.val ab (y e.1, y e.2)) =
            (star U.val * U.val) (x e.1, x e.2) (y e.1, y e.2) := by
          rw [Matrix.mul_apply]; apply sum_congr rfl; intro ab _; simp [Matrix.star_apply]
        have hpne : (x e.1, x e.2) ≠ (y e.1, y e.2) := by
          intro hp
          by_cases hv1 : v = e.1
          · subst hv1; exact hvne (congrArg Prod.fst hp)
          · have hv2 : v = e.2 := by tauto
            subst hv2; exact hvne (congrArg Prod.snd hp)
        rw [hu, U.2.1, Matrix.one_apply, if_neg hpne, mul_zero]
      · push_neg at hrest
        obtain ⟨w, hwA, hw1, hw2, hwne⟩ := hrest
        apply Finset.sum_eq_zero; intro ab _
        apply Finset.sum_eq_zero; intro cd _
        have hz : O (setPair x e ab) (setPair y e cd) = 0 :=
          hO.1 _ _ ⟨w, hwA, by simp [setPair, hw1, hw2, hwne]⟩
        rw [hz]; ring

/-- A 2-qubit gate grows the support of `O` by at most `{e.1, e.2}` (and not at all if disjoint). -/
theorem conjGate2_supportedOn {A B : Finset V} {O : Mat (Config V)} (hO : SupportedOn A O)
    {e : V × V} (he : e.1 ≠ e.2) (U : Gate EdgeSpace)
    (hAB : A ⊆ B) (heB : (e.1 ∈ A ∨ e.2 ∈ A) → e.1 ∈ B ∧ e.2 ∈ B) :
    SupportedOn B (conjGate2 e U O) := by
  by_cases htouch : e.1 ∈ A ∨ e.2 ∈ A
  · obtain ⟨h1B, h2B⟩ := heB htouch
    constructor
    · intro x y ⟨v, hvB, hvne⟩
      have hv1 : v ≠ e.1 := fun h => hvB (h ▸ h1B)
      have hv2 : v ≠ e.2 := fun h => hvB (h ▸ h2B)
      have hvA : v ∉ A := fun h => hvB (hAB h)
      rw [conjGate2_entry e he U O x y]
      apply Finset.sum_eq_zero; intro ab _
      apply Finset.sum_eq_zero; intro cd _
      have hz : O (setPair x e ab) (setPair y e cd) = 0 :=
        hO.1 _ _ ⟨v, hvA, by simp [setPair, hv1, hv2, hvne]⟩
      rw [hz]; ring
    · intro x₁ x₂ y₁ y₂ hEq hOut
      rw [conjGate2_entry e he U O x₁ y₁, conjGate2_entry e he U O x₂ y₂]
      rw [(hEq e.1 h1B).1, (hEq e.2 h2B).1, (hEq e.1 h1B).2, (hEq e.2 h2B).2]
      apply sum_congr rfl; intro ab _
      apply sum_congr rfl; intro cd _
      congr 1; congr 1
      by_cases h1ab : e.1 ∉ A ∧ ab.1 ≠ cd.1
      · rw [hO.1 _ _ ⟨e.1, h1ab.1, by simp [setPair, h1ab.2]⟩,
          hO.1 _ _ ⟨e.1, h1ab.1, by simp [setPair, h1ab.2]⟩]
      · by_cases h2ab : e.2 ∉ A ∧ ab.2 ≠ cd.2
        · rw [hO.1 _ _ ⟨e.2, h2ab.1, by simp [setPair, he.symm, h2ab.2]⟩,
            hO.1 _ _ ⟨e.2, h2ab.1, by simp [setPair, he.symm, h2ab.2]⟩]
        · by_cases hAout : ∀ v, v ∉ A → v ≠ e.1 → v ≠ e.2 → x₁ v = y₁ v
          · apply hO.2
            · intro v hvA
              by_cases hv1 : v = e.1
              · subst hv1; simp [setPair]
              · by_cases hv2 : v = e.2
                · subst hv2; simp [setPair, hv1]
                · simp [setPair, hv1, hv2, (hEq v (hAB hvA)).1, (hEq v (hAB hvA)).2]
            · intro v hvA
              by_cases hv1 : v = e.1
              · subst hv1
                have hab1 : ab.1 = cd.1 := Classical.byContradiction fun hne => h1ab ⟨hvA, hne⟩
                simp [setPair, hab1]
              · by_cases hv2 : v = e.2
                · subst hv2
                  have hab2 : ab.2 = cd.2 := Classical.byContradiction fun hne => h2ab ⟨hvA, hne⟩
                  simp [setPair, hv1, hab2]
                · have h1eq : x₁ v = y₁ v := hAout v hvA hv1 hv2
                  have h2eq : x₂ v = y₂ v := by
                    by_cases hvB : v ∈ B
                    · rw [← (hEq v hvB).1, ← (hEq v hvB).2, h1eq]
                    · exact (hOut v hvB).2
                  simp [setPair, hv1, hv2, h1eq, h2eq]
          · push_neg at hAout
            obtain ⟨v, hvA, hv1, hv2, hvne1⟩ := hAout
            have hvB : v ∈ B := Classical.byContradiction fun h => hvne1 (hOut v h).1
            have hvne2 : x₂ v ≠ y₂ v := by rwa [← (hEq v hvB).1, ← (hEq v hvB).2]
            rw [hO.1 _ _ ⟨v, hvA, by simp [setPair, hv1, hv2, hvne1]⟩,
              hO.1 _ _ ⟨v, hvA, by simp [setPair, hv1, hv2, hvne2]⟩]
  · push_neg at htouch
    rw [conjGate2_disjoint hO he htouch.1 htouch.2 U]
    constructor
    · intro x y ⟨v, hvB, hvne⟩; exact hO.1 x y ⟨v, fun h => hvB (hAB h), hvne⟩
    · intro x₁ x₂ y₁ y₂ hEq hOut
      by_cases hAout : ∀ v, v ∉ A → x₁ v = y₁ v ∧ x₂ v = y₂ v
      · exact hO.2 x₁ x₂ y₁ y₂ (fun v hv => hEq v (hAB hv)) hAout
      · push_neg at hAout
        obtain ⟨v, hvA, hv⟩ := hAout
        have hvB : v ∈ B := Classical.byContradiction fun h => hv (hOut v h).1 (hOut v h).2
        have hv1 : x₁ v ≠ y₁ v := fun h1 =>
          hv h1 (by rw [← (hEq v hvB).1, ← (hEq v hvB).2]; exact h1)
        have hv2 : x₂ v ≠ y₂ v := by rwa [← (hEq v hvB).1, ← (hEq v hvB).2]
        rw [hO.1 x₁ y₁ ⟨v, hvA, hv1⟩, hO.1 x₂ y₂ ⟨v, hvA, hv2⟩]

/-- Diagonal Pauli-Z operator `Z_S`. -/
def zMat (S : Finset V) : Mat (Config V) :=
  Matrix.of fun x y =>
    if x = y then ((∏ v ∈ S, signBit (qubitToBit (x v)) : ℝ) : ℂ) else 0

theorem zMat_supportedOn (S : Finset V) : SupportedOn S (zMat S) := by
  constructor
  · intro x y ⟨v, _, hvne⟩
    have hne : x ≠ y := fun h => hvne (h ▸ rfl)
    simp [zMat, hne]
  · intro x₁ x₂ y₁ y₂ hEq hOut
    simp only [zMat, Matrix.of_apply]
    have hiff : x₁ = y₁ ↔ x₂ = y₂ := by
      constructor <;> intro h <;> funext v
      · by_cases hv : v ∈ S
        · rw [← (hEq v hv).1, ← (hEq v hv).2, h]
        · exact (hOut v hv).2
      · by_cases hv : v ∈ S
        · rw [(hEq v hv).1, (hEq v hv).2, h]
        · exact (hOut v hv).1
    by_cases h1 : x₁ = y₁
    · rw [if_pos h1, if_pos (hiff.mp h1)]
      congr 1; apply prod_congr rfl; intro v hv
      rw [(hEq v hv).1]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]

theorem zMat_union {S T : Finset V} (hd : Disjoint S T) :
    zMat (S ∪ T) = zMat S * zMat T := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [zMat, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy; simp [Finset.prod_union hd]
    · simp [hxy]
  · intro z _ hz; simp [hz.symm]
  · intro h; exact absurd (mem_univ _) h

/-- On the product state `|0^n⟩`, two operators with disjoint supports factorize! -/
theorem opExpect_zeroState_mul {A B : Finset V} {O₁ O₂ : Mat (Config V)}
    (h1 : SupportedOn A O₁) (h2 : SupportedOn B O₂) (hd : Disjoint A B) :
    opExpect (zeroState V) (O₁ * O₂) = opExpect (zeroState V) O₁ * opExpect (zeroState V) O₂ := by
  have heval : ∀ O : Mat (Config V), opExpect (zeroState V) O = O (fun _ => 0) (fun _ => 0) := by
    intro O
    unfold opExpect Matrix.mulVec dotProduct zeroState
    rw [Finset.sum_eq_single (fun _ : V => (0 : Qubit))]
    · simp only [Pi.star_apply, implies_true, ↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single (fun _ : V => (0 : Qubit))]
      · simp
      · intro y _ hy
        have hne : ¬ ∀ v : V, y v = 0 := fun h => hy (funext h)
        simp [hne]
      · intro h; exact absurd (mem_univ _) h
    · intro x _ hx
      have hne : ¬ ∀ v : V, x v = 0 := fun h => hx (funext h)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  rw [heval, heval, heval, Matrix.mul_apply, Finset.sum_eq_single (fun _ : V => (0 : Qubit))]
  · intro y _ hy
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := Finset.disjoint_left.mp hd hvA
      rw [h2.1 y _ ⟨v, hvB, hv⟩, mul_zero]
    · rw [h1.1 _ y ⟨v, hvA, hv.symm⟩, zero_mul]
  · intro h; exact absurd (mem_univ _) h

theorem walsh_born_eq_opExpect (ψ : Config V → ℂ) (S : Finset V) :
    walsh (fun b : V → Bool => ‖ψ (fun v => bitToQubit (b v))‖ ^ 2) S =
      (opExpect ψ (zMat S)).re := by
  unfold walsh opExpect Matrix.mulVec dotProduct zMat
  simp only [Matrix.of_apply, ite_mul, zero_mul, Pi.star_apply]
  have hrhs : ∀ x : Config V,
      star (ψ x) * ∑ y : Config V,
        (if x = y then ((∏ v ∈ S, signBit (qubitToBit (x v)) : ℝ) : ℂ) * ψ y else 0) =
      ((‖ψ x‖ ^ 2 * ∏ v ∈ S, signBit (qubitToBit (x v)) : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, ← mul_assoc, mul_comm (star (ψ x)), mul_assoc,
        RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_comm]
    · intro y _ hy; rw [if_neg hy.symm]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hrhs, Complex.re_sum, Complex.ofReal_re]
  let eB : (V → Bool) ≃ Config V := Equiv.piCongrRight fun _ => bitQubitEquiv
  rw [← eB.sum_comp]
  apply sum_congr rfl; intro b _
  congr 1
  apply prod_congr rfl; intro v _
  simp [eB, bitQubitEquiv, qubitToBit_bitToQubit]

end OpSupport

/-! ### 2. Backward lightcones in the 2D 4-matching circuit and `LocalMoments` -/

/-- `r`-neighborhood in L₁ distance around `S : Finset (Site L)`. -/
def siteBall (L r : ℕ) (S : Finset (Site L)) : Finset (Site L) :=
  univ.filter fun x => ∃ y ∈ S, siteDist x y ≤ r

theorem subset_siteBall {L r : ℕ} {S : Finset (Site L)} (x : Site L) (hx : x ∈ S) :
    x ∈ siteBall L r S :=
  mem_filter.mpr ⟨mem_univ x, x, hx, by simp [siteDist_self]⟩

theorem siteBall_mono {L r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (S : Finset (Site L)) :
    siteBall L r₁ S ⊆ siteBall L r₂ S := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ x, y, hy, hd.trans hr⟩

theorem siteBall_step {L r : ℕ} (S : Finset (Site L)) {x y : Site L}
    (hx : x ∈ siteBall L r S) (hd : siteDist x y ≤ 1) :
    y ∈ siteBall L (r + 1) S := by
  obtain ⟨z, hz, hxz⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ y, z, hz, ?_⟩
  have htri := siteDist_triangle y x z
  rw [siteDist_symm y x] at htri
  omega

/-- Conjugate an operator `O` backward through a list of gates. -/
def conjGateList {V : Type} [DecidableEq V] [Fintype V] :
    List ((V × V) × Gate EdgeSpace) → Mat (Config V) → Mat (Config V)
  | [], O => O
  | (e, U) :: rest, O => conjGate2 e U (conjGateList rest O)

theorem opExpect_applyGateList {V : Type} [DecidableEq V] [Fintype V]
    (l : List ((V × V) × Gate EdgeSpace)) (hprop : ∀ p ∈ l, p.1.1 ≠ p.1.2)
    (ψ : Config V → ℂ) (O : Mat (Config V)) :
    opExpect (applyGateList l ψ) O = opExpect ψ (conjGateList l O) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons hd tl ih =>
    rw [applyGateList, ih (fun p hp => hprop p (List.mem_cons_of_mem hd hp)),
      opExpect_applyGate2 hd.1 (hprop hd List.mem_cons_self) hd.2 ψ, conjGateList]

theorem conjGateList_mul {V : Type} [DecidableEq V] [Fintype V]
    (l : List ((V × V) × Gate EdgeSpace)) (hprop : ∀ p ∈ l, p.1.1 ≠ p.1.2)
    (O₁ O₂ : Mat (Config V)) :
    conjGateList l (O₁ * O₂) = conjGateList l O₁ * conjGateList l O₂ := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [conjGateList, ih (fun p hp => hprop p (List.mem_cons_of_mem hd hp)),
      conjGate2_mul hd.1 (hprop hd List.mem_cons_self) hd.2, conjGateList, conjGateList]

/-- Conjugate an operator `O` backward through a single matching layer `t`. -/
def conjLayer {L d : ℕ} (t : Fin d) (u : CircuitSpace L d)
    (O : Mat (Config (Site L))) : Mat (Config (Site L)) :=
  conjGateList (layerGates t u) O

private def growSet {L : ℕ} (A₀ : Finset (Site L)) : List (Site L × Site L) → Finset (Site L)
  | [] => A₀
  | e :: tl =>
    if e.1 ∈ A₀ ∨ e.2 ∈ A₀ then insert e.1 (insert e.2 (growSet A₀ tl)) else growSet A₀ tl

theorem conjLayer_supportedOn {L d : ℕ} (t : Fin d) (u : CircuitSpace L d)
    {S : Finset (Site L)} {r : ℕ} {O : Mat (Config (Site L))}
    (hO : SupportedOn (siteBall L r S) O) :
    SupportedOn (siteBall L (r + 1) S) (conjLayer t u O) := by
  let A₀ := siteBall L r S
  suffices h : ∀ (l : List (Site L × Site L))
      (hsub : ∀ e ∈ l, e ∈ matchingSet L (layerPhase t.1)), l.Nodup →
      SupportedOn (siteBall L (r + 1) S)
        (conjGateList (l.attach.map fun ⟨e, he⟩ => (e, u ⟨t, ⟨e, hsub e he⟩⟩)) O) by
    exact h (matchingList L (layerPhase t.1))
      (fun e he => (mem_matchingList_iff _ _).mp he) (matchingList_nodup L (layerPhase t.1))
  intro l hsub hnd
  have hsub_ball : ∀ (m : List (Site L × Site L)),
      (∀ e ∈ m, e ∈ matchingSet L (layerPhase t.1)) → growSet A₀ m ⊆ siteBall L (r + 1) S := by
    intro m hm
    induction m with
    | nil => exact siteBall_mono (Nat.le_succ r) S
    | cons e tl ihtm =>
      dsimp only [growSet]
      have htl := ihtm (fun e' he' => hm e' (List.mem_cons_of_mem e he'))
      split_ifs with ht
      · have hd1 := (matchingSet_proper _ (hm e List.mem_cons_self)).2.2
        have he1 : e.1 ∈ siteBall L (r + 1) S := by
          rcases ht with h1 | h2
          · exact siteBall_mono (Nat.le_succ r) S h1
          · exact siteBall_step S h2 (by rw [siteDist_symm]; omega)
        have he2 : e.2 ∈ siteBall L (r + 1) S := by
          rcases ht with h1 | h2
          · exact siteBall_step S h1 (by omega)
          · exact siteBall_mono (Nat.le_succ r) S h2
        exact insert_subset he1 (insert_subset he2 htl)
      · exact htl
  have hgrow_mem : ∀ (m : List (Site L × Site L)) (v : Site L),
      v ∈ growSet A₀ m → v ∈ A₀ ∨ ∃ e ∈ m, v = e.1 ∨ v = e.2 := by
    intro m v hv
    induction m with
    | nil => exact Or.inl hv
    | cons e tl ihm =>
      dsimp only [growSet] at hv
      split_ifs at hv with ht
      · rcases mem_insert.mp hv with rfl | hv'
        · exact Or.inr ⟨e, List.mem_cons_self, Or.inl rfl⟩
        · rcases mem_insert.mp hv' with rfl | hv''
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inr rfl⟩
          · rcases ihm hv'' with h0 | ⟨e', he', hv'⟩
            · exact Or.inl h0
            · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hv'⟩
      · rcases ihm hv with h0 | ⟨e', he', hv'⟩
        · exact Or.inl h0
        · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hv'⟩
  have hsup_grow : ∀ (m : List (Site L × Site L))
      (hm : ∀ e ∈ m, e ∈ matchingSet L (layerPhase t.1)), m.Nodup →
      SupportedOn (growSet A₀ m)
        (conjGateList (m.attach.map fun ⟨e, he⟩ => (e, u ⟨t, ⟨e, hm e he⟩⟩)) O) := by
    intro m hm hndm
    induction m with
    | nil => exact hO
    | cons e tl ihm =>
      rw [List.nodup_cons] at hndm
      obtain ⟨he_not, hnd_tl⟩ := hndm
      have he_mem := hm e List.mem_cons_self
      have he_prop := (matchingSet_proper _ he_mem).1
      have htl_sup := ihm (fun e' he' => hm e' (List.mem_cons_of_mem e he')) hnd_tl
      have hdisj : ∀ e' ∈ tl, e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2 :=
        fun e' he' => matchingSet_disjoint _ he_mem (hm e' (List.mem_cons_of_mem e he'))
          (fun h => he_not (h ▸ he'))
      have hmap :
          ((e :: tl).attach.map fun ⟨e', he'⟩ => (e', u ⟨t, ⟨e', hm e' he'⟩⟩)) =
          (e, u ⟨t, ⟨e, he_mem⟩⟩) ::
            (tl.attach.map fun ⟨e', he'⟩ => (e', u ⟨t, ⟨e', hm e' (List.mem_cons_of_mem e he')⟩⟩)) := by
        simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
      rw [hmap, conjGateList]
      dsimp only [growSet]
      by_cases ht : e.1 ∈ A₀ ∨ e.2 ∈ A₀
      · rw [if_pos ht]
        exact conjGate2_supportedOn htl_sup he_prop _
          ((subset_insert e.2 _).trans (subset_insert e.1 _))
          (fun _ => ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩)
      · rw [if_neg ht]
        have hnot_grow : ¬ (e.1 ∈ growSet A₀ tl ∨ e.2 ∈ growSet A₀ tl) := by
          intro h; apply ht
          rcases h with h1 | h2
          · rcases hgrow_mem tl e.1 h1 with h0 | ⟨e', he', heq⟩
            · exact Or.inl h0
            · rcases heq with h | h
              · exact absurd h (hdisj e' he').1
              · exact absurd h (hdisj e' he').2.1
          · rcases hgrow_mem tl e.2 h2 with h0 | ⟨e', he', heq⟩
            · exact Or.inr h0
            · rcases heq with h | h
              · exact absurd h (hdisj e' he').2.2.1
              · exact absurd h (hdisj e' he').2.2.2
        push_neg at hnot_grow
        rwa [conjGate2_disjoint htl_sup he_prop hnot_grow.1 hnot_grow.2]
  have hg := hsup_grow l hsub hnd
  have hss := hsub_ball l hsub
  -- Monotonicity of `SupportedOn` from `growSet A₀ l` to `siteBall L (r + 1) S`!
  constructor
  · intro x y ⟨v, hvB, hvne⟩; exact hg.1 x y ⟨v, fun h => hvB (hss h), hvne⟩
  · intro x₁ x₂ y₁ y₂ hEq hOut
    by_cases hG : ∀ v, v ∉ growSet A₀ l → x₁ v = y₁ v ∧ x₂ v = y₂ v
    · exact hg.2 x₁ x₂ y₁ y₂ (fun v hv => hEq v (hss hv)) hG
    · push_neg at hG
      obtain ⟨v, hvG, hv⟩ := hG
      by_cases hvB : v ∈ siteBall L (r + 1) S
      · have h1 : x₁ v ≠ y₁ v := fun heq => hv heq (by rwa [← (hEq v hvB).1, ← (hEq v hvB).2])
        have h2 : x₂ v ≠ y₂ v := fun heq => h1 (by rwa [(hEq v hvB).1, (hEq v hvB).2])
        rw [hg.1 x₁ y₁ ⟨v, hvG, h1⟩, hg.1 x₂ y₂ ⟨v, hvG, h2⟩]
      · exact absurd (hOut v hvB).2 (hv (hOut v hvB).1)

/-- Walsh factorization across sets at L₁ distance `> 2d` in the concrete depth-`d`
2D 4-matching circuit. -/
theorem circuitWalsh_factor_far {L d : ℕ} (u : CircuitSpace L d)
    (S T : Finset (Site L)) (hfar : ∀ x ∈ S, ∀ y ∈ T, 2 * d < siteDist x y) :
    walsh (circuitBorn u) (S ∪ T) = walsh (circuitBorn u) S * walsh (circuitBorn u) T := by
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro x hxS hxT
    have := hfar x hxS x hxT; rw [siteDist_self] at this; omega
  have hwalsh : ∀ A : Finset (Site L),
      walsh (circuitBorn u) A = (opExpect (circuitState u) (zMat A)).re :=
    fun A => walsh_born_eq_opExpect (circuitState u) A
  -- Evolve `zMat S` and `zMat T` backward from layer `d` down to layer `0`!
  have hrec : ∀ k (hk : k ≤ d),
      ∃ O₁ O₂ : Mat (Config (Site L)),
        SupportedOn (siteBall L (d - k) S) O₁ ∧
        SupportedOn (siteBall L (d - k) T) O₂ ∧
        opExpect (circuitState u) (zMat S) = opExpect (circuitStateUpTo u k hk) O₁ ∧
        opExpect (circuitState u) (zMat T) = opExpect (circuitStateUpTo u k hk) O₂ ∧
        opExpect (circuitState u) (zMat S * zMat T) = opExpect (circuitStateUpTo u k hk) (O₁ * O₂) := by
    intro k
    induction m : d - k generalizing k with
    | zero =>
      intro hk
      have hkd : k = d := by omega
      subst hkd
      have hball : ∀ A : Finset (Site L), siteBall L 0 A = A := by
        intro A; ext x; simp only [siteBall, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, hd0⟩
          unfold siteDist at hd0
          have hxy : x = y := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [hxy]
        · intro hx; exact ⟨x, hx, by simp [siteDist_self]⟩
      exact ⟨zMat S, zMat T, by rw [hball S]; exact zMat_supportedOn S,
        by rw [hball T]; exact zMat_supportedOn T, rfl, rfl, rfl⟩
    | succ m' ih =>
      intro hk
      have hk1 : k + 1 ≤ d := by omega
      obtain ⟨O₁, O₂, hs1, hs2, he1, he2, he12⟩ := ih (k + 1) (by omega) hk1
      let t : Fin d := ⟨k, hk1⟩
      have hprop : ∀ p ∈ layerGates t u, p.1.1 ≠ p.1.2 := by
        intro p hp
        simp only [layerGates, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
        obtain ⟨e, he, rfl⟩ := hp
        exact (matchingSet_proper _ ((mem_matchingList_iff _ _).mp he)).1
      refine ⟨conjLayer t u O₁, conjLayer t u O₂,
        conjLayer_supportedOn t u hs1, conjLayer_supportedOn t u hs2, ?_, ?_, ?_⟩
      · rw [he1, circuitStateUpTo, applyLayer, opExpect_applyGateList _ hprop, conjLayer]
      · rw [he2, circuitStateUpTo, applyLayer, opExpect_applyGateList _ hprop, conjLayer]
      · rw [he12, circuitStateUpTo, applyLayer, opExpect_applyGateList _ hprop,
          conjGateList_mul _ hprop, conjLayer, conjLayer]
  obtain ⟨O₁, O₂, hs1, hs2, he1, he2, he12⟩ := hrec 0 (Nat.zero_le d)
  rw [Nat.sub_zero] at hs1 hs2
  have hballs_disj : Disjoint (siteBall L d S) (siteBall L d T) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨x, hx, hzx⟩ := (mem_filter.mp hz1).2
    obtain ⟨y, hy, hzy⟩ := (mem_filter.mp hz2).2
    have htri := siteDist_triangle x z y
    rw [siteDist_symm x z] at htri
    have := hfar x hx y hy
    omega
  have hfact := opExpect_zeroState_mul hs1 hs2 hballs_disj
  have hreal1 : (opExpect (circuitState u) (zMat S)).im = 0 := by
    unfold opExpect Matrix.mulVec dotProduct zMat
    simp only [Matrix.of_apply, ite_mul, zero_mul, Pi.star_apply, Complex.im_sum]
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, ← mul_assoc, mul_comm (star (circuitState u x)), mul_assoc,
        RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    · intro y _ hy; rw [if_neg hy.symm]
    · intro h; exact absurd (mem_univ _) h
  have hreal2 : (opExpect (circuitState u) (zMat T)).im = 0 := by
    unfold opExpect Matrix.mulVec dotProduct zMat
    simp only [Matrix.of_apply, ite_mul, zero_mul, Pi.star_apply, Complex.im_sum]
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, ← mul_assoc, mul_comm (star (circuitState u x)), mul_assoc,
        RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_im]
    · intro y _ hy; rw [if_neg hy.symm]
    · intro h; exact absurd (mem_univ _) h
  have he1' : opExpect (zeroState (Site L)) O₁ = opExpect (circuitState u) (zMat S) := he1.symm
  have he2' : opExpect (zeroState (Site L)) O₂ = opExpect (circuitState u) (zMat T) := he2.symm
  have he12' : opExpect (circuitState u) (zMat S * zMat T) = opExpect (zeroState (Site L)) (O₁ * O₂) := he12
  rw [hwalsh (S ∪ T), hwalsh S, hwalsh T, zMat_union hdisj, he12', hfact, he1', he2',
    Complex.mul_re, hreal1, hreal2, mul_zero, sub_zero]

/-- Any block assignment with block width `> 2d` yields `LocalMoments` on the
concrete depth-`d` 2D 4-matching circuit (and hence on `signedWalsh` as well). -/
theorem circuitWalsh_localMoments {L d : ℕ} (u : CircuitSpace L d)
    (block : Site L → Point)
    (hsep : ∀ x y : Site L, ¬ touch (block x) (block y) → 2 * d < siteDist x y) :
    LocalMoments block (walsh (circuitBorn u)) := by
  intro S T hnt
  exact circuitWalsh_factor_far u S T (fun x hx y hy => hsep x y (hnt x hx y hy))

end
end FinalLayer.Repaired
