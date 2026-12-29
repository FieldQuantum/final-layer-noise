import Unconditional.SphereAxis
import Unconditional.TerminalCircuit
import Unconditional.TerminalBridge
import FinalLayer.Evidence

/-! Single-site deletion bridge (SM Sec. VI.A–C): connects the signed Born residual
table on a retained block `Q` to `SingleData.gates` via `sphereAxisLaw`, `blochUnit`,
and `circuitState_absorb_rotations`. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory Matrix
noncomputable section

/-! ### 1. Signed prediction residual table and its monotonicity -/

/-- Exact window conditional mean of `signBit (x i_tgt)` given bits on `B` (0 on null windows). -/
def windowMean {L d : ℕ} (i_tgt : Site L) (B : Finset (Site L))
    (u : CircuitSpace L d) (zB : ↥B → Bool) : ℝ :=
  let den := marginalBorn B u zB
  if den = 0 then 0
  else (∑ x : Site L → Bool,
      if ∀ j : ↥B, x j.1 = zB j then circuitBorn u x * signBit (x i_tgt) else 0) / den

/-- Signed residual table indexed by window record `zB` and retained-history record `zR`. -/
def residEntry {L d : ℕ} (i_tgt : Site L) (B R : Finset (Site L))
    (u : CircuitSpace L d) (zB : ↥B → Bool) (zR : ↥R → Bool) : ℝ :=
  ∑ x : Site L → Bool,
    if (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)
    then circuitBorn u x * (signBit (x i_tgt) - windowMean i_tgt B u zB)
    else 0

/-- `ℓ¹` norm of the signed residual table keeping `R \ E` (SM Eq. S41). -/
def residErr {L d : ℕ} (i_tgt : Site L) (B R E : Finset (Site L))
    (u : CircuitSpace L d) : ℝ :=
  ∑ zB : ↥B → Bool, ∑ zR : ↥(R \ E) → Bool, |residEntry i_tgt B (R \ E) u zB zR|

theorem residErr_nonneg {L d : ℕ} (i_tgt : Site L) (B R E : Finset (Site L))
    (u : CircuitSpace L d) : 0 ≤ residErr i_tgt B R E u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem residErr_empty_eq {L d : ℕ} (i_tgt : Site L) (B R : Finset (Site L))
    (u : CircuitSpace L d) :
    residErr i_tgt B R ∅ u =
      ∑ zB : ↥B → Bool, ∑ zR : ↥R → Bool, |residEntry i_tgt B R u zB zR| := by
  simp only [residErr]
  apply sum_congr rfl; intro zB _
  let e : (↥R → Bool) ≃ (↥(R \ ∅) → Bool) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun v => by simp) (Equiv.refl Bool)
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro zR _
  congr 1; unfold residEntry
  exact sum_congr rfl fun x _ => by simp [e, Equiv.arrowCongr, Equiv.subtypeEquivRight]

theorem residErr_sdiff {L d : ℕ} (i_tgt : Site L) (B R E₁ E₂ : Finset (Site L))
    (u : CircuitSpace L d) :
    residErr i_tgt B R (E₁ ∪ E₂) u = residErr i_tgt B (R \ E₁) E₂ u := by
  have h : R \ (E₁ ∪ E₂) = (R \ E₁) \ E₂ := by ext v; simp; tauto
  simp only [residErr]
  refine sum_congr rfl fun zB _ => ?_
  let e : (↥((R \ E₁) \ E₂) → Bool) ≃ (↥(R \ (E₁ ∪ E₂)) → Bool) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight fun v => by simp [h]) (Equiv.refl Bool)
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun zR _ => congrArg abs (sum_congr rfl fun x _ => by
    have hiff : (∀ j : ↥(R \ (E₁ ∪ E₂)), x j.1 = e zR j) ↔ (∀ j : ↥((R \ E₁) \ E₂), x j.1 = zR j) :=
      ⟨fun h1 j => h1 ⟨j.1, h.symm ▸ j.2⟩, fun h1 j => h1 ⟨j.1, h ▸ j.2⟩⟩
    simp only [hiff])

theorem residErr_sum_subset {L d : ℕ} (i_tgt : Site L) (B S₁ S₂ : Finset (Site L))
    (h12 : S₁ ⊆ S₂) (u : CircuitSpace L d) (zB : ↥B → Bool) (z₁ : ↥S₁ → Bool) :
    residEntry i_tgt B S₁ u zB z₁ =
      ∑ z₂ : ↥(S₂ \ S₁) → Bool, residEntry i_tgt B S₂ u zB
        (fun j => if h : j.1 ∈ S₁ then z₁ ⟨j.1, h⟩ else z₂ ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩) := by
  unfold residEntry
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro x _
  by_cases hB : ∀ j : ↥B, x j.1 = zB j
  · by_cases h1 : ∀ j : ↥S₁, x j.1 = z₁ j
    · rw [if_pos ⟨hB, h1⟩, Finset.sum_eq_single (fun j : ↥(S₂ \ S₁) => x j.1)]
      · rw [if_pos ⟨hB, fun j => by by_cases hj : j.1 ∈ S₁; simp [hj, h1 ⟨j.1, hj⟩]; simp [hj]⟩]
      · intro z₂ _ hne
        exact if_neg fun ⟨_, h2⟩ => hne (funext fun j => by
          have := h2 ⟨j.1, (mem_sdiff.mp j.2).1⟩
          simpa [(mem_sdiff.mp j.2).2] using this.symm)
      · intro h; exact absurd (mem_univ _) h
    · rw [if_neg (fun h => h1 h.2)]
      symm; refine sum_eq_zero fun z₂ _ => if_neg fun ⟨_, h2⟩ => h1 fun j => by
        have := h2 ⟨j.1, h12 j.2⟩; simpa [j.2] using this
  · rw [if_neg (fun h => hB h.1)]
    symm; exact sum_eq_zero fun _ _ => if_neg (fun h => hB h.1)

theorem residErr_mono {L d : ℕ} (i_tgt : Site L) (B R E₁ E₂ : Finset (Site L))
    (h12 : E₁ ⊆ E₂) (u : CircuitSpace L d) :
    residErr i_tgt B R E₂ u ≤ residErr i_tgt B R E₁ u := by
  have hsub : R \ E₂ ⊆ R \ E₁ := sdiff_subset_sdiff subset_rfl h12
  refine sum_le_sum fun zB _ => ?_
  calc ∑ z₁ : ↥(R \ E₂) → Bool, |residEntry i_tgt B (R \ E₂) u zB z₁|
      = ∑ z₁ : ↥(R \ E₂) → Bool,
          |∑ z₂ : ↥((R \ E₁) \ (R \ E₂)) → Bool, residEntry i_tgt B (R \ E₁) u zB
            (fun j => if h : j.1 ∈ R \ E₂ then z₁ ⟨j.1, h⟩ else z₂ ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩)| :=
        sum_congr rfl fun z₁ _ => by rw [residErr_sum_subset i_tgt B _ _ hsub u zB z₁]
    _ ≤ ∑ z₁ : ↥(R \ E₂) → Bool, ∑ z₂ : ↥((R \ E₁) \ (R \ E₂)) → Bool,
          |residEntry i_tgt B (R \ E₁) u zB
            (fun j => if h : j.1 ∈ R \ E₂ then z₁ ⟨j.1, h⟩ else z₂ ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩)| :=
        sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ zR : ↥(R \ E₁) → Bool, |residEntry i_tgt B (R \ E₁) u zB zR| := by
        let eqv : ((↥(R \ E₂) → Bool) × (↥((R \ E₁) \ (R \ E₂)) → Bool)) ≃ (↥(R \ E₁) → Bool) :=
          { toFun := fun ⟨z₁, z₂⟩ j => if h : j.1 ∈ R \ E₂ then z₁ ⟨j.1, h⟩
              else z₂ ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩
            invFun := fun z => (fun j => z ⟨j.1, hsub j.2⟩, fun j => z ⟨j.1, (mem_sdiff.mp j.2).1⟩)
            left_inv := fun ⟨z₁, z₂⟩ => Prod.ext (funext fun j => by simp [j.2])
              (funext fun j => by simp [(mem_sdiff.mp j.2).2])
            right_inv := fun z => funext fun j => by by_cases h : j.1 ∈ R \ E₂ <;> simp [h] }
        rw [← Fintype.sum_prod_type']
        exact Equiv.sum_comp eqv (fun zR => |residEntry i_tgt B (R \ E₁) u zB zR|)

theorem windowMean_abs_le_one {L d : ℕ} (i_tgt : Site L) (B : Finset (Site L))
    (u : CircuitSpace L d) (zB : ↥B → Bool) : |windowMean i_tgt B u zB| ≤ 1 := by
  unfold windowMean; dsimp only
  by_cases h0 : marginalBorn B u zB = 0
  · simp [h0]
  · rw [if_neg h0, abs_div]
    have hpos : 0 < marginalBorn B u zB :=
      lt_of_le_of_ne (marginalBorn_nonneg B u zB) (Ne.symm h0)
    rw [abs_of_pos hpos, div_le_one hpos]
    calc |∑ x : Site L → Bool, if ∀ j : ↥B, x j.1 = zB j then circuitBorn u x * signBit (x i_tgt) else 0|
        ≤ ∑ x : Site L → Bool, |if ∀ j : ↥B, x j.1 = zB j then circuitBorn u x * signBit (x i_tgt) else 0| :=
          abs_sum_le_sum_abs _ _
      _ = marginalBorn B u zB := by
          let eB : (Site L → Bool) ≃ Config (Site L) := Equiv.piCongrRight fun _ => bitQubitEquiv
          rw [marginalBorn, ← Equiv.sum_comp eB]
          refine sum_congr rfl fun x _ => ?_
          have hiff : (∀ i : ↥B, qubitToBit (eB x i.1) = zB i) ↔ (∀ j : ↥B, x j.1 = zB j) :=
            forall_congr' fun i => by simp [eB, bitQubitEquiv, qubitToBit, bitToQubit]; cases x i.1 <;> rfl
          simp only [hiff]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (circuitBorn_nonneg u x)]
            cases x i_tgt <;> simp only [signBit, circuitBorn, Bool.false_eq_true, ↓reduceIte, abs_one, abs_neg, mul_one] <;> rfl
          · simp

theorem windowMean_measurable {L d : ℕ} (i_tgt : Site L) (B : Finset (Site L))
    (zB : ↥B → Bool) : Measurable (fun u : CircuitSpace L d => windowMean i_tgt B u zB) := by
  have hden : Measurable (fun u : CircuitSpace L d => marginalBorn B u zB) :=
    (marginalBorn_continuous B zB).measurable
  have hnum : Measurable (fun u : CircuitSpace L d =>
      ∑ x : Site L → Bool, if ∀ j : ↥B, x j.1 = zB j then circuitBorn u x * signBit (x i_tgt) else 0) :=
    Finset.measurable_sum _ fun x _ => by
      split_ifs; exact (circuitBorn_continuous x).measurable.mul measurable_const; exact measurable_const
  exact Measurable.ite (hden (measurableSet_singleton 0)) measurable_const (hnum.div hden)

theorem residEntry_stat {L d : ℕ} (i_tgt : Site L) (B R : Finset (Site L))
    (zB : ↥B → Bool) (zR : ↥R → Bool) :
    Statistic (fun u : CircuitSpace L d => residEntry i_tgt B R u zB zR) := by
  refine ⟨Finset.measurable_sum _ fun x _ => by
    split_ifs
    · exact (circuitBorn_continuous x).measurable.mul
        (measurable_const.sub (windowMean_measurable i_tgt B zB))
    · exact measurable_const, 2, fun u => ?_⟩
  calc |residEntry i_tgt B R u zB zR|
      ≤ ∑ x : Site L → Bool,
          |if (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)
            then circuitBorn u x * (signBit (x i_tgt) - windowMean i_tgt B u zB) else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Site L → Bool, circuitBorn u x * 2 := by
        apply sum_le_sum; intro x _
        split_ifs
        · rw [abs_mul, abs_of_nonneg (circuitBorn_nonneg u x)]
          apply mul_le_mul_of_nonneg_left _ (circuitBorn_nonneg u x)
          have hs : |signBit (x i_tgt)| = 1 := by cases x i_tgt <;> simp [signBit]
          linarith [abs_sub (signBit (x i_tgt)) (windowMean i_tgt B u zB),
            windowMean_abs_le_one i_tgt B u zB]
        · rw [abs_zero]; exact mul_nonneg (circuitBorn_nonneg u x) (by norm_num)
    _ = 2 := by rw [← Finset.sum_mul, circuitBorn_sum_one, one_mul]

theorem residErr_stat {L d : ℕ} (i_tgt : Site L) (B R E : Finset (Site L)) :
    Statistic (residErr (d := d) i_tgt B R E) :=
  stat_sum fun zB => stat_sum fun zR => by
    obtain ⟨hm, C, hC⟩ := residEntry_stat (d := d) i_tgt B (R \ E) zB zR
    exact ⟨meas_abs hm, C, fun u => by simpa using hC u⟩

theorem residErr_le_two {L d : ℕ} (i_tgt : Site L) (B R E : Finset (Site L))
    (u : CircuitSpace L d) : residErr i_tgt B R E u ≤ 2 := by
  have h1 : ∀ zB zR, |residEntry i_tgt B (R \ E) u zB zR| ≤
      ∑ x : Site L → Bool, if (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥(R \ E), x j.1 = zR j)
        then 2 * circuitBorn u x else 0 := fun zB zR => by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg (circuitBorn_nonneg u x)]
      have hs : |signBit (x i_tgt)| = 1 := by cases x i_tgt <;> simp [signBit]
      have hw := windowMean_abs_le_one i_tgt B u zB
      nlinarith [abs_sub (signBit (x i_tgt)) (windowMean i_tgt B u zB), circuitBorn_nonneg u x]
    · rw [abs_zero]
  calc residErr i_tgt B R E u
      ≤ ∑ zB : ↥B → Bool, ∑ zR : ↥(R \ E) → Bool, ∑ x : Site L → Bool,
          if (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥(R \ E), x j.1 = zR j)
          then 2 * circuitBorn u x else 0 := sum_le_sum fun zB _ => sum_le_sum fun zR _ => h1 zB zR
    _ = ∑ x : Site L → Bool, 2 * circuitBorn u x := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (univ : Finset (↥(R \ E) → Bool)))]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro x _
        rw [Finset.sum_eq_single (fun j : ↥B => x j.1)]
        · rw [Finset.sum_eq_single (fun j : ↥(R \ E) => x j.1)]
          · simp
          · intro zR _ hne; exact if_neg fun h => hne (funext fun j => (h.2 j).symm)
          · intro h; exact absurd (mem_univ _) h
        · intro zB _ hne; refine sum_eq_zero fun zR _ => if_neg fun h => hne (funext fun j => (h.1 j).symm)
        · intro h; exact absurd (mem_univ _) h
    _ = 2 := by rw [← Finset.mul_sum, circuitBorn_sum_one, mul_one]

/-! ### 2. Single-qubit Bloch projector expansion and `SingleData.gates` -/

private theorem blochUnit_proj_entry (v : AxisSpace) (b : Bool) (p q : Qubit) :
    star ((blochUnit v).val (bitToQubit b) p) * (blochUnit v).val (bitToQubit b) q =
      ((1 / 2 : ℝ) : ℂ) * ∑ a : PLabel,
        (((if a = 0 then (1 : ℝ)
           else (if b then -1 else 1) *
             dot3 (fun k : Fin 3 => if a = ⟨k.1 + 1, by omega⟩ then 1 else 0) (blochDir v)) : ℝ) : ℂ) *
        pauli a p q := by
  have hdot : ∀ k : Fin 3,
      dot3 (fun j : Fin 3 => if (⟨k.1 + 1, by omega⟩ : PLabel) = ⟨j.1 + 1, by omega⟩ then 1 else 0)
        (blochDir v) = blochDir v k := by
    intro k; unfold dot3; fin_cases k <;> simp [Fin.sum_univ_three]
  rw [Fin.sum_univ_four]
  have h1 : dot3 (fun j : Fin 3 => if (1 : PLabel) = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir v) = blochDir v 0 :=
    hdot 0
  have h2 : dot3 (fun j : Fin 3 => if (2 : PLabel) = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir v) = blochDir v 1 :=
    hdot 1
  have h3 : dot3 (fun j : Fin 3 => if (3 : PLabel) = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir v) = blochDir v 2 :=
    hdot 2
  have hZ := congrFun (congrFun (blochUnit_conjugate_Z v) p) q
  have hI : (conjugate (blochUnit v) (pauli 0)) p q = pauli 0 p q := by
    unfold conjugate; rw [pauli_zero, Matrix.mul_one]
    exact congrFun (congrFun (mem_unitaryGroup_iff'.mp (blochUnit v).2) p) q
  have hI_ex : star ((blochUnit v).val 0 p) * (blochUnit v).val 0 q +
      star ((blochUnit v).val 1 p) * (blochUnit v).val 1 q = pauli 0 p q := by
    rw [← hI]; simp [conjugate, pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  have hZ_ex : star ((blochUnit v).val 0 p) * (blochUnit v).val 0 q -
      star ((blochUnit v).val 1 p) * (blochUnit v).val 1 q =
      (blochDir v 0 : ℂ) * pauli 1 p q + (blochDir v 1 : ℂ) * pauli 2 p q +
        (blochDir v 2 : ℂ) * pauli 3 p q := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hZ
    rw [← hZ]; simp [conjugate, pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]; ring
  simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Fin.isValue, h1, h2, h3,
    show (2 : PLabel) ≠ 0 by decide, show (3 : PLabel) ≠ 0 by decide]
  cases b
  · simp only [bitToQubit, Bool.false_eq_true, ↓reduceIte, one_mul, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (1 / 2 : ℂ) * hI_ex + (1 / 2 : ℂ) * hZ_ex
  · simp only [bitToQubit, ↓reduceIte, neg_mul, one_mul, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (1 / 2 : ℂ) * hI_ex - (1 / 2 : ℂ) * hZ_ex

private theorem absorbRotation_measurable {L d m : ℕ} {Q : Finset (Site L)} (eqvQ : Fin m ≃ ↥Q) :
    Measurable (fun (x : Cube m AxisSpace) (g : GatePos L d) =>
      absorbRotation (fun v : Site L => if h : v ∈ Q then blochUnit (x (eqvQ.symm ⟨v, h⟩)) else 1) g) := by
  have hW : ∀ v : Site L, Measurable (fun x : Cube m AxisSpace =>
      if h : v ∈ Q then blochUnit (x (eqvQ.symm ⟨v, h⟩)) else 1) := by
    intro v; by_cases h : v ∈ Q
    · simp only [dif_pos h]; exact blochUnit_measurable.comp (measurable_pi_apply _)
    · simp only [dif_neg h]; exact measurable_const
  refine measurable_pi_lambda _ fun g => ?_
  apply measurable_gate_of_entries; intro a b
  have hside : ∀ (v : Site L), Measurable (fun x : Cube m AxisSpace =>
      if isLastAt g v = true then (if h : v ∈ Q then blochUnit (x (eqvQ.symm ⟨v, h⟩)) else 1) else 1) := by
    intro v; cases isLastAt g v
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact measurable_const
    · simpa using hW v
  have hent : ∀ (f : Cube m AxisSpace → Gate Qubit) (i j : Qubit),
      Measurable f → Measurable (fun x => (f x).val i j) := by
    intro f i j hf
    have hc : Continuous (fun U : Gate Qubit => U.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact hc.measurable.comp hf
  exact (hent _ a.1 b.1 (hside g.2.1.1)).mul (hent _ a.2 b.2 (hside g.2.1.2))

set_option maxHeartbeats 1200000 in
/-- Single-block deletion inequality packaged as `SingleData M` (SM Eq. S47). -/
theorem residErr_singleData {L d M : ℕ} (hL : 2 ≤ L) (hd : 4 ≤ d)
    (i_tgt : Site L) (B R Q : Finset (Site L))
    (hiB : i_tgt ∉ B) (hiQ : i_tgt ∉ Q) (hBQ : Disjoint B Q)
    (hQR : Q ⊆ R) (hQpos : 0 < Q.card) (hQM : Q.card ≤ M) :
    let m := Q.card
    let eqvQ : Fin m ≃ ↥Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
    SingleData M
      ((∑ k : Fin m, ∫ u, residErr (d := d) i_tgt B R {(eqvQ k).1} u ∂circuitMeasure L d) / (m : ℝ))
      (∫ u, residErr (d := d) i_tgt B R ∅ u ∂circuitMeasure L d)
      (∫ u, residErr (d := d) i_tgt B R Q u ∂circuitMeasure L d) := by
  let _ := hiB
  intro m eqvQ
  let R' : Finset (Site L) := R \ Q
  let Z := (↥B → Bool) × (↥R' → Bool)
  let combR : (↥R' → Bool) → Bits m → (↥R → Bool) := fun zR' s j =>
    if h : j.1 ∈ Q then s (eqvQ.symm ⟨j.1, h⟩) else zR' ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩
  let T : CircuitSpace L d → Z → Bits m → ℝ := fun u z s =>
    residEntry i_tgt B R u z.1 (combR z.2 s)
  let W : Cube m AxisSpace → Site L → Gate Qubit := fun x v =>
    if h : v ∈ Q then blochUnit (x (eqvQ.symm ⟨v, h⟩)) else 1
  let V : Cube m AxisSpace → GatePos L d → Gate EdgeSpace := fun x g => absorbRotation (W x) g
  -- Identity connecting `circuitBorn (leftAction V x u)` to the Bloch-rotated state
  have hborn_rot : ∀ (x : Cube m AxisSpace) (u : CircuitSpace L d)
      (w : Config ↥Qᶜ → ℝ) (s : Bits m),
      (∑ c : Config (Site L), ‖circuitState (leftAction V x u) c‖ ^ 2 *
        w (fun v => c v.1) * ∏ k : Fin m, if c (eqvQ k).1 = bitToQubit (s k) then (1 : ℝ) else 0) =
      (∑ P : Fin m → PLabel,
        ((∑ cE : Config ↥Qᶜ, ((w cE : ℝ) : ℂ) *
          ∑ p : Config ↥Q, ∑ q : Config ↥Q, star (circuitState u (combineCfg Q p cE)) *
            circuitState u (combineCfg Q q cE) * ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k)))).re *
        ∏ k : Fin m, ((if P k = 0 then (1 : ℝ) else 0) + (if s k then -1 else 1) *
          dot3 (fun j : Fin 3 => if P k = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir (x k)))) / 2 ^ m := by
    intro x u w s
    set ψ := circuitState u
    have hψ' : ∀ c, circuitState (leftAction V x u) c =
        ∑ y : Config (Site L), (∏ v : Site L, (W x v).val (c v) (y v)) * ψ y :=
      fun c => (congrFun (circuitState_absorb_rotations hL hd (W x) u) c).symm
    have hW_compl : ∀ (v : ↥Qᶜ), W x v.1 = 1 := fun v => dif_neg (mem_compl.mp v.2)
    have hψ'_split : ∀ (r : Config ↥Q) (cE : Config ↥Qᶜ),
        circuitState (leftAction V x u) (combineCfg Q r cE) =
        ∑ q : Config ↥Q, (∏ k : Fin m, (blochUnit (x k)).val (r (eqvQ k)) (q (eqvQ k))) *
          ψ (combineCfg Q q cE) := by
      intro r cE
      rw [hψ', ← (cfgSplitEquiv Q).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl; intro q _
      rw [Finset.sum_eq_single cE]
      · congr 1
        dsimp only [cfgSplitEquiv, Equiv.coe_fn_mk]
        rw [← Finset.prod_compl_mul_prod Q,
          show (∏ v ∈ Qᶜ, (W x v).val (combineCfg Q r cE v) (combineCfg Q q cE v)) = 1 from
            Finset.prod_eq_one fun v hv => by
              have hvn := mem_compl.mp hv
              simp [combineCfg, hvn, W],
          one_mul, ← Finset.prod_coe_sort Q, ← Equiv.prod_comp eqvQ]
        apply prod_congr rfl; intro k _
        simp [W, combineCfg, (eqvQ k).2]
      · intro yE _ hne
        have : ∃ v : ↥Qᶜ, cE v ≠ yE v := Function.ne_iff.mp hne.symm
        obtain ⟨v, hv⟩ := this
        dsimp only [cfgSplitEquiv, Equiv.coe_fn_mk]
        rw [Finset.prod_eq_zero (mem_univ v.1), zero_mul]
        have hvn := mem_compl.mp v.2
        simp [W, combineCfg, hvn, hv]
      · intro h; exact absurd (mem_univ _) h
    let coeff (k : Fin m) (a : PLabel) : ℝ :=
      (if a = 0 then (1 : ℝ) else 0) + (if s k then -1 else 1) *
        dot3 (fun j : Fin 3 => if a = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir (x k))
    have hcoeff_eq : ∀ k a, coeff k a =
        if a = 0 then 1 else (if s k then -1 else 1) *
          dot3 (fun j : Fin 3 => if a = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir (x k)) := by
      intro k a; dsimp only [coeff]; by_cases ha : a = 0
      · subst ha; simp [dot3, Fin.sum_univ_three]
      · simp [ha]
    have hinner : ∀ (cE : Config ↥Qᶜ),
        (∑ r : Config ↥Q, (star (circuitState (leftAction V x u) (combineCfg Q r cE)) *
          circuitState (leftAction V x u) (combineCfg Q r cE)) *
          ∏ k : Fin m, if r (eqvQ k) = bitToQubit (s k) then (1 : ℂ) else 0) =
        ((1 / 2 : ℝ) : ℂ) ^ m * ∑ P : Fin m → PLabel,
          ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) *
          ∑ p : Config ↥Q, ∑ q : Config ↥Q, star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE) *
            ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k)) := by
      intro cE
      rw [Finset.sum_eq_single (fun v : ↥Q => bitToQubit (s (eqvQ.symm v)))]
      · have h1 : (∏ k : Fin m, if bitToQubit (s (eqvQ.symm (eqvQ k))) = bitToQubit (s k) then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun k _ => by simp
        rw [h1, mul_one, hψ'_split, star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, star_mul', star_prod]
        have hproj : ∀ (p q : Config ↥Q),
            (∏ k : Fin m, star ((blochUnit (x k)).val (bitToQubit (s k)) (p (eqvQ k)))) *
              (∏ k : Fin m, (blochUnit (x k)).val (bitToQubit (s k)) (q (eqvQ k))) =
            ((1 / 2 : ℝ) : ℂ) ^ m * ∑ P : Fin m → PLabel,
              ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) * ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k)) := by
          intro p q
          rw [← Finset.prod_mul_distrib,
            prod_congr rfl fun k _ => blochUnit_proj_entry (x k) (s k) (p (eqvQ k)) (q (eqvQ k)),
            Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
          congr 1
          rw [Fintype.prod_sum]
          apply sum_congr rfl; intro P _
          rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
          exact prod_congr rfl fun k _ => by rw [hcoeff_eq]
        have hre : ∀ (p q : Config ↥Q),
            (∏ k : Fin m, star ((blochUnit (x k)).val (bitToQubit (s (eqvQ.symm (eqvQ k)))) (p (eqvQ k)))) *
              star (ψ (combineCfg Q p cE)) *
              ((∏ k : Fin m, (blochUnit (x k)).val (bitToQubit (s (eqvQ.symm (eqvQ k)))) (q (eqvQ k))) *
                ψ (combineCfg Q q cE)) =
            ((1 / 2 : ℝ) : ℂ) ^ m * ∑ P : Fin m → PLabel,
              ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) *
              (star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE) *
                ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))) := by
          intro p q
          simp only [Equiv.symm_apply_apply]
          calc _ = ((∏ k : Fin m, star ((blochUnit (x k)).val (bitToQubit (s k)) (p (eqvQ k)))) *
                    (∏ k : Fin m, (blochUnit (x k)).val (bitToQubit (s k)) (q (eqvQ k)))) *
                    (star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE)) := by ring
            _ = _ := by
                rw [hproj p q, mul_assoc, Finset.sum_mul]
                congr 1; exact sum_congr rfl fun P _ => by ring
        simp_rw [hre, ← Finset.mul_sum]
        congr 1
        calc (∑ p : Config ↥Q, ∑ q : Config ↥Q, ∑ P : Fin m → PLabel,
                ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) *
                  (star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE) *
                    ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))))
            = ∑ p : Config ↥Q, ∑ P : Fin m → PLabel, ∑ q : Config ↥Q,
                ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) *
                  (star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE) *
                    ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))) :=
              sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ P : Fin m → PLabel, ∑ p : Config ↥Q, ∑ q : Config ↥Q,
                ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) *
                  (star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE) *
                    ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))) := Finset.sum_comm
          _ = ∑ P : Fin m → PLabel, ((∏ k : Fin m, coeff k (P k) : ℝ) : ℂ) *
                ∑ p : Config ↥Q, ∑ q : Config ↥Q,
                  star (ψ (combineCfg Q p cE)) * ψ (combineCfg Q q cE) *
                    ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k)) :=
              sum_congr rfl fun _ _ => by simp_rw [Finset.mul_sum]
      · intro r _ hne
        have : ∃ k : Fin m, r (eqvQ k) ≠ bitToQubit (s k) :=
          Classical.byContradiction fun hall => by
            push_neg at hall; apply hne; funext v
            simpa using hall (eqvQ.symm v)
        obtain ⟨k, hk⟩ := this
        rw [Finset.prod_eq_zero (mem_univ k) (if_neg hk), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    -- Take real parts after summing over `cE`
    have hlhs : (∑ c : Config (Site L), ‖circuitState (leftAction V x u) c‖ ^ 2 *
          w (fun v => c v.1) * ∏ k : Fin m, if c (eqvQ k).1 = bitToQubit (s k) then (1 : ℝ) else 0) =
        (∑ cE : Config ↥Qᶜ, ((w cE : ℝ) : ℂ) *
          ∑ r : Config ↥Q, (star (circuitState (leftAction V x u) (combineCfg Q r cE)) *
            circuitState (leftAction V x u) (combineCfg Q r cE)) *
            ∏ k : Fin m, if r (eqvQ k) = bitToQubit (s k) then (1 : ℂ) else 0).re := by
      rw [← (cfgSplitEquiv Q).sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Complex.re_sum]
      apply sum_congr rfl; intro cE _
      rw [Finset.mul_sum, Complex.re_sum]
      apply sum_congr rfl; intro r _
      dsimp only [cfgSplitEquiv, Equiv.coe_fn_mk]
      have hcE : (fun v : ↥Qᶜ => combineCfg Q r cE v.1) = cE :=
        funext fun v => by simp [combineCfg, mem_compl.mp v.2]
      have hpr : (∏ k : Fin m, if combineCfg Q r cE (eqvQ k).1 = bitToQubit (s k) then (1 : ℝ) else 0) =
          ∏ k : Fin m, if r (eqvQ k) = bitToQubit (s k) then (1 : ℝ) else 0 :=
        prod_congr rfl fun k _ => by simp [combineCfg, (eqvQ k).2]
      have hnm : star (circuitState (leftAction V x u) (combineCfg Q r cE)) *
          circuitState (leftAction V x u) (combineCfg Q r cE) =
          ((‖circuitState (leftAction V x u) (combineCfg Q r cE)‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hpc : (∏ k : Fin m, if r (eqvQ k) = bitToQubit (s k) then (1 : ℂ) else 0) =
          ((∏ k : Fin m, if r (eqvQ k) = bitToQubit (s k) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]; exact prod_congr rfl fun _ _ => by split_ifs <;> simp
      rw [hcE, hpr, hnm, hpc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hlhs]
    simp_rw [hinner, mul_left_comm _ (((1 / 2 : ℝ) : ℂ) ^ m), ← Complex.ofReal_pow]
    rw [Complex.re_sum]
    simp_rw [Complex.re_ofReal_mul]
    rw [← Finset.mul_sum, one_div, inv_pow, ← div_eq_inv_mul]
    congr 1
    simp_rw [Finset.mul_sum, Complex.re_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun cE _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    change _ = _ * ∏ k : Fin m, coeff k (P k)
    ring
  -- `windowMean` is invariant under `leftAction V x` since `B ∪ {i_tgt}` is disjoint from `Q`
  have hwin_inv : ∀ (x : Cube m AxisSpace) (u : CircuitSpace L d) (zB : ↥B → Bool),
      windowMean i_tgt B (leftAction V x u) zB = windowMean i_tgt B u zB := by
    intro x u zB
    have hsum_eq : ∀ (w : Config ↥Qᶜ → ℝ),
        (∑ y : Site L → Bool, circuitBorn (leftAction V x u) y * w (fun v => bitToQubit (y v.1))) =
        ∑ y : Site L → Bool, circuitBorn u y * w (fun v => bitToQubit (y v.1)) := by
      intro w
      let eCfg : (Site L → Bool) ≃ Config (Site L) := Equiv.arrowCongr (Equiv.refl _) bitQubitEquiv
      have hrewrite : ∀ (u' : CircuitSpace L d),
          (∑ y : Site L → Bool, circuitBorn u' y * w (fun v => bitToQubit (y v.1))) =
          ∑ s : Bits m, ∑ c : Config (Site L), ‖circuitState u' c‖ ^ 2 * w (fun v => c v.1) *
            ∏ k : Fin m, if c (eqvQ k).1 = bitToQubit (s k) then (1 : ℝ) else 0 := by
        intro u'
        rw [Finset.sum_comm]
        have h1 : ∀ c : Config (Site L),
            (∑ s : Bits m, ‖circuitState u' c‖ ^ 2 * w (fun v => c v.1) *
              ∏ k : Fin m, if c (eqvQ k).1 = bitToQubit (s k) then (1 : ℝ) else 0) =
            ‖circuitState u' c‖ ^ 2 * w (fun v => c v.1) := fun c => by
          rw [Finset.sum_eq_single (fun k : Fin m => qubitToBit (c (eqvQ k).1))]
          · rw [Finset.prod_eq_one fun k _ => by simp [bitToQubit_qubitToBit], mul_one]
          · intro s _ hne
            obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
            rw [Finset.prod_eq_zero (mem_univ k) (if_neg fun h => hk (by
              rw [← qubitToBit_bitToQubit (s k), ← h])), mul_zero]
          · intro h; exact absurd (mem_univ _) h
        rw [sum_congr rfl fun c _ => h1 c, ← Equiv.sum_comp eCfg]; rfl
      rw [hrewrite, hrewrite]
      simp_rw [hborn_rot x u w, ← Finset.sum_div]
      -- Wait: `W` depends on `x`, whereas for `u` apply `hborn_rot` on `u` using `hsum_s` directly via `blochUnit` unitarity!
      rw [← hrewrite u]
      have hsum_s : ∀ P : Fin m → PLabel,
          (∑ s : Bits m, ∏ k : Fin m, ((if P k = 0 then (1 : ℝ) else 0) + (if s k then -1 else 1) *
            dot3 (fun j : Fin 3 => if P k = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir (x k)))) =
          if P = fun _ => 0 then (2 : ℝ) ^ m else 0 := by
        intro P
        rw [← (Fintype.prod_sum fun (k : Fin m) (b : Bool) =>
          (if P k = 0 then (1 : ℝ) else 0) + (if b then -1 else 1) *
            dot3 (fun j : Fin 3 => if P k = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir (x k)))]
        by_cases hP : P = fun _ => 0
        · subst hP; simp [Fintype.sum_bool, dot3, Fin.sum_univ_three]
        · rw [if_neg hP]
          obtain ⟨k, hk⟩ := Function.ne_iff.mp hP
          exact Finset.prod_eq_zero (mem_univ k) (by simp [Fintype.sum_bool, hk])
      rw [Finset.sum_comm]
      have hterm : ∀ P : Fin m → PLabel,
          (∑ s : Bits m,
            (∑ cE : Config ↥Qᶜ, ((w cE : ℝ) : ℂ) *
              ∑ p : Config ↥Q, ∑ q : Config ↥Q, star (circuitState u (combineCfg Q p cE)) *
                circuitState u (combineCfg Q q cE) * ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))).re *
            ∏ k : Fin m, ((if P k = 0 then (1 : ℝ) else 0) + (if s k then -1 else 1) *
              dot3 (fun j : Fin 3 => if P k = ⟨j.1 + 1, by omega⟩ then 1 else 0) (blochDir (x k)))) =
          (∑ cE : Config ↥Qᶜ, ((w cE : ℝ) : ℂ) *
            ∑ p : Config ↥Q, ∑ q : Config ↥Q, star (circuitState u (combineCfg Q p cE)) *
              circuitState u (combineCfg Q q cE) * ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))).re *
          (if P = fun _ => 0 then (2 : ℝ) ^ m else 0) := fun P => by
        rw [← Finset.mul_sum, hsum_s P]
      rw [sum_congr rfl fun P _ => hterm P, Finset.sum_eq_single (fun _ => (0 : PLabel))]
      · rw [if_pos rfl, mul_div_cancel_right₀ _ (by positivity)]
        have hrhs : (∑ y : Site L → Bool, circuitBorn u y * w fun v => bitToQubit (y v.1)) =
            ∑ cE : Config ↥Qᶜ, ∑ p : Config ↥Q, ‖circuitState u (combineCfg Q p cE)‖ ^ 2 * w cE := by
          rw [← Equiv.sum_comp eCfg.symm]
          refine (Equiv.sum_comp (cfgSplitEquiv Q) _).symm.trans ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine sum_congr rfl fun cE _ => sum_congr rfl fun p _ => ?_
          dsimp only [circuitBorn, cfgSplitEquiv, Equiv.coe_fn_mk, eCfg, Equiv.arrowCongr,
            Equiv.symm_trans_apply, bitQubitEquiv]
          have h1 : (fun v : Site L => bitToQubit (qubitToBit (combineCfg Q p cE v))) = combineCfg Q p cE :=
            funext fun v => bitToQubit_qubitToBit _
          have h2 : (fun v : ↥Qᶜ => bitToQubit (qubitToBit (combineCfg Q p cE v.1))) = cE :=
            funext fun v => by rw [bitToQubit_qubitToBit]; simp [combineCfg, mem_compl.mp v.2]
          simp [h1, h2]
        rw [hrhs, Complex.re_sum]
        apply sum_congr rfl; intro cE _
        rw [Finset.mul_sum, Complex.re_sum]
        apply sum_congr rfl; intro p _
        rw [Finset.sum_eq_single p]
        · rw [Finset.prod_eq_one fun _ _ => by simp [pauli], mul_one,
            RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        · intro q _ hpq
          obtain ⟨v, hv⟩ := Function.ne_iff.mp hpq.symm
          rw [Finset.prod_eq_zero (mem_univ (eqvQ.symm v)) (by simp [pauli, hv]), mul_zero]
        · intro h; exact absurd (mem_univ _) h
      · intro P _ hP; simp [hP]
      · intro h; exact absurd (mem_univ _) h
    have hmb : ∀ u' : CircuitSpace L d, marginalBorn B u' zB =
        ∑ y : Site L → Bool, if ∀ j : ↥B, y j.1 = zB j then circuitBorn u' y else 0 := fun u' => by
      let eB : (Site L → Bool) ≃ Config (Site L) := Equiv.piCongrRight fun _ => bitQubitEquiv
      rw [marginalBorn, ← Equiv.sum_comp eB]
      refine sum_congr rfl fun y _ => ?_
      have hiff : (∀ i : ↥B, qubitToBit (eB y i.1) = zB i) ↔ (∀ j : ↥B, y j.1 = zB j) :=
        forall_congr' fun i => by simp [eB, bitQubitEquiv, qubitToBit, bitToQubit]; cases y i.1 <;> rfl
      simp only [hiff]; rfl
    unfold windowMean; dsimp only; rw [hmb, hmb]
    let wDen : Config ↥Qᶜ → ℝ := fun cE =>
      if ∀ j : ↥B, qubitToBit (cE ⟨j.1, mem_compl.mpr (disjoint_left.mp hBQ j.2)⟩) = zB j then 1 else 0
    let wNum : Config ↥Qᶜ → ℝ := fun cE =>
      if ∀ j : ↥B, qubitToBit (cE ⟨j.1, mem_compl.mpr (disjoint_left.mp hBQ j.2)⟩) = zB j
      then signBit (qubitToBit (cE ⟨i_tgt, mem_compl.mpr hiQ⟩)) else 0
    have hd1 : (∑ y : Site L → Bool, if ∀ j : ↥B, y j.1 = zB j then circuitBorn (leftAction V x u) y else 0) =
        ∑ y : Site L → Bool, if ∀ j : ↥B, y j.1 = zB j then circuitBorn u y else 0 := by
      simpa only [wDen, qubitToBit_bitToQubit, mul_ite, mul_one, mul_zero] using hsum_eq wDen
    have hn1 : (∑ y : Site L → Bool, if ∀ j : ↥B, y j.1 = zB j then circuitBorn (leftAction V x u) y * signBit (y i_tgt) else 0) =
        ∑ y : Site L → Bool, if ∀ j : ↥B, y j.1 = zB j then circuitBorn u y * signBit (y i_tgt) else 0 := by
      simpa only [wNum, qubitToBit_bitToQubit, mul_ite, mul_zero] using hsum_eq wNum
    rw [hd1, hn1]
  -- Define `wExt`, `c`, `a`, `b` and invoke `SingleData.gates`
  let wExt : CircuitSpace L d → Z → Config ↥Qᶜ → ℝ := fun u z cE =>
    if (∀ j : ↥B, qubitToBit (cE ⟨j.1, mem_compl.mpr (disjoint_left.mp hBQ j.2)⟩) = z.1 j) ∧
       (∀ j : ↥R', qubitToBit (cE ⟨j.1, mem_compl.mpr (mem_sdiff.mp j.2).2⟩) = z.2 j)
    then signBit (qubitToBit (cE ⟨i_tgt, mem_compl.mpr hiQ⟩)) - windowMean i_tgt B u z.1
    else 0
  let cF : CircuitSpace L d → Z → (Fin m → PLabel) → ℝ := fun u z P =>
    (∑ cE : Config ↥Qᶜ, ((wExt u z cE : ℝ) : ℂ) *
      ∑ p : Config ↥Q, ∑ q : Config ↥Q, star (circuitState u (combineCfg Q p cE)) *
        circuitState u (combineCfg Q q cE) *
        ∏ k : Fin m, pauli (P k) (p (eqvQ k)) (q (eqvQ k))).re
  let aF : CircuitSpace L d → Z → (Fin m → PLabel) → Fin m → ℝ := fun _ _ P k =>
    if P k = 0 then 1 else 0
  let bF : CircuitSpace L d → Z → (Fin m → PLabel) → Fin m → Fin 3 → ℝ := fun _ _ P k j =>
    if P k = ⟨j.1 + 1, by omega⟩ then 1 else 0
  have hT_born : ∀ x u z, T (leftAction V x u) z = bornTable sphereAxisLaw (cF u z) (aF u z) (bF u z) x := by
    intro x u z; funext s
    rw [bornTable]
    dsimp only [cF, aF, bF, sphereAxisLaw]
    rw [← hborn_rot x u (wExt u z) s]
    let eCfg : (Site L → Bool) ≃ Config (Site L) := Equiv.arrowCongr (Equiv.refl _) bitQubitEquiv
    rw [← Equiv.sum_comp eCfg]
    apply sum_congr rfl; intro y _
    have heCfg : eCfg y = fun v => bitToQubit (y v) := rfl
    rw [heCfg]
    dsimp only [T, residEntry, combR, wExt, circuitBorn]
    rw [hwin_inv x u z.1]
    simp only [qubitToBit_bitToQubit]
    by_cases hB : ∀ j : ↥B, y j.1 = z.1 j <;> by_cases hR' : ∀ j : ↥R', y j.1 = z.2 j
    · by_cases hQ : ∀ k : Fin m, y (eqvQ k).1 = s k
      · have hR : ∀ j : ↥R, y j.1 = if h : j.1 ∈ Q then s (eqvQ.symm ⟨j.1, h⟩) else z.2 ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩ := by
          intro j; by_cases hj : j.1 ∈ Q
          · simp only [dif_pos hj]; simpa using hQ (eqvQ.symm ⟨j.1, hj⟩)
          · simp only [dif_neg hj]; exact hR' ⟨j.1, mem_sdiff.mpr ⟨j.2, hj⟩⟩
        rw [if_pos ⟨hB, hR⟩, if_pos ⟨hB, hR'⟩,
          Finset.prod_eq_one fun k _ => by simp [hQ k], mul_one]
      · have hnR : ¬ ∀ j : ↥R, y j.1 = if h : j.1 ∈ Q then s (eqvQ.symm ⟨j.1, h⟩) else z.2 ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩ := by
          intro hR; apply hQ; intro k; have := hR ⟨(eqvQ k).1, hQR (eqvQ k).2⟩
          simpa [(eqvQ k).2] using this
        push_neg at hQ; obtain ⟨k, hk⟩ := hQ
        rw [if_neg (fun h => hnR h.2), Finset.prod_eq_zero (mem_univ k)
          (if_neg fun h => hk (bitQubitEquiv.injective h)), mul_zero]
    · rw [if_neg (fun ⟨_, hR⟩ => hR' fun j => by have := hR ⟨j.1, (mem_sdiff.mp j.2).1⟩; simpa [(mem_sdiff.mp j.2).2] using this),
        if_neg (fun h => hR' h.2), mul_zero, zero_mul]
    · rw [if_neg (fun h => hB h.1), if_neg (fun h => hB h.1), mul_zero, zero_mul]
    · rw [if_neg (fun h => hB h.1), if_neg (fun h => hB h.1), mul_zero, zero_mul]
  haveI : IsProbabilityMeasure axisMeasure := by
    have : IsProbabilityMeasure gauss4 := inferInstance
    infer_instance
  have hgate := SingleData.gates (M := M) axisMeasure sphereAxisLaw (haarGate EdgeSpace)
    m hQpos hQM V (absorbRotation_measurable eqvQ) blochDir_measurable T
    (fun z s => residEntry_stat i_tgt B R z.1 (combR z.2 s)) cF aF bF hT_born
  -- Identify the three sums in `hgate` with `residErr`
  have hnorm_eq : ∀ u, (∑ z : Z, tableNorm (T u z)) = residErr i_tgt B R ∅ u := by
    intro u; rw [residErr_empty_eq, Fintype.sum_prod_type]
    apply sum_congr rfl; intro zB _
    let eqvR : ((↥R' → Bool) × Bits m) ≃ (↥R → Bool) :=
      { toFun := fun ⟨zR', s⟩ => combR zR' s
        invFun := fun zR => (fun j => zR ⟨j.1, (mem_sdiff.mp j.2).1⟩, fun k => zR ⟨(eqvQ k).1, hQR (eqvQ k).2⟩)
        left_inv := fun ⟨zR', s⟩ => Prod.ext
          (funext fun j => by simp [combR, (mem_sdiff.mp j.2).2])
          (funext fun k => by simp [combR, (eqvQ k).2])
        right_inv := fun zR => funext fun j => by by_cases h : j.1 ∈ Q <;> simp [combR, h] }
    simp only [tableNorm, ← Fintype.sum_prod_type']
    exact Equiv.sum_comp eqvR (fun zR => |residEntry i_tgt B R u zB zR|)
  have hall_eq : ∀ u, (∑ z : Z, eraseAll (T u z)) = residErr i_tgt B R Q u := by
    intro u; rw [residErr, Fintype.sum_prod_type]
    apply sum_congr rfl; intro zB _
    apply sum_congr rfl; intro zR' _
    simp only [eraseAll, T]
    congr 1; rw [residErr_sum_subset i_tgt B R' R sdiff_subset u zB zR']
    let eqvB : Bits m ≃ (↥(R \ R') → Bool) :=
      { toFun := fun s j => s (eqvQ.symm ⟨j.1, by
          have := mem_sdiff.mp j.2; simp only [R', mem_sdiff, not_and, not_not] at this; exact this.2 this.1⟩)
        invFun := fun f k => f ⟨(eqvQ k).1, mem_sdiff.mpr ⟨hQR (eqvQ k).2, fun h => (mem_sdiff.mp h).2 (eqvQ k).2⟩⟩
        left_inv := fun s => funext fun k => by simp
        right_inv := fun f => funext fun j => by simp }
    rw [← Equiv.sum_comp eqvB]
    apply sum_congr rfl; intro s _
    congr 1; funext j; by_cases h : j.1 ∈ Q
    · simp [combR, R', h, eqvB]
    · simp [combR, R', h, j.2]
  have hone_eq : ∀ (k : Fin m) u, (∑ z : Z, eraseOne (T u z) k) =
      residErr i_tgt B R {(eqvQ k).1} u := by
    intro k u; rw [residErr, Fintype.sum_prod_type]
    apply sum_congr rfl; intro zB _
    let Rk : Finset (Site L) := R \ {(eqvQ k).1}
    let eqvK : (↥Rk → Bool) × Bool ≃ (↥R' → Bool) × Bits m :=
      { toFun := fun ⟨zK, bk⟩ =>
          (fun j => zK ⟨j.1, mem_sdiff.mpr ⟨(mem_sdiff.mp j.2).1, fun h =>
              (mem_sdiff.mp j.2).2 (mem_singleton.mp h ▸ (eqvQ k).2)⟩⟩,
           fun l => if hl : l = k then bk
             else zK ⟨(eqvQ l).1, mem_sdiff.mpr ⟨hQR (eqvQ l).2, fun h =>
               hl (eqvQ.injective (Subtype.ext (mem_singleton.mp h)))⟩⟩)
        invFun := fun ⟨zR', s⟩ =>
          (fun j => combR zR' s ⟨j.1, (mem_sdiff.mp j.2).1⟩, s k)
        left_inv := fun ⟨zK, bk⟩ => Prod.ext
          (funext fun j => by
            by_cases hq : j.1 ∈ Q
            · have hne : eqvQ.symm ⟨j.1, hq⟩ ≠ k := fun h => by
                have := congrArg (fun l => (eqvQ l).1) h
                simp only [Equiv.apply_symm_apply] at this
                exact (mem_sdiff.mp j.2).2 (mem_singleton.mpr this)
              simp [combR, hq, hne]
            · simp [combR, hq])
          (by simp)
        right_inv := fun ⟨zR', s⟩ => Prod.ext
          (funext fun j => by simp [combR, (mem_sdiff.mp j.2).2])
          (funext fun l => by by_cases hl : l = k <;> simp [combR, (eqvQ l).2, hl]) }
    have hsum_er : (∑ zR' : ↥R' → Bool, eraseOne (T u (zB, zR')) k) =
        ∑ zK : ↥Rk → Bool, ∑ bk : Bool,
          |(T u (zB, (eqvK (zK, bk)).1) (eqvK (zK, bk)).2 +
            T u (zB, (eqvK (zK, bk)).1) (toggle k (eqvK (zK, bk)).2)) / 2| := by
      simp only [eraseOne]
      rw [← Fintype.sum_prod_type' (fun zR' s => |(T u (zB, zR') s + T u (zB, zR') (toggle k s)) / 2|),
        ← Equiv.sum_comp eqvK, Fintype.sum_prod_type]
    rw [hsum_er]
    apply sum_congr rfl; intro zK _
    have hpair : ∀ bk : Bool,
        T u (zB, (eqvK (zK, bk)).1) (eqvK (zK, bk)).2 +
        T u (zB, (eqvK (zK, bk)).1) (toggle k (eqvK (zK, bk)).2) =
        residEntry i_tgt B Rk u zB zK := by
      intro bk
      rw [residErr_sum_subset i_tgt B Rk R sdiff_subset u zB zK]
      let e1 : Bool ≃ (↥(R \ Rk) → Bool) :=
        { toFun := fun b _ => b
          invFun := fun f => f ⟨(eqvQ k).1, mem_sdiff.mpr ⟨hQR (eqvQ k).2, fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun j => by
            have hj : j.1 = (eqvQ k).1 := by
              have := mem_sdiff.mp j.2; simp only [Rk, mem_sdiff, mem_singleton, not_and, not_not] at this
              exact this.2 this.1
            exact congrArg f (Subtype.ext hj.symm) }
      rw [← Equiv.sum_comp e1, Fintype.sum_bool]
      have harg : ∀ b : Bool,
          combR (eqvK (zK, bk)).1 (Function.update (eqvK (zK, bk)).2 k b) =
          fun j : ↥R => if h : j.1 ∈ Rk then zK ⟨j.1, h⟩ else e1 b ⟨j.1, mem_sdiff.mpr ⟨j.2, h⟩⟩ := by
        intro b; funext j
        by_cases hjk : j.1 = (eqvQ k).1
        · have hjQ : j.1 ∈ Q := hjk ▸ (eqvQ k).2
          have hjn : j.1 ∉ Rk := fun h => (mem_sdiff.mp h).2 (mem_singleton.mpr hjk)
          have hsym : eqvQ.symm ⟨j.1, hjQ⟩ = k := eqvQ.injective (Subtype.ext (by simpa using hjk))
          simp only [combR, dif_pos hjQ, dif_neg hjn, e1, Equiv.coe_fn_mk]
          have h1 : eqvQ.symm ⟨j.1, hjQ⟩ = k := hsym
          rw [show eqvQ.symm ⟨j.1, hjQ⟩ = k from h1, Function.update_self]
        · have hjR : j.1 ∈ Rk := mem_sdiff.mpr ⟨j.2, fun h => hjk (mem_singleton.mp h)⟩
          simp only [dif_pos hjR]
          by_cases hjQ : j.1 ∈ Q
          · have hsym : eqvQ.symm ⟨j.1, hjQ⟩ ≠ k := fun h => hjk (by
              have := congrArg (fun l => (eqvQ l).1) h; simpa using this)
            simp only [combR, dif_pos hjQ]
            rw [Function.update_of_ne hsym]
            simp only [eqvK, Equiv.coe_fn_mk, dif_neg hsym]
            have hval : (eqvQ (eqvQ.symm ⟨j.1, hjQ⟩)).1 = j.1 :=
              congrArg (fun a : ↥Q => a.1) (Equiv.apply_symm_apply eqvQ ⟨j.1, hjQ⟩)
            exact congrArg zK (Subtype.ext hval)
          · simp [combR, hjQ, eqvK]
      have hsame_self : (eqvK (zK, bk)).2 = Function.update (eqvK (zK, bk)).2 k bk := by
        funext l; by_cases hl : l = k
        · subst hl; simp [eqvK]
        · simp [hl]
      have htog : toggle k (eqvK (zK, bk)).2 = Function.update (eqvK (zK, bk)).2 k (!bk) := by
        simp [toggle, eqvK]
      dsimp only [T]
      rw [htog]
      conv_lhs => arg 1; rw [hsame_self]
      rw [harg bk, harg (!bk)]
      cases bk
      · exact add_comm _ _
      · rfl
    simp only [hpair, Fintype.sum_bool, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  simp_rw [hone_eq, hnorm_eq, hall_eq] at hgate
  exact hgate

end
end FinalLayer.Repaired
