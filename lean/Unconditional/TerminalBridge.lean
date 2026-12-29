import Unconditional.TerminalCircuit
import Unconditional.Defects

/-! Connects the isolated terminal subcircuit and per-rectangle `BoxSchedule`
witnesses directly to `LayerEndpoint` (both `r = 0` and `r ≥ 1`), completing
the circuit-to-swap-flow reduction of SM Sec. III. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section

/-! ### 1. Configuration splitting and conditional amplitude evaluation -/

def combineCfg {V : Type} [DecidableEq V] [Fintype V] (A : Finset V)
    (x : Config ↥A) (a : Config ↥Aᶜ) : Config V :=
  fun v => if h : v ∈ A then x ⟨v, h⟩ else a ⟨v, mem_compl.mpr h⟩

def cfgSplitEquiv {V : Type} [DecidableEq V] [Fintype V] (A : Finset V) :
    (Config ↥A × Config ↥Aᶜ) ≃ Config V where
  toFun p := combineCfg A p.1 p.2
  invFun c := (fun v => c v.1, fun w => c w.1)
  left_inv p := by
    apply Prod.ext
    · funext v; simp [combineCfg, v.2]
    · funext w; simp [combineCfg, mem_compl.mp w.2]
  right_inv c := by
    funext v; by_cases h : v ∈ A <;> simp [combineCfg, h]

private theorem applyGate2_combineCfg {V : Type} [DecidableEq V] [Fintype V] (A : Finset V)
    (e : ↥A × ↥A) (U : Gate EdgeSpace) (φ : Config V → ℂ)
    (x : Config ↥A) (a : Config ↥Aᶜ) :
    applyGate2 (e.1.1, e.2.1) U φ (combineCfg A x a) =
      applyGate2 e U (fun y => φ (combineCfg A y a)) x := by
  simp only [applyGate2, combineCfg, e.1.2, e.2.2, ↓reduceDIte]
  apply sum_congr rfl; intro ab _
  congr 2; funext v
  by_cases h1 : v = e.1.1
  · subst h1; simp [combineCfg, setPair, e.1.2]
  · by_cases h2 : v = e.2.1
    · subst h2; simp [combineCfg, setPair, h1, e.2.2, show e.2 ≠ e.1 from fun h => h1 (congrArg Subtype.val h)]
    · by_cases hv : v ∈ A
      · have n1 : (⟨v, hv⟩ : ↥A) ≠ e.1 := fun h => h1 (congrArg Subtype.val h)
        have n2 : (⟨v, hv⟩ : ↥A) ≠ e.2 := fun h => h2 (congrArg Subtype.val h)
        simp [combineCfg, setPair, h1, h2, hv, n1, n2]
      · simp [combineCfg, setPair, h1, h2, hv]

private theorem applyGateList_combineCfg {V : Type} [DecidableEq V] [Fintype V] (A : Finset V)
    (l : List ((↥A × ↥A) × Gate EdgeSpace)) (φ : Config V → ℂ)
    (x : Config ↥A) (a : Config ↥Aᶜ) :
    applyGateList (l.map fun p => ((p.1.1.1, p.1.2.1), p.2)) φ (combineCfg A x a) =
      applyGateList l (fun y => φ (combineCfg A y a)) x := by
  induction l generalizing φ x with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, applyGateList]
    rw [ih (applyGate2 (hd.1.1.1, hd.1.2.1) hd.2 φ) x]
    congr 1; funext y
    exact applyGate2_combineCfg A hd.1 hd.2 φ y a

private theorem applyGateList_scale {V : Type} [DecidableEq V]
    (l : List ((V × V) × Gate EdgeSpace)) (c : ℂ) (φ : Config V → ℂ) :
    applyGateList l (fun y => c * φ y) = fun y => c * applyGateList l φ y := by
  induction l generalizing φ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [applyGateList]
    have h1 : applyGate2 hd.1 hd.2 (fun y => c * φ y) = fun y => c * applyGate2 hd.1 hd.2 φ y := by
      funext y; simp only [applyGate2, Finset.mul_sum]; apply sum_congr rfl; intro _ _; ring
    rw [h1, ih]

private theorem applyGateList_zero {V : Type} [DecidableEq V]
    (l : List ((V × V) × Gate EdgeSpace)) :
    applyGateList l (fun _ => 0) = fun _ => 0 := by
  have h := applyGateList_scale l 0 (fun _ => 0)
  simpa using h

theorem form_reduced_zWord_re {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (ψ : Config V → A → ℂ) (z : A → ℝ) (S : Finset V) :
    (form (reduced ψ z) (zWord S)).re =
      ∑ x, ∑ a, ‖ψ x a‖ ^ 2 * z a * ∏ v ∈ S, signBit (qubitToBit (x v)) := by
  have hstr : ∀ x y : Config V, stringEntry (zWord S) x y =
      if x = y then ((∏ v ∈ S, signBit (qubitToBit (x v)) : ℝ) : ℂ) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl, stringEntry]
      have hf : ∀ v : V, pauli (zWord S v) (x v) (x v) =
          if v ∈ S then ((signBit (qubitToBit (x v)) : ℝ) : ℂ) else 1 := by
        intro v; by_cases hv : v ∈ S
        · simp only [if_pos hv, zWord]; generalize x v = a; fin_cases a <;> simp [pauli, qubitToBit, signBit]
        · simp only [if_neg hv, zWord, pauli_zero, Matrix.one_apply_eq]
      simp_rw [hf, Finset.prod_ite, filter_mem_eq_inter, univ_inter, prod_const_one, mul_one,
        Complex.ofReal_prod]
    · rw [if_neg hxy, stringEntry]
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hxy
      apply Finset.prod_eq_zero (mem_univ v)
      by_cases hvs : v ∈ S
      · simp only [zWord, if_pos hvs]
        generalize ha : x v = a; generalize hb : y v = b
        fin_cases a <;> fin_cases b <;> simp_all [pauli]
      · simp only [zWord, if_neg hvs, pauli_zero, Matrix.one_apply, if_neg hv]
  unfold form reduced
  rw [Complex.re_sum]
  apply sum_congr rfl; intro x _
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.of_apply, hstr x x, ↓reduceIte, Finset.sum_mul, Complex.re_sum]
    apply sum_congr rfl; intro a _
    have hc : star (ψ x a) * ψ x a = ((‖ψ x a‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro y _ hy; simp [hstr x y, hy.symm]
  · intro h; exact absurd (mem_univ _) h

/-! ### 2. Factorization of `localWeight` and `cone` onto a single rectangle -/

theorem swapFlow_support {V : Type} [DecidableEq V] [Fintype V]
    (R : Finset V) (U : Finset V) (hU : U ⊆ R)
    (e : ℕ → Option (V × V)) (he : ∀ j, ∀ p, e j = some p → p.1 ∈ R ∧ p.2 ∈ R)
    (t : ℕ) (S : Finset V) (hS : ¬ S ⊆ R) :
    swapFlow U e t S = 0 := by
  induction t generalizing S with
  | zero =>
    rw [swapFlow, seed_value, if_neg (fun h => hS (h.trans hU))]
  | succ t ih =>
    rw [swapFlow]
    apply Finset.sum_eq_zero; intro T _
    by_cases hT : T ⊆ R
    · have h0 : optLabelWeight (e t) T S = 0 := by
        cases het : e t with
        | none =>
          simp only [optLabelWeight]
          exact if_neg (fun h => hS (by rwa [← h]))
        | some p =>
          have ⟨h1, h2⟩ := he t p het
          simp only [optLabelWeight, labelWeight, moveSwap]
          by_cases hsame : p.1 ∈ T ↔ p.2 ∈ T
          · rw [if_pos hsame, if_neg (fun h => hS (by rwa [← h]))]
          · rw [if_neg hsame]
            have hc : clearEdge p T ≠ S := fun h => hS (h ▸ (erase_subset _ _).trans ((erase_subset _ _).trans hT))
            have hf : fillEdge p T ≠ S := fun h => hS (h ▸ insert_subset h1 (insert_subset h2 hT))
            simp [hc, hf]
      rw [h0, mul_zero]
    · rw [ih T hT, zero_mul]

private theorem localWeight_congr {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}
    (tag : V → Fin r) (U : Finset V) (e₁ e₂ : ℕ → Option (V × V)) (k : ℕ)
    (he : ∀ j < k, e₁ j = e₂ j) (i : Fin r) (S : Piece tag i) :
    localWeight tag U e₁ k i S = localWeight tag U e₂ k i S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [localWeight, he k (Nat.lt_succ_self k)]
    exact sum_congr rfl fun T _ => congrArg (· * _) (ih (fun j hj => he j (Nat.lt_succ_of_lt hj)) T)

theorem swapFlow_congr {V : Type} [DecidableEq V] [Fintype V]
    (U : Finset V) (e₁ e₂ : ℕ → Option (V × V)) (k : ℕ)
    (he : ∀ j < k, e₁ j = e₂ j) (S : Finset V) :
    swapFlow U e₁ k S = swapFlow U e₂ k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [swapFlow, he k (Nat.lt_succ_self k)]
    exact sum_congr rfl fun T _ => congrArg (· * _) (ih (fun j hj => he j (Nat.lt_succ_of_lt hj)) T)

theorem cone_congr {V : Type}
    (E₁ E₂ : ℕ → Matching V) (A : Set V) (k : ℕ) (hE : ∀ j < k, E₁ j = E₂ j) :
    cone E₁ A k = cone E₂ A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cone, hE k (Nat.lt_succ_self k), ih (fun j hj => hE j (Nat.lt_succ_of_lt hj))]

private theorem localWeight_filter_list {V : Type} [DecidableEq V] [Fintype V] {r : ℕ}
    (tag : V → Fin r) (U : Finset V) (i : Fin r)
    (l : List (V × V)) (hins : ∀ p ∈ l, tag p.1 = tag p.2) (S : Piece tag i) :
    localWeight tag U (fun j => l[j]?) l.length i S =
      swapFlow (U ∩ region tag i)
        (fun j => (l.filter fun p => decide (tag p.1 = i))[j]?)
        (l.filter fun p => decide (tag p.1 = i)).length S.val := by
  induction l using List.reverseRecOn generalizing S with
  | nil =>
    simp only [List.length_nil, localWeight, swapFlow, List.filter_nil, partSeed, seed_value]
    have hss : S.val ⊆ region tag i := mem_powerset.mp S.2
    by_cases hSU : S.val ⊆ U
    · rw [if_pos (subset_inter hSU hss)]
      have hterm : ∀ x ∈ region tag i, factorSeed (color U x) (color S.val x) =
          if x ∈ U ∩ region tag i then (2 / 3 : ℝ) else 1 := by
        intro x hx; by_cases hxU : x ∈ U
        · simp [factorSeed, color, hxU, hx]
        · simp [factorSeed, color, hxU, show x ∉ S.val from fun h => hxU (hSU h)]
      rw [prod_congr rfl hterm, Finset.prod_ite, prod_const, prod_const_one, mul_one]
      congr 1; exact congrArg card (by ext x; simp only [mem_filter, mem_inter]; tauto)
    · rw [if_neg (fun h => hSU (h.trans inter_subset_left))]
      obtain ⟨x, hxS, hxU⟩ := not_subset.mp hSU
      exact Finset.prod_eq_zero (hss hxS) (by simp [factorSeed, color, hxU, hxS])
  | append_singleton prev p ih =>
    have hprev_ins : ∀ q ∈ prev, tag q.1 = tag q.2 := fun q hq => hins q (List.mem_append_left _ hq)
    have hp_ins : tag p.1 = tag p.2 := hins p (by simp)
    have hlen : (prev ++ [p]).length = prev.length + 1 := by simp
    rw [hlen, localWeight]
    have hlast : (prev ++ [p])[prev.length]? = some p := by simp
    have hpref : ∀ T, localWeight tag U (fun j => (prev ++ [p])[j]?) prev.length i T =
        localWeight tag U (fun j => prev[j]?) prev.length i T :=
      fun T => localWeight_congr tag U _ _ prev.length
        (fun j hj => by rw [List.getElem?_append_left hj]) i T
    rw [hlast]
    simp_rw [hpref, ih hprev_ins]
    by_cases hpi : tag p.1 = i
    · have hf : (prev ++ [p]).filter (fun q => decide (tag q.1 = i)) =
          prev.filter (fun q => decide (tag q.1 = i)) ++ [p] := by simp [hpi]
      rw [hf, List.length_append, List.length_singleton, swapFlow]
      have hflast : (prev.filter (fun q => decide (tag q.1 = i)) ++ [p])[
          (prev.filter (fun q => decide (tag q.1 = i))).length]? = some p := by simp
      rw [hflast]
      have hfpref : ∀ T, swapFlow (U ∩ region tag i)
            (fun j => (prev.filter (fun q => decide (tag q.1 = i)) ++ [p])[j]?)
            (prev.filter (fun q => decide (tag q.1 = i))).length T =
          swapFlow (U ∩ region tag i)
            (fun j => (prev.filter (fun q => decide (tag q.1 = i)))[j]?)
            (prev.filter (fun q => decide (tag q.1 = i))).length T :=
        fun T => swapFlow_congr _ _ _ _ (fun j hj => by rw [List.getElem?_append_left hj]) T
      simp_rw [hfpref, optPartKernel, partKernel, if_pos hpi.symm, optLabelWeight]
      rw [Finset.sum_coe_sort (region tag i).powerset (fun T =>
        swapFlow (U ∩ region tag i)
          (fun j => (prev.filter (fun q => decide (tag q.1 = i)))[j]?)
          (prev.filter (fun q => decide (tag q.1 = i))).length T * labelWeight p T S.val)]
      refine Finset.sum_subset (subset_univ (region tag i).powerset) fun T _ hT => ?_
      have hT' : ¬ T ⊆ region tag i := fun h => hT (mem_powerset.mpr h)
      rw [swapFlow_support (region tag i) (U ∩ region tag i) inter_subset_right _
        (fun j q hq => by
          have hm := List.mem_filter.mp (List.mem_of_getElem? hq)
          have hti : tag q.1 = i := of_decide_eq_true hm.2
          exact ⟨mem_filter.mpr ⟨mem_univ _, hti⟩,
            mem_filter.mpr ⟨mem_univ _, (hprev_ins q hm.1).symm.trans hti⟩⟩) _ T hT', zero_mul]
    · have hf : (prev ++ [p]).filter (fun q => decide (tag q.1 = i)) =
          prev.filter (fun q => decide (tag q.1 = i)) := by simp [hpi]
      rw [hf]
      have hterm : ∀ T : Piece tag i, optPartKernel tag (some p) i T S = if T = S then 1 else 0 :=
        fun T => by simp [optPartKernel, partKernel, Ne.symm hpi]
      simp_rw [hterm]
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hT; simp [hT]
      · intro h; exact absurd (mem_univ _) h

theorem swapFlow_image_val {V : Type} [DecidableEq V] [Fintype V]
    (R : Finset V) (U : Finset ↥R) (l : List (↥R × ↥R)) (S : Finset V) :
    swapFlow (U.image Subtype.val)
      (fun j => (l.map fun p => (p.1.1, p.2.1))[j]?) l.length S =
    if _ : S ⊆ R then swapFlow U (fun j => l[j]?) l.length
      (S.preimage Subtype.val (Subtype.val_injective.injOn)) else 0 := by
  induction l using List.reverseRecOn generalizing S with
  | nil =>
    simp only [List.map_nil, List.length_nil, swapFlow, seed_value]
    by_cases hR : S ⊆ R
    · rw [dif_pos hR]
      have hiff : S ⊆ U.image Subtype.val ↔
          S.preimage Subtype.val Subtype.val_injective.injOn ⊆ U := by
        constructor
        · intro h x hx; obtain ⟨y, hy, hyx⟩ := mem_image.mp (h (mem_preimage.mp hx))
          rwa [Subtype.ext hyx.symm]
        · intro h v hv; exact mem_image.mpr ⟨⟨v, hR hv⟩, h (mem_preimage.mpr hv), rfl⟩
      simp only [hiff, Finset.card_image_of_injective U Subtype.val_injective]
    · rw [dif_neg hR, if_neg (fun h => hR fun v hv => by
        obtain ⟨y, _, rfl⟩ := mem_image.mp (h hv); exact y.2)]
  | append_singleton prev p ih =>
    have hlen : (prev ++ [p]).length = prev.length + 1 := by simp
    rw [hlen, List.map_append, List.map_singleton, swapFlow]
    have hpref : ∀ T, swapFlow (U.image Subtype.val)
          (fun j => (prev.map (fun q => (q.1.1, q.2.1)) ++ [(p.1.1, p.2.1)])[j]?) prev.length T =
        swapFlow (U.image Subtype.val) (fun j => (prev.map fun q => (q.1.1, q.2.1))[j]?) prev.length T :=
      fun T => swapFlow_congr _ _ _ _ (fun j hj => by
        rw [List.getElem?_append_left (by simpa using hj)]) T
    have hlast : (prev.map (fun q => (q.1.1, q.2.1)) ++ [(p.1.1, p.2.1)])[prev.length]? =
        some (p.1.1, p.2.1) := by
      have : prev.length = (prev.map fun q : ↥R × ↥R => (q.1.1, q.2.1)).length := by simp
      conv_lhs => rw [this]
      exact List.getElem?_concat_length
    rw [hlast]
    simp_rw [hpref, ih]
    by_cases hR : S ⊆ R
    · rw [dif_pos hR, swapFlow]
      have hpref2 : ∀ T, swapFlow U (fun j => (prev ++ [p])[j]?) prev.length T =
          swapFlow U (fun j => prev[j]?) prev.length T :=
        fun T => swapFlow_congr _ _ _ _ (fun j hj => by rw [List.getElem?_append_left hj]) T
      have hlast2 : (prev ++ [p])[prev.length]? = some p := by simp
      rw [hlast2]; simp_rw [hpref2]
      rw [show (∑ T : Finset V, (if h : T ⊆ R then swapFlow U (fun j => prev[j]?) prev.length
            (T.preimage Subtype.val Subtype.val_injective.injOn) else 0) *
            optLabelWeight (some (p.1.1, p.2.1)) T S) =
          ∑ T' : Finset ↥R, swapFlow U (fun j => prev[j]?) prev.length T' *
            optLabelWeight (some (p.1.1, p.2.1)) (T'.image Subtype.val) S by
        have hsub_sum : (∑ T : Finset V, (if h : T ⊆ R then swapFlow U (fun j => prev[j]?) prev.length
              (T.preimage Subtype.val Subtype.val_injective.injOn) else 0) *
              optLabelWeight (some (p.1.1, p.2.1)) T S) =
            ∑ T ∈ R.powerset, swapFlow U (fun j => prev[j]?) prev.length
              (T.preimage Subtype.val Subtype.val_injective.injOn) *
              optLabelWeight (some (p.1.1, p.2.1)) T S := by
          symm
          rw [← Finset.sum_subset (subset_univ R.powerset) (fun T _ hT => by
            rw [dif_neg (fun h => hT (mem_powerset.mpr h)), zero_mul])]
          exact sum_congr rfl fun T hT => by rw [dif_pos (mem_powerset.mp hT)]
        rw [hsub_sum]
        refine Finset.sum_nbij' (fun T => T.preimage Subtype.val Subtype.val_injective.injOn)
          (Finset.image Subtype.val) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro T' _; exact mem_powerset.mpr fun v hv => by
            obtain ⟨a, _, rfl⟩ := mem_image.mp hv; exact a.2
        · intro T hT; ext v
          simp only [mem_image, mem_preimage, Subtype.exists]
          exact ⟨fun ⟨_, _, hv, rfl⟩ => hv, fun hv => ⟨v, mem_powerset.mp hT hv, hv, rfl⟩⟩
        · intro T' _; ext a; simp
        · intro T hT
          congr 2; ext v
          simp only [mem_image, mem_preimage, Subtype.exists]
          exact ⟨fun hv => ⟨v, mem_powerset.mp hT hv, hv, rfl⟩, fun ⟨_, _, hv, rfl⟩ => hv⟩]
      apply sum_congr rfl; intro T' _
      congr 1
      let S' : Finset ↥R := S.preimage Subtype.val Subtype.val_injective.injOn
      have himg_eq : ∀ A : Finset ↥R, (A.image Subtype.val = S) ↔ (A = S') := by
        intro A; constructor
        · intro h; subst h; ext a; simp [S']
        · intro h; subst h; ext v; simp only [S', mem_image, mem_preimage]
          exact ⟨fun ⟨a, ha, hav⟩ => by subst hav; exact ha, fun hv => ⟨⟨v, hR hv⟩, hv, rfl⟩⟩
      have hcl : clearEdge (p.1.1, p.2.1) (T'.image Subtype.val) = (clearEdge p T').image Subtype.val := by
        ext v; simp only [clearEdge, mem_erase, mem_image, Subtype.exists]
        constructor
        · rintro ⟨h2, h1, a, ha, haT, rfl⟩
          exact ⟨a, ha, ⟨fun h => h2 (congrArg Subtype.val h), fun h => h1 (congrArg Subtype.val h), haT⟩, rfl⟩
        · rintro ⟨a, ha, ⟨h2, h1, haT⟩, rfl⟩
          exact ⟨fun h => h2 (Subtype.ext h), fun h => h1 (Subtype.ext h), a, ha, haT, rfl⟩
      have hfl : fillEdge (p.1.1, p.2.1) (T'.image Subtype.val) = (fillEdge p T').image Subtype.val := by
        ext v; simp [fillEdge]
      have hm1 : p.1.1 ∈ T'.image Subtype.val ↔ p.1 ∈ T' := by simp
      have hm2 : p.2.1 ∈ T'.image Subtype.val ↔ p.2 ∈ T' := by simp
      simp only [optLabelWeight, labelWeight, moveSwap, hm1, hm2, hcl, hfl, himg_eq]; rfl
    · rw [dif_neg hR]
      apply Finset.sum_eq_zero; intro T _
      split_ifs with hT
      · have h0 : optLabelWeight (some (p.1.1, p.2.1)) T S = 0 := by
          simp only [optLabelWeight, labelWeight, moveSwap]
          by_cases hsame : p.1.1 ∈ T ↔ p.2.1 ∈ T
          · rw [if_pos hsame, if_neg (fun h => hR (by rwa [← h]))]
          · rw [if_neg hsame]
            have hc : clearEdge (p.1.1, p.2.1) T ≠ S :=
              fun h => hR (h ▸ (erase_subset _ _).trans ((erase_subset _ _).trans hT))
            have hf : fillEdge (p.1.1, p.2.1) T ≠ S :=
              fun h => hR (h ▸ insert_subset p.1.2 (insert_subset p.2.2 hT))
            simp [hc, hf]
        rw [h0, mul_zero]
      · rw [zero_mul]

private theorem cone_filter_image {V : Type} [DecidableEq V] {r : ℕ}
    (R : Finset V) (tag : ↥R → Fin r) (i : Fin r) (A : Set ↥R)
    (hA : ∀ x ∈ A, tag x = i) (l : List (↥R × ↥R)) (hins : ∀ p ∈ l, tag p.1 = tag p.2) :
    Subtype.val '' cone (fun j => optMatching l[j]?) A l.length =
      cone (fun j => optMatching ((l.filter fun p => decide (tag p.1 = i)).map fun p => (p.1.1, p.2.1))[j]?)
        (Subtype.val '' A) (l.filter fun p => decide (tag p.1 = i)).length := by
  induction l using List.reverseRecOn with
  | nil => simp [cone]
  | append_singleton prev p ih =>
    have hprev_ins : ∀ q ∈ prev, tag q.1 = tag q.2 := fun q hq => hins q (List.mem_append_left _ hq)
    have hp_ins : tag p.1 = tag p.2 := hins p (by simp)
    have hlen : (prev ++ [p]).length = prev.length + 1 := by simp
    rw [hlen, cone]
    have hlast : (prev ++ [p])[prev.length]? = some p := by simp
    have hpref : cone (fun j => optMatching (prev ++ [p])[j]?) A prev.length =
        cone (fun j => optMatching prev[j]?) A prev.length :=
      cone_congr _ _ _ _ (fun j hj => by rw [List.getElem?_append_left hj])
    rw [hlast, hpref, optMatching]
    by_cases hpi : tag p.1 = i
    · have hf : ((prev ++ [p]).filter fun q => decide (tag q.1 = i)) =
          prev.filter (fun q => decide (tag q.1 = i)) ++ [p] := by simp [hpi]
      rw [hf, List.map_append, List.map_singleton, List.length_append, List.length_singleton, cone]
      set lf := prev.filter fun q => decide (tag q.1 = i)
      have hflast : (lf.map (fun q => (q.1.1, q.2.1)) ++ [(p.1.1, p.2.1)])[lf.length]? =
          some (p.1.1, p.2.1) := by
        have : lf.length = (lf.map fun q : ↥R × ↥R => (q.1.1, q.2.1)).length := by simp
        conv_lhs => rw [this]; exact List.getElem?_concat_length
      have hfpref : cone (fun j => optMatching (lf.map (fun q => (q.1.1, q.2.1)) ++ [(p.1.1, p.2.1)])[j]?)
            (Subtype.val '' A) lf.length =
          cone (fun j => optMatching (lf.map fun q => (q.1.1, q.2.1))[j]?) (Subtype.val '' A) lf.length :=
        cone_congr _ _ _ _ (fun j hj => by rw [List.getElem?_append_left (by simpa using hj)])
      rw [hflast, hfpref, ← ih hprev_ins, optMatching]
      ext v; simp only [Set.mem_image, Set.mem_setOf_eq, nearby, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
        refine ⟨x.1, ⟨x, hx, rfl⟩, ?_⟩
        rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rintro ⟨u, ⟨x, hx, rfl⟩, huv⟩
        rcases huv with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨x, ⟨x, hx, Or.inl rfl⟩, h0⟩
        · exact ⟨p.2, ⟨x, hx, Or.inr (Or.inl (Prod.ext (Subtype.ext h1) rfl))⟩, h2.symm⟩
        · exact ⟨p.1, ⟨x, hx, Or.inr (Or.inr (Prod.ext rfl (Subtype.ext h2)))⟩, h1.symm⟩
    · have hf : ((prev ++ [p]).filter fun q => decide (tag q.1 = i)) =
          prev.filter (fun q => decide (tag q.1 = i)) := by simp [hpi]
      rw [hf, ← ih hprev_ins]
      have hsame : {y | ∃ x ∈ cone (fun j => optMatching prev[j]?) A prev.length, nearby {p} x y} =
          cone (fun j => optMatching prev[j]?) A prev.length := by
        ext y; simp only [Set.mem_setOf_eq, nearby, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hx, rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hx
          · exfalso; apply hpi
            exact cone_tag tag (fun j => optMatching prev[j]?) prev.length (fun j _ q hq => by
              cases he : prev[j]? with
              | none => simp only [he, optMatching, not_mem_empty] at hq
              | some q' =>
                simp only [he, optMatching, mem_singleton] at hq
                exact hq ▸ hprev_ins q' (List.mem_of_getElem? he)) i A hA x hx
          · exfalso; apply hpi; rw [hp_ins]
            exact cone_tag tag (fun j => optMatching prev[j]?) prev.length (fun j _ q hq => by
              cases he : prev[j]? with
              | none => simp only [he, optMatching, not_mem_empty] at hq
              | some q' =>
                simp only [he, optMatching, mem_singleton] at hq
                exact hq ▸ hprev_ins q' (List.mem_of_getElem? he)) i A hA x hx
        · intro hy; exact ⟨y, hy, Or.inl rfl⟩
      rw [hsame]

/-! ### 3. Zero-rectangle and general multi-rectangle `LayerEndpoint` -/

/-- Exact `LayerEndpoint` for `r = 0` using the non-vacuous `LayerInput 0 loss 1`. -/
theorem layerEndpoint_zero {L d : ℕ} (Y : Finset (Site L))
    (Ucells Tocc : Finset Point) (i₀ j₀ : ↥Y) (loss : ℝ)
    (s : Finset ↥Y → ℝ)
    (hs : s = (fun _ => 1) ∨ s = walshSign j₀ ∨ s = walshSign i₀ ∨
      s = fun S => walshSign i₀ S * walshSign j₀ S)
    (hT : Tocc ⊆ Ucells) :
    let ν := (circuitMeasure L d).prod (uniformBits ↥Y)
    let m : CircuitSpace L d × (↥Y → Bool) → Finset ↥Y → ℝ :=
      fun u => signedWalsh (marginalBorn Y u.1) u.2
    let F : Finset ↥Y → Finset Point := fun S => (S.image fun i => siteCell L d i.1) ∩ Ucells
    LayerEndpoint ν (value m F Tocc s) Ucells.card 0 loss := by
  intro ν m F
  have hfl := signedWalsh_flipLaw (L := L) (d := d) Y
  let xs : List (Finset ↥Y × Bool) := Ucells.toList.map fun c =>
    (univ.filter fun i : ↥Y => siteCell L d i.1 = c, decide (c ∈ Tocc))
  have hlen : xs.length ≤ Ucells.card := by simp [xs]
  have hct : ∀ (m' : CircuitSpace L d × (↥Y → Bool) → Finset ↥Y → ℝ) (cs : List Point) u S,
      cellTests m' (cs.map fun c => (univ.filter fun i : ↥Y => siteCell L d i.1 = c,
        decide (c ∈ Tocc))) u S =
      if ∀ c ∈ cs, (c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1) then m' u S else 0 := by
    intro m' cs; induction cs with
    | nil => intro u S; simp [cellTests]
    | cons c rest ih =>
      intro u S
      simp only [List.map_cons]
      have hdisj_iff : Disjoint (univ.filter fun i : ↥Y => siteCell L d i.1 = c) S ↔
          c ∉ S.image fun i : ↥Y => siteCell L d i.1 := by
        simp only [disjoint_left, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
        exact ⟨fun h i hi he => h he hi, fun h i he hi => h i hi he⟩
      by_cases hc : c ∈ Tocc
      · rw [decide_eq_true hc]
        dsimp only [cellTests, onCell, scaleCoeff]
        rw [ih u S]
        simp only [hdisj_iff, List.mem_cons, forall_eq_or_imp, hc, true_iff]
        by_cases hmem : c ∈ S.image fun i : ↥Y => siteCell L d i.1 <;>
          simp only [hmem, not_true_eq_false, not_false_eq_true, true_and, false_and, ↓reduceIte, mul_one, mul_zero]
      · rw [decide_eq_false hc]
        dsimp only [cellTests, offCell, scaleCoeff]
        rw [ih u S]
        simp only [hdisj_iff, List.mem_cons, forall_eq_or_imp, hc, false_iff]
        by_cases hmem : c ∈ S.image fun i : ↥Y => siteCell L d i.1 <;>
          simp only [hmem, not_true_eq_false, not_false_eq_true, true_and, false_and, ↓reduceIte, mul_one, mul_zero]
  have hrestrict : ∀ u S, cellTests m xs u S = restrictTo F Tocc (m u) S := by
    intro u S; rw [hct m Ucells.toList u S, restrictTo]
    have hiff : (∀ c ∈ Ucells.toList, c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1) ↔
        F S = Tocc := by
      simp only [Finset.mem_toList, Finset.ext_iff, F, mem_inter]
      constructor
      · intro h c; by_cases hcU : c ∈ Ucells
        · simp [hcU, (h c hcU).symm]
        · exact iff_of_false (fun a => hcU a.2) (fun a => hcU (hT a))
      · intro h c hcU; rw [← h c]; simp [hcU]
    by_cases h : ∀ c ∈ Ucells.toList, c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hcorner : corner (cellTests m xs) i₀ j₀ (value m F Tocc s) := by
    intro u
    have hval : ∀ s' : Finset ↥Y → ℝ,
        value m F Tocc s' u = series (scaleCoeff (cellTests m xs) s') u := by
      intro s'; unfold value series scaleCoeff
      exact sum_congr rfl fun S _ => by rw [hrestrict u S]
    rcases hs with rfl | rfl | rfl | rfl
    · left; unfold value series; exact sum_congr rfl fun S _ => by rw [hrestrict u S, mul_one]
    · exact Or.inr (Or.inr (Or.inl (hval (walshSign j₀))))
    · exact Or.inr (Or.inl (hval (walshSign i₀)))
    · right; right; right
      unfold value series switchBit scaleCoeff
      exact sum_congr rfl fun S _ => by rw [hrestrict u S, mul_assoc]
  have hint_g : Integrable (value m F Tocc s) ν := by
    refine stat_int (stat_sum fun S => stat_mul ?_ (stat_const (s S)))
    rw [show (fun u => restrictTo F Tocc (m u) S) = fun u => scaleCoeff m (fun T => if F T = Tocc then 1 else 0) u S by
      funext u; simp [restrictTo, scaleCoeff]]
    exact (flip_scaled hfl _).bounded S
  have havg_m : avgNorm ν m = 1 := by
    have hser : ∀ u : CircuitSpace L d × (↥Y → Bool),
        |series m u| = (2 : ℝ) ^ Fintype.card ↥Y * marginalBorn Y u.1 u.2 := by
      intro ⟨u, z⟩
      change |∑ S, signedWalsh (marginalBorn Y u) z S| = _
      rw [walsh_invert, abs_of_nonneg (mul_nonneg (by positivity) (marginalBorn_nonneg Y u z))]
    have hint_s : Integrable (fun u => |series m u|) ν := (stat_int (flip_stat hfl)).abs
    rw [avgNorm, integral_prod _ hint_s]
    simp_rw [hser, integral_uniformBits, ← Finset.mul_sum, marginalBorn_sum_one, mul_one,
      div_self (show (2 : ℝ) ^ Fintype.card ↥Y ≠ 0 by positivity)]
    simp
  let b : Unit → Finset Empty → ℝ := fun _ _ => 1
  have hfl_b : FlipLaw (Measure.dirac ()) b :=
    ⟨fun _ => stat_const 1, fun i => i.elim⟩
  have havg_b : avgNorm (Measure.dirac ()) b = 1 := by
    haveI : Unique (Finset Empty) := ⟨⟨∅⟩, fun S => by ext x; exact x.elim⟩
    simp [avgNorm, series, b]
  have hsq_b : (∑ S : Finset Empty, ∫ u, (b u S) ^ 2 ∂Measure.dirac ()) = 1 := by
    haveI : Unique (Finset Empty) := ⟨⟨∅⟩, fun S => by ext x; exact x.elim⟩
    simp [b]
  exact LayerEndpoint.records hfl hfl_b xs hlen hint_g hcorner (havg_m.trans havg_b.symm)
    (hsq_b ▸ layerInput_zero_inhabited loss)

set_option maxHeartbeats 4000000 in
/-- Multi-rectangle `LayerEndpoint` from pairwise-separated rectangles and per-rectangle
`BoxSchedule` witnesses (SM Sec. III, Eqs. S9-S15). -/
theorem terminal_layer_endpoint {L d r : ℕ} (Y : Finset (Site L))
    (Ucells Tocc : Finset Point) (i₀ j₀ : ↥Y) (loss : ℝ)
    (s : Finset ↥Y → ℝ)
    (hs : s = (fun _ => 1) ∨ s = walshSign j₀ ∨ s = walshSign i₀ ∨
      s = fun S => walshSign i₀ S * walshSign j₀ S)
    (hT : Tocc ⊆ Ucells)
    (rectCells intOcc : Fin r → Finset Point)
    (hrc_sub : ∀ i, rectCells i ⊆ Ucells)
    (hrc_nonempty : ∀ i, ∀ c ∈ rectCells i, (cellSites L d c).Nonempty)
    (hint_sub : ∀ i, intOcc i ⊆ Tocc ∩ rectCells i)
    (hsep : ∀ i j : Fin r, i ≠ j → ∀ x ∈ (rectCells i).biUnion (cellSites L d),
      ∀ y ∈ (rectCells j).biUnion (cellSites L d), 2 * d + 1 < siteDist x y)
    (hint_touched : ∀ i, ∀ c ∈ intOcc i,
      let Vi := (rectCells i).biUnion (cellSites L d)
      let Ai := (Tocc ∩ rectCells i).biUnion (cellSites L d)
      Disjoint (cellSites L d c) (rectUntouched L d Vi (nearBdy d Vi Ai)))
    (sched : ∀ i : Fin r,
      let Vi := (rectCells i).biUnion (cellSites L d)
      let Ai := (Tocc ∩ rectCells i).biUnion (cellSites L d)
      let Pi := nearBdy d Vi Ai
      let Ji := rectUntouched L d Vi Pi
      BoxSchedule Ji.card (rectSwapMass L d Vi Pi (Ai \ Ji) ((intOcc i).image (cellSites L d))) loss) :
    let ν := (circuitMeasure L d).prod (uniformBits ↥Y)
    let m : CircuitSpace L d × (↥Y → Bool) → Finset ↥Y → ℝ :=
      fun u => signedWalsh (marginalBorn Y u.1) u.2
    let F : Finset ↥Y → Finset Point := fun S => (S.image fun i => siteCell L d i.1) ∩ Ucells
    LayerEndpoint ν (value m F Tocc s) Ucells.card r loss := by
  intro ν m F
  by_cases hr : r = 0
  · subst hr; exact layerEndpoint_zero Y Ucells Tocc i₀ j₀ loss s hs hT
  classical
  let Vi : Fin r → Finset (Site L) := fun i => (rectCells i).biUnion (cellSites L d)
  let Ai : Fin r → Finset (Site L) := fun i => (Tocc ∩ rectCells i).biUnion (cellSites L d)
  let Pi : Fin r → Finset (Site L) := fun i => nearBdy d (Vi i) (Ai i)
  let Ji : Fin r → Finset (Site L) := fun i => rectUntouched L d (Vi i) (Pi i)
  let Rcells : Finset Point := univ.biUnion rectCells
  let Vall : Finset (Site L) := univ.biUnion Vi
  let Aall : Finset (Site L) := univ.biUnion Ai
  let Pall : Finset (Site L) := nearBdy d Vall Aall
  let Jall : Finset (Site L) := rectUntouched L d Vall Pall
  let Vact : Finset (Site L) := Vall \ Jall
  let Ext : Finset (Site L) := Y.filter fun x => x ∉ Vall
  let In : Finset (Site L) := Y.filter fun x => x ∈ Vall
  let ExtI : Finset ↥Y := univ.filter fun i : ↥Y => i.1 ∉ Vall
  -- Unique rectangle tag for sites in `Vall`
  have hVi_disj : ∀ i j : Fin r, i ≠ j → Disjoint (Vi i) (Vi j) := fun i j hij =>
    disjoint_left.mpr fun x hx hy => by
      have := hsep i j hij x hx x hy; rw [siteDist_self] at this; omega
  have hrc_disj : ∀ i j : Fin r, i ≠ j → Disjoint (rectCells i) (rectCells j) := fun i j hij =>
    disjoint_left.mpr fun c h1 h2 => by
      obtain ⟨x, hx⟩ := hrc_nonempty i c h1
      exact disjoint_left.mp (hVi_disj i j hij)
        (mem_biUnion.mpr ⟨c, h1, hx⟩) (mem_biUnion.mpr ⟨c, h2, hx⟩)
  have hPall_eq : Pall = univ.biUnion Pi := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxa, a, ha, hdist⟩ := mem_filter.mp hx
      obtain ⟨hxV, y, hyV, hxy⟩ := mem_filter.mp hxa
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxV
      obtain ⟨j, _, haj⟩ := mem_biUnion.mp ha
      rcases eq_or_ne i j with rfl | hne
      · exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
          ⟨mem_filter.mpr ⟨hxi, y, fun hyi => hyV (mem_biUnion.mpr ⟨i, mem_univ _, hyi⟩), hxy⟩,
           a, haj, hdist⟩⟩
      · have haVj : a ∈ Vi j := by
          obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp haj
          exact mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hxc⟩
        have := hsep i j hne x hxi a haVj; omega
    · intro hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hxa, a, hai, hdist⟩ := mem_filter.mp hxi
      obtain ⟨hxVi, y, hyVi, hxy⟩ := mem_filter.mp hxa
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hxVi⟩, y, ?_, hxy⟩,
        a, mem_biUnion.mpr ⟨i, mem_univ _, hai⟩, hdist⟩
      intro hyV; obtain ⟨j, _, hyVj⟩ := mem_biUnion.mp hyV
      rcases eq_or_ne i j with rfl | hne
      · exact hyVi hyVj
      · have := hsep i j hne x hxVi y hyVj; omega
  have hterm_eq : ∀ g : GatePos L d, isTermGate d Vall Pall g = true ↔
      ∃ i : Fin r, isTermGate d (Vi i) (Pi i) g = true := by
    intro g
    simp only [isTermGate, decide_eq_true_eq, Vall, hPall_eq, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, h1⟩, ⟨j, h2⟩, hdist⟩
      rcases eq_or_ne i j with rfl | hne
      · exact ⟨i, h1, h2, fun x hx => hdist x ⟨i, hx⟩⟩
      · have := hsep i j hne _ h1 _ h2
        have := matchingEdge_dist_one g.2.2; omega
    · rintro ⟨i, h1, h2, hdist⟩
      refine ⟨⟨i, h1⟩, ⟨i, h2⟩, ?_⟩
      rintro x ⟨j, hxj⟩
      by_cases hij : i = j
      · exact hdist x (hij ▸ hxj)
      · have hxVj : x ∈ Vi j := (mem_filter.mp (mem_filter.mp hxj).1).1
        have d1 := hsep i j hij _ h1 _ hxVj
        have d2 := hsep i j hij _ h2 _ hxVj
        omega
  have hJall_eq : Jall = univ.biUnion Ji := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxV, hut⟩ := mem_filter.mp hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hxV
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hxi, fun e he => ?_⟩⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨hpm, hpi⟩ := List.mem_filter.mp hp
      exact hut p.2 (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpm, (hterm_eq p.1).mpr ⟨i, hpi⟩⟩, rfl⟩)
    · intro hx
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hxVi, hut⟩ := mem_filter.mp hxi
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, hxVi⟩, fun e he => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨hpm, hpa⟩ := List.mem_filter.mp hp
      obtain ⟨j, hpj⟩ := (hterm_eq p.1).mp hpa
      rcases eq_or_ne i j with rfl | hij
      · exact hut p.2 (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpm, hpj⟩, rfl⟩)
      · have hpj' := hpj; simp only [isTermGate, decide_eq_true_eq] at hpj'
        have hpeq : p.2 = p.1.2.1 := ((mem_allGatesFrom_iff _ p.1 p.2).mp hpm).2
        rw [hpeq]
        exact ⟨fun h => disjoint_left.mp (hVi_disj i j hij) hxVi (h ▸ hpj'.1),
          fun h => disjoint_left.mp (hVi_disj i j hij) hxVi (h ▸ hpj'.2.1)⟩
  -- Tag map on `Vact`
  let tag : ↥Vact → Fin r := fun x =>
    Classical.choose (mem_biUnion.mp (mem_sdiff.mp x.2).1)
  have htag_mem : ∀ x : ↥Vact, x.1 ∈ Vi (tag x) := fun x =>
    (Classical.choose_spec (mem_biUnion.mp (mem_sdiff.mp x.2).1)).2
  -- Rectangle-projected coefficients `mRect` and remaining tests `xs`
  let pred : Finset ↥Y → Prop := fun S =>
    ∀ c ∈ Rcells, c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1
  let mRect : CircuitSpace L d × (↥Y → Bool) → Finset ↥Y → ℝ :=
    scaleCoeff m fun S => if pred S then 1 else 0
  let xs : List (Finset ↥Y × Bool) := (Ucells \ Rcells).toList.map fun c =>
    (univ.filter fun i : ↥Y => siteCell L d i.1 = c, decide (c ∈ Tocc))
  have hfl_m := signedWalsh_flipLaw (L := L) (d := d) Y
  have hfl_rect : FlipLaw ν mRect := flip_scaled hfl_m _
  have hxs_len : xs.length ≤ Ucells.card := by
    simp only [xs, List.length_map, Finset.length_toList]
    exact card_le_card sdiff_subset
  -- Exact cell-test helper shared with `layerEndpoint_zero`
  have hct : ∀ (m' : CircuitSpace L d × (↥Y → Bool) → Finset ↥Y → ℝ) (cs : List Point) u S,
      cellTests m' (cs.map fun c => (univ.filter fun i : ↥Y => siteCell L d i.1 = c,
        decide (c ∈ Tocc))) u S =
      if ∀ c ∈ cs, (c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1) then m' u S else 0 := by
    intro m' cs; induction cs with
    | nil => intro u S; simp [cellTests]
    | cons c rest ih =>
      intro u S
      have hdisj_iff : Disjoint (univ.filter fun i : ↥Y => siteCell L d i.1 = c) S ↔
          c ∉ S.image fun i : ↥Y => siteCell L d i.1 := by
        simp only [disjoint_left, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
        exact ⟨fun h i hi he => h he hi, fun h i he hi => h i hi he⟩
      by_cases hc : c ∈ Tocc
      · rw [List.map_cons, decide_eq_true hc]
        dsimp only [cellTests, onCell, scaleCoeff]
        rw [ih u S]
        simp only [hdisj_iff, List.mem_cons, forall_eq_or_imp, hc, true_iff]
        by_cases hmem : c ∈ S.image fun i : ↥Y => siteCell L d i.1 <;>
          simp only [hmem, not_true_eq_false, not_false_eq_true, true_and, false_and, ↓reduceIte, mul_one, mul_zero]
      · rw [List.map_cons, decide_eq_false hc]
        dsimp only [cellTests, offCell, scaleCoeff]
        rw [ih u S]
        simp only [hdisj_iff, List.mem_cons, forall_eq_or_imp, hc, false_iff]
        by_cases hmem : c ∈ S.image fun i : ↥Y => siteCell L d i.1 <;>
          simp only [hmem, not_true_eq_false, not_false_eq_true, true_and, false_and, ↓reduceIte, mul_one, mul_zero]
  have hrestrict : ∀ u S, cellTests mRect xs u S = restrictTo F Tocc (m u) S := by
    intro u S; rw [hct mRect (Ucells \ Rcells).toList u S, restrictTo]
    simp only [mRect, scaleCoeff, mul_ite, mul_one, mul_zero]
    have hiff : ((∀ c ∈ (Ucells \ Rcells).toList,
          c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1) ∧ pred S) ↔ F S = Tocc := by
      simp only [Finset.mem_toList, mem_sdiff, pred, Finset.ext_iff, F, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩ c
        by_cases hcU : c ∈ Ucells
        · by_cases hcR : c ∈ Rcells
          · simp [hcU, (h2 c hcR).symm]
          · simp [hcU, (h1 c ⟨hcU, hcR⟩).symm]
        · exact iff_of_false (fun a => hcU a.2) (fun a => hcU (hT a))
      · intro h; refine ⟨fun c ⟨hcU, _⟩ => by rw [← h c]; simp [hcU],
          fun c hcR => by
            have hcU : c ∈ Ucells := by
              obtain ⟨i, _, hci⟩ := mem_biUnion.mp hcR; exact hrc_sub i hci
            rw [← h c]; simp [hcU]⟩
    by_cases h1 : ∀ c ∈ (Ucells \ Rcells).toList, c ∈ Tocc ↔ c ∈ S.image fun i : ↥Y => siteCell L d i.1 <;>
    by_cases h2 : pred S
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1)]
  have hcorner : corner (cellTests mRect xs) i₀ j₀ (value m F Tocc s) := by
    intro u
    rcases hs with rfl | rfl | rfl | rfl
    · left; unfold value series; exact sum_congr rfl fun S _ => by rw [hrestrict u S, mul_one]
    · right; right; left; unfold value series switchBit scaleCoeff
      exact sum_congr rfl fun S _ => by rw [hrestrict u S]
    · right; left; unfold value series switchBit scaleCoeff
      exact sum_congr rfl fun S _ => by rw [hrestrict u S]
    · right; right; right; unfold value series switchBit scaleCoeff
      exact sum_congr rfl fun S _ => by rw [hrestrict u S, mul_assoc]
  have hint_g : Integrable (value m F Tocc s) ν := by
    refine stat_int (stat_sum fun S => stat_mul ?_ (stat_const (s S)))
    have : (fun u => restrictTo F Tocc (m u) S) =
        fun u => scaleCoeff m (fun T => if F T = Tocc then 1 else 0) u S := by
      funext u; simp [restrictTo, scaleCoeff]
    rw [this]; exact (flip_scaled hfl_m _).bounded S
  -- Gate partition: `G_term`, `G_A`, `G_pre`
  let KA : Finset (GatePos L d) := (backCone (allGates L d) Aall).2
  let KE : Finset (GatePos L d) := (backCone (allGates L d) Ext).2
  let isT : GatePos L d → Bool := isTermGate d Vall Pall
  let isGA : GatePos L d → Bool := fun g => isT g && decide (g ∈ KA)
  let isKeep : GatePos L d → Bool := fun g => decide (g ∈ KE ∨ g ∈ KA)
  let isPre : GatePos L d → Bool := fun g => isKeep g && !isGA g
  let lT_all := (allGates L d).filter fun g => isT g.1
  let lQ : List (GatePos L d) := lT_all.map Prod.fst
  let lPre_all := (allGates L d).filter fun g => isPre g.1
  let lT_edges : List (Site L × Site L) := rectTermEdges L d Vall Pall
  have hlT_mem : ∀ p ∈ lT_all, p.2 ∈ lT_edges := fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩
  have hlT_in_act : ∀ e ∈ lT_edges, e.1 ∈ Vact ∧ e.2 ∈ Vact := by
    intro e he
    simp only [lT_edges, rectTermEdges, List.mem_map, List.mem_filter] at he
    obtain ⟨p, ⟨hpm, hpt⟩, rfl⟩ := he
    have hpe := ((mem_allGatesFrom_iff _ p.1 p.2).mp hpm).2
    have hpt' := hpt; simp only [isTermGate, decide_eq_true_eq] at hpt'
    rw [hpe]
    refine ⟨mem_sdiff.mpr ⟨hpt'.1, fun h => ?_⟩, mem_sdiff.mpr ⟨hpt'.2.1, fun h => ?_⟩⟩
    · exact ((mem_filter.mp h).2 p.2 (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpm, hpt⟩, rfl⟩)).1 (congrArg Prod.fst hpe.symm)
    · exact ((mem_filter.mp h).2 p.2 (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpm, hpt⟩, rfl⟩)).2 (congrArg Prod.snd hpe.symm)
  have hq_ext_id : ∀ (u : CircuitSpace L d) (zExt : ↥Ext → Bool) (Sin : Finset (Site L)),
      Sin ⊆ Aall →
      ∀ (v : Fin lQ.length → Gate EdgeSpace),
        (∀ (k : Fin lQ.length), isGA lQ[k.1] = true → v k = u lQ[k.1]) →
        opExpect (circuitState u) (projExtZMat Ext zExt Sin) =
        opExpect (applyGateList (List.ofFn fun k : Fin lQ.length => (lQ[k.1].2.1, v k))
          (applyGateList (lPre_all.map fun g => (g.2, u g.1)) (zeroState (Site L))))
          (projExtZMat Ext zExt Sin) := by
    intro u zExt Sin hSin v hv
    rw [← allGates_apply u]
    have hall_prop : ∀ g ∈ allGates L d, g.2.1 ≠ g.2.2 := by
      intro g hg; have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp hg).2
      rw [hpe]; exact (matchingSet_proper _ g.1.2.2).1
    have hcov_keep : ∀ id ∈ (backCone (allGates L d) (Ext ∪ Sin)).2, isKeep id = true := by
      intro id hid
      rw [(backCone_union _ _ _).2, mem_union] at hid
      simp only [isKeep, decide_eq_true_eq]
      exact hid.elim Or.inl (fun h => Or.inr ((backCone_mono _ hSin).2 h))
    rw [opExpect_filter_backCone (allGates L d) hall_prop isKeep u (Ext ∪ Sin) hcov_keep
      _ _ (projExtZMat_supportedOn Ext zExt Sin)]
    have hup : ((allGates L d).filter fun g => isKeep g.1).Pairwise fun g₁ g₂ =>
        isGA g₁.1 = true → shareEdge g₁.2 g₂.2 → isGA g₂.1 = true := by
      refine ((allGates_pairwise_share 0 (Nat.zero_le d)).filter _).imp_of_mem
        fun {g₁ g₂} hm1 hm2 hord hg1 hsh => ?_
      have hk2 := (List.mem_filter.mp hm2).2
      have he1 := ((mem_allGatesFrom_iff _ g₁.1 g₁.2).mp (List.mem_filter.mp hm1).1).2
      have he2 := ((mem_allGatesFrom_iff _ g₂.1 g₂.2).mp (List.mem_filter.mp hm2).1).2
      have hsh' : shareEdge g₁.1.2.1 g₂.1.2.1 := by rwa [← he1, ← he2]
      exact term_anc_upward_closed Vall Aall Ext
        (disjoint_left.mpr fun x hx => (mem_filter.mp hx).2)
        g₁.1 g₂.1 (hord hsh) hsh' hg1 hk2
    rw [applyGateList_split_upward _ (fun g hg => hall_prop g (List.mem_filter.mp hg).1)
      isGA hup u (zeroState (Site L))]
    have hflt_pre : ((allGates L d).filter fun g => isKeep g.1).filter (fun g => !isGA g.1) =
        lPre_all := by
      rw [List.filter_filter]; exact List.filter_congr fun g _ => Bool.and_comm _ _
    have hflt_ga : ((allGates L d).filter fun g => isKeep g.1).filter (fun g => isGA g.1) =
        lT_all.filter (fun g => isGA g.1) := by
      rw [List.filter_filter, List.filter_filter]
      refine List.filter_congr fun g _ => ?_
      dsimp only [isGA, isKeep, isT]
      cases isTermGate d Vall Pall g.1 <;> by_cases h1 : g.1 ∈ KA <;> by_cases h2 : g.1 ∈ KE <;>
        simp only [h1, h2, true_or, or_true, or_self, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false]
    rw [hflt_pre, hflt_ga]
    set ψPre := applyGateList (lPre_all.map fun g => (g.2, u g.1)) (zeroState (Site L))
    let w : GatePos L d → Gate EdgeSpace := fun g =>
      if h : isT g = true then
        have hm : g ∈ lQ := List.mem_map.mpr
          ⟨(g, g.2.1), List.mem_filter.mpr ⟨allGates_mem g, h⟩, rfl⟩
        v ⟨lQ.idxOf g, List.idxOf_lt_length_iff.mpr hm⟩
      else 1
    have hlT_prop : ∀ g ∈ lT_all, g.2.1 ≠ g.2.2 :=
      fun g hg => hall_prop g (List.mem_filter.mp hg).1
    have hcov_ga : ∀ id ∈ (backCone lT_all (Ext ∪ Sin)).2, isGA id = true := by
      intro id hid
      rw [(backCone_union _ _ _).2, mem_union] at hid
      have hd_ext : (backCone lT_all Ext).2 = ∅ := (backCone_disjoint_empty lT_all Ext fun g hg => by
        have hgt := (List.mem_filter.mp hg).2; simp only [isT, isTermGate, decide_eq_true_eq] at hgt
        have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp (List.mem_filter.mp hg).1).2
        rw [hpe]; exact ⟨fun h => (mem_filter.mp h).2 hgt.1, fun h => (mem_filter.mp h).2 hgt.2.1⟩).2
      rw [hd_ext] at hid; simp only [not_mem_empty, false_or] at hid
      obtain ⟨e, he⟩ := backCone_snd_mem_list lT_all Sin hid
      have hgt := (List.mem_filter.mp he).2
      have hka : id ∈ KA := (backCone_mono _ hSin).2 ((backCone_filter_sub _ _ _).2 hid)
      simp [isGA, hgt, hka]
    have hofFn_eq : List.ofFn (fun k : Fin lQ.length => (lQ[k.1].2.1, v k)) =
        lT_all.map fun g => (g.2, w g.1) := by
      have hlQ_nd : lQ.Nodup := by
        have : lQ = ((allGates L d).map Prod.fst).filter isT := by
          dsimp only [lQ, lT_all]
          induction allGates L d with
          | nil => rfl
          | cons g rest ih =>
            simp only [List.filter_cons, List.map_cons]
            cases isT g.1 <;> simp [ih]
        rw [this]; exact (allGates_nodup L d).filter _
      apply List.ext_getElem
      · simp [lQ]
      · intro k hk1 hk2
        have hkm : k < lT_all.length := by simpa only [List.length_map] using hk2
        simp only [List.getElem_ofFn, List.getElem_map]
        have hkm_mem : lT_all[k] ∈ lT_all := List.getElem_mem hkm
        have hpe : lT_all[k].2 = lT_all[k].1.2.1 :=
          ((mem_allGatesFrom_iff _ _ _).mp (List.mem_filter.mp hkm_mem).1).2
        have hgt : isT lT_all[k].1 = true := (List.mem_filter.mp hkm_mem).2
        have hlqk : lQ[k]'(by simpa only [lQ, List.length_map] using hkm) = lT_all[k].1 := List.getElem_map _
        apply Prod.ext
        · exact (congrArg (fun g : GatePos L d => g.2.1) hlqk).trans hpe.symm
        · dsimp only [w]; rw [dif_pos hgt]
          congr 1; apply Fin.ext
          have hidx_lt : lQ.idxOf lT_all[k].1 < lQ.length := List.idxOf_lt_length_iff.mpr (by rw [← hlqk]; exact List.getElem_mem _)
          exact ((hlQ_nd.getElem_inj_iff (i := lQ.idxOf lT_all[k].1) (j := k) (hi := hidx_lt)
            (hj := by simpa only [lQ, List.length_map] using hkm)).mp
            ((List.getElem_idxOf hidx_lt).trans hlqk.symm)).symm
    rw [hofFn_eq, opExpect_filter_backCone lT_all hlT_prop isGA w (Ext ∪ Sin) hcov_ga
      ψPre _ (projExtZMat_supportedOn Ext zExt Sin)]
    have hmap_eq : (lT_all.filter fun g => isGA g.1).map (fun g => (g.2, w g.1)) =
        (lT_all.filter fun g => isGA g.1).map (fun g => (g.2, u g.1)) := by
      refine List.map_congr_left fun g hg => ?_
      have hga := (List.mem_filter.mp hg).2
      have hgt : isT g.1 = true := (Bool.and_eq_true _ _ |>.mp hga).1
      congr 1; simp only [w, dif_pos hgt]
      have hlq_idx := List.getElem_idxOf (l := lQ) (a := g.1)
      have hm : g.1 ∈ lQ := List.mem_map.mpr
        ⟨(g.1, g.1.2.1), List.mem_filter.mpr ⟨allGates_mem g.1, hgt⟩, rfl⟩
      have hlt' : lQ.idxOf g.1 < lQ.length := List.idxOf_lt_length_iff.mpr hm
      have hga' : isGA lQ[lQ.idxOf g.1] = true := by rwa [hlq_idx hlt']
      simpa [hlq_idx hlt'] using hv ⟨lQ.idxOf g.1, hlt'⟩ hga'
    rw [hmap_eq]
  -- Define `lAct`, `lQ` bijection, `ψPre`, `qExt`, `condAmp`, `μ`, and `b`
  let lAct : List (↥Vact × ↥Vact) := lT_edges.attach.map fun ⟨e, he⟩ =>
    (⟨e.1, (hlT_in_act e he).1⟩, ⟨e.2, (hlT_in_act e he).2⟩)
  have hlQ_len : lQ.length = lAct.length := by
    dsimp only [lQ, lAct, lT_edges, rectTermEdges, lT_all, isT]
    simp only [List.length_map, List.length_attach]
  let idxGA : ∀ g : GatePos L d, isGA g = true → Fin lQ.length := fun g hg =>
    ⟨lQ.idxOf g, List.idxOf_lt_length_iff.mpr <| List.mem_map.mpr
      ⟨(g, g.2.1), List.mem_filter.mpr ⟨allGates_mem g, (Bool.and_eq_true _ _ |>.mp hg).1⟩, rfl⟩⟩
  have hidxGA : ∀ g hg, lQ[(idxGA g hg).1] = g := fun g hg => List.getElem_idxOf _
  have hlQ_nd : lQ.Nodup := by
    have : lQ = ((allGates L d).map Prod.fst).filter isT := by
      dsimp only [lQ, lT_all]
      induction allGates L d with
      | nil => rfl
      | cons g rest ih =>
        simp only [List.filter_cons, List.map_cons]
        cases isT g.1 <;> simp [ih]
    rw [this]; exact (allGates_nodup L d).filter _
  let ΩExt := {g : GatePos L d // ¬ (isGA g = true)} → Gate EdgeSpace
  let νExt : Measure ΩExt := Measure.pi fun _ => haarGate EdgeSpace
  let νQ : Measure (Fin lQ.length → Gate EdgeSpace) := Measure.pi fun _ => haarGate EdgeSpace
  let νIn : Measure (↥In → Bool) := uniformBits ↥In
  let comb : ΩExt × (Fin lQ.length → Gate EdgeSpace) → CircuitSpace L d :=
    fun q g => if h : isGA g = true then q.2 (idxGA g h) else q.1 ⟨g, h⟩
  have hmp_comb : MeasurePreserving comb (νExt.prod νQ) (circuitMeasure L d) :=
    measurePreserving_combine_sub (fun g => isGA g = true) lQ hlQ_nd
      (fun g hg => List.mem_map.mpr
        ⟨(g, g.2.1), List.mem_filter.mpr ⟨allGates_mem g, (Bool.and_eq_true _ _ |>.mp hg).1⟩, rfl⟩)
      idxGA hidxGA
  let ψPre : ΩExt → Config (Site L) → ℂ := fun uE =>
    applyGateList (lPre_all.map fun g => (g.2,
      if h : isGA g.1 = true then 1 else uE ⟨g.1, h⟩)) (zeroState (Site L))
  have hψPre_eq : ∀ uE v,
      applyGateList (lPre_all.map fun g => (g.2, comb (uE, v) g.1)) (zeroState (Site L)) = ψPre uE := by
    intro uE v
    refine congrArg (applyGateList · (zeroState (Site L))) (List.map_congr_left fun g hg => ?_)
    have hpre := (List.mem_filter.mp hg).2
    have hnga : ¬ (isGA g.1 = true) := by simp [isPre] at hpre; simp [hpre.2]
    simp [comb, hnga]
  let qExt : ΩExt → (↥Ext → Bool) → ℝ := fun uE zExt =>
    (opExpect (ψPre uE) (projExtZMat Ext zExt ∅)).re
  have hqExt_eq_comb : ∀ uE v zExt,
      qExt uE zExt = (opExpect (circuitState (comb (uE, v))) (projExtZMat Ext zExt ∅)).re := by
    intro uE v zExt
    have h1 := hq_ext_id (comb (uE, v)) zExt ∅ (empty_subset _) v
      (fun k hk => by
        simp only [comb, dif_pos hk]
        have hke : idxGA lQ[k.1] hk = k := by
          apply Fin.ext
          have heq := List.getElem_idxOf (l := lQ) (a := lQ[k.1]) (idxGA lQ[k.1] hk).2
          exact (hlQ_nd.getElem_inj_iff (i := lQ.idxOf lQ[k.1]) (j := k.1)
            (hi := (idxGA lQ[k.1] hk).2) (hj := k.2)).mp heq
        rw [hke])
    rw [h1, hψPre_eq uE v]
    have h0 : ∀ (l : List ((Site L × Site L) × Gate EdgeSpace)) (φ : Config (Site L) → ℂ),
        (∀ p ∈ l, p.1.1 ≠ p.1.2 ∧ p.1.1 ∈ Vall ∧ p.1.2 ∈ Vall) →
        opExpect (applyGateList l φ) (projExtZMat Ext zExt ∅) = opExpect φ (projExtZMat Ext zExt ∅) := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons hd tl ih =>
        intro φ h
        have hhd := h hd List.mem_cons_self
        rw [applyGateList, ih _ (fun p hp => h p (List.mem_cons_of_mem hd hp)),
          opExpect_applyGate2 hd.1 hhd.1 hd.2,
          conjGate2_disjoint (projExtZMat_supportedOn Ext zExt ∅) hhd.1
            (by simp; exact fun hm => (mem_filter.mp hm).2 hhd.2.1)
            (by simp; exact fun hm => (mem_filter.mp hm).2 hhd.2.2)]
    rw [h0]
    intro p hp; simp only [List.mem_ofFn] at hp; obtain ⟨k, rfl⟩ := hp
    have hkm : lQ[k.1] ∈ lQ := List.getElem_mem k.2
    simp only [lQ, lT_all, List.mem_map, List.mem_filter] at hkm
    obtain ⟨g, ⟨_, hgt⟩, hge⟩ := hkm; rw [← hge]
    simp only [isT, isTermGate, decide_eq_true_eq] at hgt
    exact ⟨(matchingSet_proper _ g.1.2.2).1, hgt.1, hgt.2.1⟩
  have hqExt_cont : ∀ zExt, Continuous (fun uE => qExt uE zExt) := by
    intro zExt
    have hψc : ∀ c, Continuous (fun uE => ψPre uE c) := fun c => by
      have hc := applyGateList_continuous (ψ := fun (_ : ΩExt) => zeroState (Site L))
        (lPre_all.map fun g => (g.2, fun uE : ΩExt => if h : isGA g.1 = true then 1 else uE ⟨g.1, h⟩))
        (fun p hp => by
          simp only [List.mem_map] at hp; obtain ⟨g, _, rfl⟩ := hp
          by_cases h : isGA g.1 = true
          · simpa [h] using continuous_const
          · dsimp only; simp only [dif_neg h]; exact continuous_apply (⟨g.1, h⟩ : {g : GatePos L d // ¬ (isGA g = true)}))
        (fun _ => continuous_const) c
      simpa [ψPre, List.map_map, Function.comp_def] using hc
    simp only [qExt, opExpect_projExtZMat, prod_empty, mul_one]
    exact continuous_finset_sum _ fun c _ => by split_ifs; exact (hψc c).norm.pow 2; exact continuous_const
  have hqExt_nn : ∀ uE zExt, 0 ≤ qExt uE zExt := fun uE zExt => by
    dsimp only [qExt]; rw [opExpect_projExtZMat]; simp only [prod_empty, mul_one]
    exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hqExt_sum : ∀ uE, ∑ zExt : ↥Ext → Bool, qExt uE zExt = 1 := by
    intro uE; simp_rw [qExt, opExpect_projExtZMat, prod_empty, mul_one]
    rw [Finset.sum_comm]
    have h1 : ∀ c : Config (Site L),
        (∑ zExt : ↥Ext → Bool, if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then ‖ψPre uE c‖ ^ 2 else 0) =
        ‖ψPre uE c‖ ^ 2 := fun c => by
      rw [Finset.sum_eq_single (fun i : ↥Ext => qubitToBit (c i.1))]
      · simp
      · intro y _ hy; exact if_neg (fun h => hy (funext h).symm)
      · intro h; exact absurd (mem_univ _) h
    rw [sum_congr rfl fun c _ => h1 c, applyGateList_norm_sq _ _ _, zeroState_norm_sq]
    intro p hp; simp only [List.mem_map] at hp; obtain ⟨g, hg, rfl⟩ := hp
    have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp (List.mem_filter.mp hg).1).2
    rw [hpe]; exact (matchingSet_proper _ g.1.2.2).1
  let Ξ := ΩExt × (↥Ext → Bool)
  let μΞ : Measure Ξ := weightedExtMeasure νExt qExt
  haveI : IsProbabilityMeasure μΞ :=
    weightedExtMeasure_isProb (fun z => (hqExt_cont z).measurable) hqExt_nn hqExt_sum
  let condAmp : Ξ → Config ↥Vact → Config ↥Vactᶜ → ℂ := fun ⟨uE, zExt⟩ x a =>
    if 0 < qExt uE zExt then
      if ∀ i : ↥Ext, qubitToBit (a ⟨i.1, mem_compl.mpr fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1⟩) = zExt i
      then (((Real.sqrt (qExt uE zExt))⁻¹ : ℝ) : ℂ) * ψPre uE (combineCfg Vact x a)
      else 0
    else if (∀ v, x v = 0) ∧ (∀ w, a w = 0) then 1 else 0
  have hcond_norm : ∀ ξ : Ξ, ∑ x, ∑ a, ‖condAmp ξ x a‖ ^ 2 = 1 := by
    rintro ⟨uE, zExt⟩
    by_cases hpos : 0 < qExt uE zExt
    · simp only [condAmp, if_pos hpos]
      have hterm : ∀ x a,
          ‖if ∀ i : ↥Ext, qubitToBit (a ⟨i.1, mem_compl.mpr fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1⟩) = zExt i
            then (((Real.sqrt (qExt uE zExt))⁻¹ : ℝ) : ℂ) * ψPre uE (combineCfg Vact x a) else 0‖ ^ 2 =
          (qExt uE zExt)⁻¹ * if ∀ i : ↥Ext, qubitToBit (combineCfg Vact x a i.1) = zExt i
            then ‖ψPre uE (combineCfg Vact x a)‖ ^ 2 else 0 := by
        intro x a
        have hm_iff : (∀ i : ↥Ext, qubitToBit (a ⟨i.1, mem_compl.mpr fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1⟩) = zExt i) ↔
            (∀ i : ↥Ext, qubitToBit (combineCfg Vact x a i.1) = zExt i) :=
          forall_congr' fun i => by
            have hn : i.1 ∉ Vact := fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1
            simp [combineCfg, hn]
        simp only [hm_iff]; split_ifs
        · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt hpos.le]
        · simp
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type' (fun x a =>
        if ∀ i : ↥Ext, qubitToBit (combineCfg Vact x a i.1) = zExt i then ‖ψPre uE (combineCfg Vact x a)‖ ^ 2 else 0),
        show (∑ p : Config ↥Vact × Config ↥Vactᶜ,
            if ∀ i : ↥Ext, qubitToBit (combineCfg Vact p.1 p.2 i.1) = zExt i then ‖ψPre uE (combineCfg Vact p.1 p.2)‖ ^ 2 else 0) =
          ∑ c : Config (Site L),
            if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then ‖ψPre uE c‖ ^ 2 else 0 from
          (cfgSplitEquiv Vact).sum_comp (fun c =>
            if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then ‖ψPre uE c‖ ^ 2 else 0)]
      change (qExt uE zExt)⁻¹ * ∑ c : Config (Site L),
        (if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then ‖ψPre uE c‖ ^ 2 else 0) = 1
      have hq : qExt uE zExt = ∑ c : Config (Site L),
          if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then ‖ψPre uE c‖ ^ 2 else 0 := by
        simp [qExt, opExpect_projExtZMat]
      rw [← hq, inv_mul_cancel₀ hpos.ne']
    · simp only [condAmp, if_neg hpos]
      rw [Finset.sum_eq_single (fun _ : ↥Vact => (0 : Qubit))]
      · rw [Finset.sum_eq_single (fun _ : ↥Vactᶜ => (0 : Qubit))]
        · simp
        · intro a _ ha; rw [if_neg (fun h => ha (funext h.2))]; norm_num
        · intro h; exact absurd (mem_univ _) h
      · intro x _ hx; apply Finset.sum_eq_zero; intro a _
        rw [if_neg (fun h => hx (funext h.1))]; simp
      · intro h; exact absurd (mem_univ _) h
  have hcond_meas : ∀ x a, Measurable (fun ξ : Ξ => condAmp ξ x a) := by
    intro x a
    have hψc : ∀ c, Continuous (fun uE => ψPre uE c) := fun c => by
      have hc := applyGateList_continuous (ψ := fun (_ : ΩExt) => zeroState (Site L))
        (lPre_all.map fun g => (g.2, fun uE : ΩExt => if h : isGA g.1 = true then 1 else uE ⟨g.1, h⟩))
        (fun p hp => by
          simp only [List.mem_map] at hp; obtain ⟨g, _, rfl⟩ := hp
          by_cases h : isGA g.1 = true
          · simpa [h] using continuous_const
          · dsimp only; simp only [dif_neg h]; exact continuous_apply (⟨g.1, h⟩ : {g : GatePos L d // ¬ (isGA g = true)}))
        (fun _ => continuous_const) c
      simpa [ψPre, List.map_map, Function.comp_def] using hc
    have hqm : Measurable (fun ξ : Ξ => qExt ξ.1 ξ.2) := by
      rw [show (fun ξ : Ξ => qExt ξ.1 ξ.2) = fun ξ => ∑ z : ↥Ext → Bool, if ξ.2 = z then qExt ξ.1 z else 0 by
        funext ⟨uE, zE⟩; simp]
      exact Finset.measurable_sum _ fun z _ => Measurable.ite
        ((measurableSet_singleton z).preimage measurable_snd)
        ((hqExt_cont z).measurable.comp measurable_fst) measurable_const
    refine Measurable.ite (measurableSet_lt measurable_const hqm) ?_ measurable_const
    refine Measurable.ite ?_ ?_ measurable_const
    · have hS : MeasurableSet {z : ↥Ext → Bool |
          ∀ i : ↥Ext, qubitToBit (a ⟨i.1, mem_compl.mpr fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1⟩) = z i} :=
        MeasurableSet.of_discrete
      exact hS.preimage measurable_snd
    · exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hqm).inv).mul
        ((hψc _).measurable.comp measurable_fst)
  -- Interior support family `FamIn`
  let liftIn : ↥In → ↥Y := fun i => ⟨i.1, (mem_filter.mp i.2).1⟩
  let FamIn : Finset (Finset ↥In) := univ.filter fun Sin =>
    ∀ c ∈ Rcells, c ∈ Tocc ↔ c ∈ Sin.image fun i : ↥In => siteCell L d i.1
  have hFamIn_A : ∀ Sin ∈ FamIn, Sin.image Subtype.val ⊆ Aall := by
    intro Sin hSin x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have haV : a.1 ∈ Vall := (mem_filter.mp a.2).2
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp haV
    obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hi
    have hsc : siteCell L d a.1 = c := (mem_filter.mp hxc).2
    have hcR : c ∈ Rcells := mem_biUnion.mpr ⟨i, mem_univ i, hc⟩
    have hcT : c ∈ Tocc := ((mem_filter.mp hSin).2 c hcR).mpr (mem_image.mpr ⟨a, ha, hsc⟩)
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨c, mem_inter.mpr ⟨hcT, hc⟩, hxc⟩⟩
  have hpred_iff : ∀ S : Finset ↥Y, pred S ↔ S \ ExtI ∈ FamIn.image (Finset.image liftIn) := by
    intro S; simp only [pred, FamIn, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      let Sin : Finset ↥In := univ.filter fun a => liftIn a ∈ S
      refine ⟨Sin, fun c hcR => (h c hcR).trans ?_, ?_⟩
      · simp only [mem_image, Sin, mem_filter, mem_univ, true_and, liftIn]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hyV : y.1 ∈ Vall := by
            obtain ⟨i, _, hi⟩ := mem_biUnion.mp hcR
            exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨_, hi, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
          exact ⟨⟨y.1, mem_filter.mpr ⟨y.2, hyV⟩⟩, hy, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.1, (mem_filter.mp a.2).1⟩, ha, rfl⟩
      · ext y; simp only [mem_image, Sin, mem_filter, mem_univ, true_and, liftIn, mem_sdiff, ExtI, not_not]
        exact ⟨fun ⟨a, ha, hay⟩ => hay ▸ ⟨ha, (mem_filter.mp a.2).2⟩,
          fun ⟨hy, hyV⟩ => ⟨⟨y.1, mem_filter.mpr ⟨y.2, hyV⟩⟩, hy, rfl⟩⟩
    · rintro ⟨Sin, hSin, heq⟩ c hcR
      rw [hSin c hcR]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hm : liftIn a ∈ S \ ExtI := heq ▸ mem_image_of_mem liftIn ha
        exact ⟨liftIn a, (mem_sdiff.mp hm).1, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hyV : y.1 ∈ Vall := by
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp hcR
          exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨_, hi, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
        have hm : y ∈ Sin.image liftIn := heq.symm ▸ mem_sdiff.mpr ⟨hy, by simp [ExtI, hyV]⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
        exact ⟨a, ha, rfl⟩
  -- Build `b` on `U := Ξ × (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool)`
  let νAct : Measure (Fin lAct.length → Gate EdgeSpace) := Measure.pi fun _ => haarGate EdgeSpace
  let μ := μΞ.prod (νAct.prod νIn)
  let eqvIdx : Fin lQ.length ≃ Fin lAct.length := finCongr hlQ_len
  let lAct_of (v : Fin lAct.length → Gate EdgeSpace) :=
    List.ofFn fun k : Fin lAct.length => (lAct[k.1], v k)
  let bCoeff : Ξ × (Fin lAct.length → Gate EdgeSpace) → Finset ↥In → ℝ := fun ⟨ξ, v⟩ Sin =>
    if Sin ∈ FamIn then
      let Sact : Finset ↥Vact := (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn
      let zId : Config ↥Vactᶜ → ℝ := fun a =>
        ∏ x ∈ (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn,
          signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩))
      (form (reduced (stateUpTo lAct lAct.length le_rfl v (condAmp ξ)) zId) (zWord Sact)).re
    else 0
  let b : Ξ × (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) → Finset ↥In → ℝ :=
    fun w Sin => bCoeff (w.1, w.2.1) Sin * character w.2.2 Sin
  have hb_stat : ∀ Sin, Statistic (fun w => b w Sin) := by
    intro Sin
    have hmc : Measurable (fun w : Ξ × (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) =>
        bCoeff (w.1, w.2.1) Sin) := by
      by_cases hS : Sin ∈ FamIn
      · let zId : Config ↥Vactᶜ → ℝ := fun a =>
          ∏ x ∈ (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn,
            signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩))
        let Sact : Finset ↥Vact := (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn
        have hmf : (fun w : Ξ × (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) => bCoeff (w.1, w.2.1) Sin) =
            fun w => ∑ x : Config ↥Vact, ∑ a : Config ↥Vactᶜ,
              ‖stateUpTo lAct lAct.length le_rfl w.2.1 (condAmp w.1) x a‖ ^ 2 * zId a *
                ∏ v ∈ Sact, signBit (qubitToBit (x v)) := by
          funext ⟨ξ, v, zIn⟩
          dsimp only [bCoeff, zId, Sact]; rw [if_pos hS, form_reduced_zWord_re]
        rw [hmf]
        have hst : ∀ x a, Measurable (fun w : Ξ × (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) =>
            stateUpTo lAct lAct.length le_rfl w.2.1 (condAmp w.1) x a) := fun x a =>
          (measurable_stateUpTo lAct lAct.length le_rfl condAmp hcond_meas x a).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun a _ =>
          ((((hst x a).norm.pow_const 2).mul measurable_const).mul measurable_const)
      · have hmf : (fun w : Ξ × (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) => bCoeff (w.1, w.2.1) Sin) =
            fun _ => 0 := by funext ⟨_, _, _⟩; dsimp only [bCoeff]; rw [if_neg hS]
        rw [hmf]; exact measurable_const
    refine ⟨hmc.mul ((measurable_of_countable (fun z : ↥In → Bool => character z Sin)).comp
      (measurable_snd.comp measurable_snd)), (Fintype.card (Config ↥Vact) : ℝ) ^ 2, ?_⟩
    rintro ⟨ξ, v, zIn⟩
    have hc : |character zIn Sin| = 1 := by
      rw [character, Finset.abs_prod]
      exact Finset.prod_eq_one fun j _ => by cases zIn j <;> simp [signBit]
    rw [abs_mul, hc, mul_one]
    dsimp only [bCoeff]; by_cases hS : Sin ∈ FamIn
    · rw [if_pos hS]
      have hn' : ∑ x, ∑ a, ‖stateUpTo lAct lAct.length le_rfl v (condAmp ξ) x a‖ ^ 2 = 1 := by
        rw [stateUpTo, applyGateListAux_norm_sq, hcond_norm ξ]
        intro p hp; simp only [List.mem_ofFn] at hp; obtain ⟨k, rfl⟩ := hp
        have hkm : lAct[k.1] ∈ lAct := List.getElem_mem k.2
        obtain ⟨⟨e, he⟩, _, he_eq⟩ := List.mem_map.mp hkm
        obtain ⟨g, hg, hge⟩ := List.mem_map.mp he
        obtain ⟨hgm, _⟩ := List.mem_filter.mp hg
        have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp hgm).2
        intro heq; apply (matchingSet_proper _ g.1.2.2).1
        rw [← hpe, hge]
        exact (congrArg (fun p => p.1.1) he_eq).trans
          ((congrArg Subtype.val heq).trans (congrArg (fun p => p.2.1) he_eq.symm))
      exact (Complex.abs_re_le_norm _).trans (form_reduced_norm_le _ hn' _ (fun a => by
        rw [Finset.abs_prod]
        exact (Finset.prod_eq_one fun j _ => by cases qubitToBit _ <;> simp [signBit]).le) _)
    · simp [hS]
  have hfl_b : FlipLaw μ b :=
    ⟨hb_stat, fun i => ⟨fun w => (w.1, w.2.1, invertBit w.2.2 i),
      (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (uniformBits_invertBit_preserving i)),
      fun ⟨ξ, v, zIn⟩ Sin => by simp [b, character_flip, mul_assoc]⟩⟩
  -- Key identity: `qExt uE zExt * bCoeff ((uE, zExt), v) Sin = opExpect (circuitState (comb (uE, v ∘ eqvIdx))) (projExtZMat Ext zExt Sin)`
  have hcond_eval : ∀ uE zExt v (Sin : Finset ↥In), Sin ∈ FamIn →
      qExt uE zExt * bCoeff ((uE, zExt), v) Sin =
        (opExpect (circuitState (comb (uE, v ∘ eqvIdx)))
          (projExtZMat Ext zExt (Sin.image Subtype.val))).re := by
    intro uE zExt v Sin hSin
    have hq_id := congrArg Complex.re (hq_ext_id (comb (uE, v ∘ eqvIdx)) zExt
      (Sin.image Subtype.val) (hFamIn_A Sin hSin) (v ∘ eqvIdx)
      (fun k hk => by
        simp only [Function.comp_apply, comb, dif_pos hk]
        have hke : idxGA lQ[k.1] hk = k := by
          apply Fin.ext
          have heq := List.getElem_idxOf (l := lQ) (a := lQ[k.1]) (idxGA lQ[k.1] hk).2
          exact (hlQ_nd.getElem_inj_iff (i := lQ.idxOf lQ[k.1]) (j := k.1)
            (hi := (idxGA lQ[k.1] hk).2) (hj := k.2)).mp heq
        rw [hke]))
    rw [hq_id, hψPre_eq]
    have hlist_eq : List.ofFn (fun k : Fin lQ.length => (lQ[k.1].2.1, v (eqvIdx k))) =
        (List.ofFn fun k : Fin lAct.length => (lAct[k.1], v k)).map fun p => ((p.1.1.1, p.1.2.1), p.2) := by
      apply List.ext_getElem
      · simp [hlQ_len]
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, List.getElem_map]
        have hk' : k < lAct.length := by simpa using hk2
        have hkm : k < lT_all.length := by simpa [lQ] using hk1
        have hpe := ((mem_allGatesFrom_iff _ lT_all[k].1 lT_all[k].2).mp
          (List.mem_filter.mp (List.getElem_mem hkm)).1).2
        apply Prod.ext
        · dsimp only [lQ, lAct, lT_edges, rectTermEdges, lT_all, isT]
          simp only [List.getElem_map, List.getElem_attach]
          dsimp only [lT_all, isT] at hpe
          rw [List.getElem_map]
          simpa using hpe.symm
        · dsimp only [eqvIdx, finCongr]; rfl
    simp only [Function.comp_apply] at hlist_eq ⊢
    rw [hlist_eq, opExpect_projExtZMat]
    by_cases hpos : 0 < qExt uE zExt
    · dsimp only [bCoeff]; rw [if_pos hSin, form_reduced_zWord_re, Finset.mul_sum]
      rw [← (cfgSplitEquiv Vact).sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro a _
      have hgate := applyGateList_combineCfg Vact
        (List.ofFn fun k : Fin lAct.length => (lAct[k.1], v k)) (ψPre uE) x a
      dsimp only [cfgSplitEquiv, Equiv.coe_fn_mk]
      rw [hgate]
      by_cases hm : ∀ i : ↥Ext, qubitToBit (combineCfg Vact x a i.1) = zExt i
      · rw [if_pos hm]
        have hca : (fun y => condAmp (uE, zExt) y a) =
            fun y => (((Real.sqrt (qExt uE zExt))⁻¹ : ℝ) : ℂ) * ψPre uE (combineCfg Vact y a) := by
          funext y; simp only [condAmp, if_pos hpos]
          rw [if_pos fun i => by
            have hn : i.1 ∉ Vact := fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1
            simpa [combineCfg, hn] using hm i]
        simp only [stateUpTo, applyGateListAux, hca, applyGateList_scale, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
        have hprod : (∏ w ∈ Sin.image Subtype.val, signBit (qubitToBit (combineCfg Vact x a w))) =
            (∏ u ∈ (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn,
              signBit (qubitToBit (a ⟨u.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 u.2⟩))) *
            (∏ u ∈ (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn,
              signBit (qubitToBit (x u))) := by
          have hA_sub : Sin.image Subtype.val ⊆ Vall := (hFamIn_A Sin hSin).trans (by
            intro w hw; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw; obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hi
            exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hwc⟩⟩)
          have h1 : (∏ u ∈ (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn,
              signBit (qubitToBit (a ⟨u.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 u.2⟩))) =
              ∏ w ∈ Sin.image Subtype.val ∩ Jall, signBit (qubitToBit (combineCfg Vact x a w)) := by
            refine Finset.prod_nbij Subtype.val (fun u hu => mem_preimage.mp hu)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (mem_inter.mp hw).2⟩, mem_preimage.mpr hw, rfl⟩)
              (fun u _ => by simp [combineCfg, show u.1 ∉ Vact from fun h => (mem_sdiff.mp h).2 u.2])
          have h2 : (∏ u ∈ (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn,
              signBit (qubitToBit (x u))) =
              ∏ w ∈ Sin.image Subtype.val \ Jall, signBit (qubitToBit (combineCfg Vact x a w)) := by
            refine Finset.prod_nbij Subtype.val (fun u hu => mem_preimage.mp hu)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, mem_sdiff.mpr ⟨hA_sub (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩⟩,
                mem_preimage.mpr hw, rfl⟩)
              (fun u _ => by simp [combineCfg, u.2])
          rw [h1, h2, ← Finset.prod_union (disjoint_sdiff_self_right.mono_left inter_subset_right),
            Finset.union_comm, Finset.sdiff_union_inter]
        rw [hprod]
        have hqne : qExt uE zExt ≠ 0 := hpos.ne'
        field_simp
        ring
      · rw [if_neg hm]
        have hca : (fun y => condAmp (uE, zExt) y a) = fun _ => 0 := by
          funext y; simp only [condAmp, if_pos hpos]
          rw [if_neg fun h => hm fun i => by
            have hn : i.1 ∉ Vact := fun h => (mem_filter.mp i.2).2 (mem_sdiff.mp h).1
            simpa [combineCfg, hn] using h i]
        simp [stateUpTo, applyGateListAux, hca, applyGateList_zero]
    · have hq0 : qExt uE zExt = 0 := le_antisymm (le_of_not_gt hpos) (hqExt_nn uE zExt)
      rw [hq0, zero_mul]
      let lMapped := (List.ofFn fun k : Fin lAct.length => (lAct[k.1], v k)).map fun p => ((p.1.1.1, p.1.2.1), p.2)
      have hsum0 : (∑ c : Config (Site L),
          if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then
            ‖applyGateList lMapped (ψPre uE) c‖ ^ 2 else 0) = 0 := by
        have h := hqExt_eq_comb uE (v ∘ eqvIdx) zExt
        have h2 := congrArg Complex.re (hq_ext_id (comb (uE, v ∘ eqvIdx)) zExt ∅ (empty_subset _) (v ∘ eqvIdx)
          (fun k hk => by
        simp only [Function.comp_apply, comb, dif_pos hk]
        have hke : idxGA lQ[k.1] hk = k := by
          apply Fin.ext
          have heq := List.getElem_idxOf (l := lQ) (a := lQ[k.1]) (idxGA lQ[k.1] hk).2
          exact (hlQ_nd.getElem_inj_iff (i := lQ.idxOf lQ[k.1]) (j := k.1)
            (hi := (idxGA lQ[k.1] hk).2) (hj := k.2)).mp heq
        rw [hke]))
        simp only [h2, hψPre_eq, Function.comp_apply] at h
        rw [hlist_eq, opExpect_projExtZMat] at h
        simpa [hq0, lMapped] using h.symm
      symm; apply Finset.sum_eq_zero; intro c _
      split_ifs with hm
      · have hnc : ‖applyGateList lMapped (ψPre uE) c‖ ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => by split_ifs <;> positivity)).mp hsum0 c (mem_univ c)
          simpa [hm] using this
        change ‖applyGateList lMapped (ψPre uE) c‖ ^ 2 * _ = 0
        rw [hnc, zero_mul]
      · rfl
  -- Disintegration identity `avgNorm ν mRect = avgNorm μ b`
  have hdisint : avgNorm ν mRect = avgNorm μ b := by
    have hint_mr : Integrable (fun w => |series mRect w|) ν := (stat_int (flip_stat hfl_rect)).abs
    rw [avgNorm, integral_prod _ hint_mr]
    have hinner_mr : ∀ u : CircuitSpace L d,
        (∫ z : ↥Y → Bool, |series mRect (u, z)| ∂uniformBits ↥Y) =
        ∑ zExt : ↥Ext → Bool, ∫ zIn : ↥In → Bool,
          |∑ Sin ∈ FamIn,
            (opExpect (circuitState u) (projExtZMat Ext zExt (Sin.image Subtype.val))).re *
              character zIn Sin| ∂νIn := by
      intro u
      have he : ∀ z : ↥Y → Bool, series mRect (u, z) =
          ∑ S : Finset ↥Y, if S \ ExtI ∈ FamIn.image (Finset.image liftIn) then
            signedWalsh (marginalBorn Y u) z S else 0 := fun z =>
        sum_congr rfl fun S _ => by simp only [mRect, scaleCoeff, hpred_iff S, mul_ite, mul_one, mul_zero]; rfl
      simp_rw [he]
      exact avgNorm_partial_walsh Y Vall u FamIn
    simp_rw [hinner_mr]
    have hmp_idx : MeasurePreserving (fun v : Fin lAct.length → Gate EdgeSpace => v ∘ eqvIdx) νAct νQ :=
      measurePreserving_piCongrLeft (fun _ => haarGate EdgeSpace) eqvIdx.symm
    have hmp_all : MeasurePreserving
        (fun q : ΩExt × (Fin lAct.length → Gate EdgeSpace) => comb (q.1, q.2 ∘ eqvIdx))
        (νExt.prod νAct) (circuitMeasure L d) :=
      hmp_comb.comp ((MeasurePreserving.id _).prod hmp_idx)
    have hint_outer := hint_mr.integral_prod_left
    have hpull : ∀ (f0 : CircuitSpace L d → ℝ), Integrable f0 (circuitMeasure L d) →
        (∫ u, f0 u ∂circuitMeasure L d) =
        ∫ q, f0 (comb (q.1, q.2 ∘ eqvIdx)) ∂(νExt.prod νAct) := fun f0 hf0 => by
      have hm := integral_map hmp_all.measurable.aemeasurable
        (by rw [hmp_all.map_eq]; exact hf0.aestronglyMeasurable)
      rwa [hmp_all.map_eq] at hm
    let g0 : CircuitSpace L d → ℝ := fun u =>
      ∑ zExt : ↥Ext → Bool, ∫ zIn : ↥In → Bool,
        |∑ Sin ∈ FamIn,
          (opExpect (circuitState u) (projExtZMat Ext zExt (Sin.image Subtype.val))).re *
            character zIn Sin| ∂νIn
    have hg0_int : Integrable g0 (circuitMeasure L d) := by
      have : g0 = fun u => ∫ z : ↥Y → Bool, |series mRect (u, z)| ∂uniformBits ↥Y :=
        funext fun u => (hinner_mr u).symm
      rwa [this]
    change ∫ u, g0 u ∂circuitMeasure L d = avgNorm μ b
    rw [hpull g0 hg0_int]
    have hg_term : ∀ zExt : ↥Ext → Bool,
        Integrable (fun q : ΩExt × (Fin lAct.length → Gate EdgeSpace) =>
          qExt q.1 zExt * ∫ vIn : ↥In → Bool,
            |series b ((q.1, zExt), q.2, vIn)| ∂νIn) (νExt.prod νAct) := by
      intro zExt
      have hser_eq : ∀ q : ΩExt × (Fin lAct.length → Gate EdgeSpace), ∀ zIn : ↥In → Bool,
          qExt q.1 zExt * |series b ((q.1, zExt), q.2, zIn)| =
          |∑ Sin ∈ FamIn,
            (opExpect (circuitState (comb (q.1, q.2 ∘ eqvIdx)))
              (projExtZMat Ext zExt (Sin.image Subtype.val))).re * character zIn Sin| := by
        intro ⟨uE, v⟩ zIn
        rw [← abs_of_nonneg (hqExt_nn uE zExt), ← abs_mul, series, Finset.mul_sum]
        congr 1; rw [← Finset.sum_subset (subset_univ FamIn) (fun Sin _ hS => by dsimp only [b, bCoeff]; rw [if_neg hS, zero_mul, mul_zero])]
        apply sum_congr rfl; intro Sin hSin
        dsimp only [b]; rw [← mul_assoc, hcond_eval uE zExt v Sin hSin]
      have hcont : Continuous (fun q : ΩExt × (Fin lAct.length → Gate EdgeSpace) =>
          ∫ zIn : ↥In → Bool,
            |∑ Sin ∈ FamIn,
              (opExpect (circuitState (comb (q.1, q.2 ∘ eqvIdx)))
                (projExtZMat Ext zExt (Sin.image Subtype.val))).re * character zIn Sin| ∂νIn) := by
        refine ((continuous_finset_sum _ fun zIn _ => Continuous.abs <|
          continuous_finset_sum _ fun Sin _ => Continuous.mul ?_ continuous_const).div_const _).congr
          fun q => (integral_uniformBits (fun zIn : ↥In → Bool =>
            |∑ Sin ∈ FamIn, (opExpect (circuitState (comb (q.1, q.2 ∘ eqvIdx)))
              (projExtZMat Ext zExt (Sin.image Subtype.val))).re * character zIn Sin|)).symm
        have hcomb_c : Continuous (fun q : ΩExt × (Fin lAct.length → Gate EdgeSpace) =>
            comb (q.1, q.2 ∘ eqvIdx)) :=
          continuous_pi fun g => by
            dsimp only [comb]; by_cases h : isGA g = true
            · simp only [dif_pos h]; exact (continuous_apply _).comp continuous_snd
            · simp only [dif_neg h]; exact (continuous_apply _).comp continuous_fst
        refine (continuous_finset_sum _ fun c _ => by
          split_ifs
          · exact (((circuitState_continuous c).comp hcomb_c).norm.pow 2).mul continuous_const
          · exact continuous_const).congr fun q => (opExpect_projExtZMat _ _ _ _).symm
      refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
        (Filter.Eventually.of_forall fun q => ?_)
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun zIn => (hser_eq q zIn).symm)
    have hcomp_eq : ∀ q : ΩExt × (Fin lAct.length → Gate EdgeSpace),
        g0 (comb (q.1, q.2 ∘ eqvIdx)) =
        ∑ zExt : ↥Ext → Bool, qExt q.1 zExt *
          ∫ zIn : ↥In → Bool, |series b ((q.1, zExt), q.2, zIn)| ∂νIn := by
      rintro ⟨uE, v⟩
      apply sum_congr rfl; intro zExt _
      dsimp only; rw [← integral_const_mul]
      apply integral_congr_ae; filter_upwards with zIn
      rw [← abs_of_nonneg (hqExt_nn uE zExt), ← abs_mul, series, Finset.mul_sum]
      congr 1; symm
      rw [← Finset.sum_subset (subset_univ FamIn) (fun Sin _ hS => by dsimp only [b, bCoeff]; rw [if_neg hS, zero_mul, mul_zero])]
      apply sum_congr rfl; intro Sin hSin
      dsimp only [b]; rw [← mul_assoc, hcond_eval uE zExt v Sin hSin]
    simp_rw [hcomp_eq]
    rw [integral_finset_sum _ (fun zExt _ => hg_term zExt)]
    have hstep_b : ∀ zExt : ↥Ext → Bool,
        (∫ q : ΩExt × (Fin lAct.length → Gate EdgeSpace),
          qExt q.1 zExt * ∫ zIn, |series b ((q.1, zExt), q.2, zIn)| ∂νIn ∂(νExt.prod νAct)) =
        ∫ uE : ΩExt, qExt uE zExt *
          (∫ v : Fin lAct.length → Gate EdgeSpace, ∫ zIn, |series b ((uE, zExt), v, zIn)| ∂νIn ∂νAct) ∂νExt := by
      intro zExt
      rw [integral_prod _ (hg_term zExt)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun uE => by dsimp only; exact integral_const_mul _ _)
    rw [sum_congr rfl (fun zExt _ => hstep_b zExt)]
    have hint_b : Integrable (fun w => |series b w|) μ := (stat_int (flip_stat hfl_b)).abs
    have hinner_b : ∀ ξ : Ξ, Integrable (fun p : (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) =>
        |series b (ξ, p)|) (νAct.prod νIn) := by
      intro ξ
      have hst : Statistic (fun p : (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) => series b (ξ, p)) := by
        obtain ⟨hm, C, hC⟩ := flip_stat hfl_b
        exact ⟨hm.comp (measurable_const.prodMk measurable_id), C, fun p => hC (ξ, p)⟩
      exact (stat_int hst).abs
    symm
    rw [avgNorm, integral_prod _ hint_b,
      integral_weightedExtMeasure (fun z => (hqExt_cont z).measurable) hqExt_nn hint_b.integral_prod_left]
    apply sum_congr rfl; intro zExt _
    exact integral_congr_ae (Filter.Eventually.of_forall fun uE =>
      congrArg (qExt uE zExt * ·) (integral_prod _ (hinner_b (uE, zExt))))
  -- Second moment -> `LayerInput r loss`
  have hsq_eq : (∑ Sin : Finset ↥In, ∫ w, (b w Sin) ^ 2 ∂μ) =
      ∑ dId : Finset ↥Jall, ∑ p : Word ↥Vact,
        selected ((Aall ∩ Vact).preimage Subtype.val Subtype.val_injective.injOn)
          (fun i => ↑((intOcc i).image fun c =>
            (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact)))
          ((FamIn.filter fun Sin =>
              (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn = dId).image
            fun Sin => (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn) p *
        avgPauliSq μΞ condAmp
          (fun a => ∏ x ∈ dId, signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩)))
          lAct lAct.length p := by
    let Urel : Finset ↥Vact := (Aall ∩ Vact).preimage Subtype.val Subtype.val_injective.injOn
    let marks : Fin r → Set (Set ↥Vact) := fun i =>
      {A | ∃ c ∈ intOcc i, A = (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact)}
    have hterm : ∀ Sin : Finset ↥In,
        (∫ w, (b w Sin) ^ 2 ∂μ) =
        if Sin ∈ FamIn then
          avgPauliSq μΞ condAmp
            (fun a => ∏ x ∈ (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn,
              signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩)))
            lAct lAct.length
            (zWord ((Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn))
        else 0 := by
      intro Sin
      have hsq_stat : Integrable (fun w => (b w Sin) ^ 2) μ := by
        simp_rw [sq]; exact stat_int (stat_mul (hb_stat Sin) (hb_stat Sin))
      rw [integral_prod _ hsq_stat]
      have hcsq : ∀ zIn : ↥In → Bool, character zIn Sin ^ 2 = 1 := fun zIn => by
        rw [character, ← Finset.prod_pow]
        exact Finset.prod_eq_one fun j _ => by cases zIn j <;> norm_num [signBit]
      have hmid : ∀ ξ : Ξ,
          (∫ p : (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool), (b (ξ, p) Sin) ^ 2 ∂(νAct.prod νIn)) =
          ∫ v : Fin lAct.length → Gate EdgeSpace, (bCoeff (ξ, v) Sin) ^ 2 ∂νAct := by
        intro ξ
        have hi : Integrable (fun p : (Fin lAct.length → Gate EdgeSpace) × (↥In → Bool) =>
            (b (ξ, p) Sin) ^ 2) (νAct.prod νIn) := by
          obtain ⟨hm, C, hC⟩ := stat_mul (hb_stat Sin) (hb_stat Sin)
          simp_rw [sq]
          exact stat_int ⟨hm.comp (measurable_const.prodMk measurable_id), C, fun p => hC (ξ, p)⟩
        rw [integral_prod _ hi]
        apply integral_congr_ae; filter_upwards with v
        have : ∀ zIn : ↥In → Bool, (b (ξ, v, zIn) Sin) ^ 2 = (bCoeff (ξ, v) Sin) ^ 2 := fun zIn => by
          dsimp only [b]; rw [mul_pow, hcsq zIn, mul_one]
        simp_rw [this, integral_const, measureReal_univ_eq_one, one_smul]
      rw [integral_congr_ae (Filter.Eventually.of_forall hmid)]
      by_cases hS : Sin ∈ FamIn
      · simp only [if_pos hS, avgPauliSq, dif_pos le_rfl, bCoeff]; rfl
      · simp [hS, bCoeff]
    rw [sum_congr rfl (fun Sin _ => hterm Sin), ← Finset.sum_subset (subset_univ FamIn)
      (fun Sin _ hS => by simp [hS])]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun Sin : Finset ↥In => (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn)
      (t := (univ : Finset (Finset ↥Jall))) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro dId _
    let zId : Config ↥Vactᶜ → ℝ := fun a =>
      ∏ x ∈ dId, signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩))
    have hfib : (∑ Sin ∈ FamIn.filter (fun Sin =>
          (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn = dId),
        if Sin ∈ FamIn then
          avgPauliSq μΞ condAmp
            (fun a => ∏ x ∈ (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn,
              signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩)))
            lAct lAct.length
            (zWord ((Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn))
        else 0) =
      ∑ Sact ∈ (FamIn.filter fun Sin =>
          (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn = dId).image
          (fun Sin => (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn),
        avgPauliSq μΞ condAmp zId lAct lAct.length (zWord Sact) := by
      rw [Finset.sum_image]
      · refine sum_congr rfl fun Sin hSin => ?_
        obtain ⟨h1, h2⟩ := mem_filter.mp hSin
        rw [if_pos h1, h2]
      · intro S₁ h₁ S₂ h₂ heq
        obtain ⟨_, hd1⟩ := mem_filter.mp h₁
        obtain ⟨_, hd2⟩ := mem_filter.mp h₂
        ext ⟨x, hx⟩
        have hxV : x ∈ Vall := (mem_filter.mp hx).2
        by_cases hxJ : x ∈ Jall
        · have h1 := Finset.ext_iff.mp hd1 ⟨x, hxJ⟩
          have h2 := Finset.ext_iff.mp hd2 ⟨x, hxJ⟩
          have h12 := h1.trans h2.symm
          simpa [hx, hxJ] using h12
        · have hxA : x ∈ Vact := mem_sdiff.mpr ⟨hxV, hxJ⟩
          have hmem : (⟨x, hxA⟩ : ↥Vact) ∈ (S₁.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn ↔
              (⟨x, hxA⟩ : ↥Vact) ∈ (S₂.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn := by rw [heq]
          simpa [hx, hxJ] using hmem
    rw [hfib]
    have hprop_act : ∀ e ∈ lAct, e.1 ≠ e.2 := by
      intro e he
      obtain ⟨⟨e', he'⟩, _, he_eq⟩ := List.mem_map.mp he
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp he'
      obtain ⟨hgm, _⟩ := List.mem_filter.mp hg
      have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp hgm).2
      intro heq; apply (matchingSet_proper _ g.1.2.2).1
      rw [← hpe, hge]
      exact (congrArg (fun p => p.1.1) he_eq).trans
        ((congrArg Subtype.val heq).trans (congrArg (fun p => p.2.1) he_eq.symm))
    have hU_touch : ∀ v ∈ Urel, ∃ e ∈ lAct, v = e.1 ∨ v = e.2 := by
      intro v _
      have hv := mem_sdiff.mp v.2
      have hnt : ¬ (∀ e ∈ lT_edges, v.1 ≠ e.1 ∧ v.1 ≠ e.2) := fun h =>
        hv.2 (mem_filter.mpr ⟨hv.1, h⟩)
      push_neg at hnt
      obtain ⟨e, he, hve⟩ := hnt
      refine ⟨(⟨e.1, (hlT_in_act e he).1⟩, ⟨e.2, (hlT_in_act e he).2⟩),
        List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      by_cases h1 : v.1 = e.1
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext (hve h1))
    have hz_bd : ∀ a : Config ↥Vactᶜ, |zId a| ≤ 1 := fun a => by
      rw [Finset.abs_prod]
      exact (Finset.prod_eq_one fun _ _ => by cases qubitToBit _ <;> simp [signBit]).le
    have hmarks_eq : (fun i => ↑((intOcc i).image fun c =>
          (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact))) =
        marks := by
      funext i; ext A; simp [marks, eq_comm]
    rw [hmarks_eq]
    refine avgPauliSq_relax_family μΞ condAmp hcond_norm hcond_meas zId hz_bd
      lAct hprop_act Urel hU_touch marks _ ?_ ?_
    · intro Sact hSact
      obtain ⟨Sin, hSin, rfl⟩ := mem_image.mp hSact
      intro v hv
      have hv' := mem_sdiff.mp (mem_preimage.mp hv)
      exact mem_preimage.mpr (mem_inter.mpr ⟨hFamIn_A Sin (mem_filter.mp hSin).1 hv'.1, v.2⟩)
    · intro Sact hSact i A hA
      obtain ⟨Sin, hSin, rfl⟩ := mem_image.mp hSact
      obtain ⟨c, hc, rfl⟩ := hA
      have hcTR := mem_inter.mp (hint_sub i hc)
      have hcR : c ∈ Rcells := mem_biUnion.mpr ⟨i, mem_univ i, hcTR.2⟩
      have hhit := ((mem_filter.mp (mem_filter.mp hSin).1).2 c hcR).mp hcTR.1
      obtain ⟨a, ha, hac⟩ := mem_image.mp hhit
      have hac' : a.1 ∈ cellSites L d c := mem_filter.mpr ⟨mem_univ _, hac⟩
      have haV : a.1 ∈ Vi i := mem_biUnion.mpr ⟨c, hcTR.2, hac'⟩
      have hanJ : a.1 ∉ Jall := by
        rw [hJall_eq]; intro hm
        obtain ⟨j, _, haj⟩ := mem_biUnion.mp hm
        rcases eq_or_ne i j with rfl | hne
        · exact disjoint_left.mp (hint_touched i c hc) hac' haj
        · exact disjoint_left.mp (hVi_disj i j hne) haV (mem_filter.mp haj).1
      refine ⟨⟨a.1, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, haV⟩, hanJ⟩⟩,
        mem_preimage.mpr hac', mem_preimage.mpr (mem_sdiff.mpr ⟨mem_image_of_mem _ ha, hanJ⟩)⟩
  -- Assemble `LayerInput r loss`
  have hlayer : LayerInput r loss (∑ Sin, ∫ w, (b w Sin) ^ 2 ∂μ) := by
    rw [hsq_eq]
    let Urel : Finset ↥Vact := (Aall ∩ Vact).preimage Subtype.val Subtype.val_injective.injOn
    let marks : Fin r → Set (Set ↥Vact) := fun i =>
      ↑((intOcc i).image fun c =>
        (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact))
    let zId : Finset ↥Jall → Config ↥Vactᶜ → ℝ := fun dId a =>
      ∏ x ∈ dId, signBit (qubitToBit (a ⟨x.1, mem_compl.mpr fun h => (mem_sdiff.mp h).2 x.2⟩))
    let fam : Finset ↥Jall → Finset (Finset ↥Vact) := fun dId =>
      (FamIn.filter fun Sin =>
          (Sin.image Subtype.val ∩ Jall).preimage Subtype.val Subtype.val_injective.injOn = dId).image
        fun Sin => (Sin.image Subtype.val \ Jall).preimage Subtype.val Subtype.val_injective.injOn
    let fSeq : Finset ↥Jall → ℕ → Word ↥Vact → ℝ := fun dId j p =>
      avgPauliSq μΞ condAmp (zId dId) lAct (lAct.length - j) p
    let eSeq : ℕ → Option (↥Vact × ↥Vact) := fun j => lAct.reverse[j]?
    have hprop_act : ∀ e ∈ lAct, e.1 ≠ e.2 := by
      intro e he
      obtain ⟨⟨e', he'⟩, _, he_eq⟩ := List.mem_map.mp he
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp he'
      obtain ⟨hgm, _⟩ := List.mem_filter.mp hg
      have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp hgm).2
      intro heq; apply (matchingSet_proper _ g.1.2.2).1
      rw [← hpe, hge]
      exact (congrArg (fun p => p.1.1) he_eq).trans
        ((congrArg Subtype.val heq).trans (congrArg (fun p => p.2.1) he_eq.symm))
    have hins_act : ∀ e ∈ lAct, tag e.1 = tag e.2 := by
      intro e he
      obtain ⟨⟨e', he'⟩, _, he_eq⟩ := List.mem_map.mp he
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp he'
      obtain ⟨hgm, _⟩ := List.mem_filter.mp hg
      have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp hgm).2
      rcases eq_or_ne (tag e.1) (tag e.2) with h | hne
      · exact h
      · exfalso
        have hd1 : siteDist e.1.1 e.2.1 = 1 := by
          have : e.1.1 = e'.1 ∧ e.2.1 = e'.2 := by rw [← he_eq]; exact ⟨rfl, rfl⟩
          rw [this.1, this.2, ← hge, hpe]; exact matchingEdge_dist_one g.1.2.2
        have hd2 := hsep _ _ hne e.1.1 (htag_mem e.1) e.2.1 (htag_mem e.2)
        omega
    have htag_eq_of_mem : ∀ (i : Fin r) (x : ↥Vact), x.1 ∈ Vi i → tag x = i := fun i x hx => by
      rcases eq_or_ne (tag x) i with h | hne
      · exact h
      · exact False.elim (disjoint_left.mp (hVi_disj _ _ hne) (htag_mem x) hx)
    have hcard_D : (Fintype.card (Finset ↥Jall) : ℝ) ≤ ∏ i : Fin r, (2 : ℝ) ^ (Ji i).card := by
      rw [Fintype.card_finset, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat,
        Finset.prod_pow_eq_pow_sum, hJall_eq]
      exact pow_le_pow_right₀ (by norm_num) card_biUnion_le
    refine LayerInput.run μΞ condAmp hcond_norm zId
      (fun dId a => by rw [Finset.abs_prod]; exact (Finset.prod_eq_one fun _ _ => by cases qubitToBit _ <;> simp [signBit]).le)
      (fun dId p => by
        refine (integrable_const ((Fintype.card (Config ↥Vact) : ℝ) ^ 4)).mono' ?_
          (Filter.Eventually.of_forall fun ξ => ?_)
        · exact ((Complex.continuous_re.measurable.comp <|
            Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
              (Finset.measurable_sum _ fun a _ =>
                ((Complex.continuous_conj.measurable.comp (hcond_meas x a)).mul (hcond_meas y a)).mul
                  measurable_const).mul measurable_const).pow_const 2).aestronglyMeasurable
        · rw [Real.norm_eq_abs, measuredSquare, abs_of_nonneg (sq_nonneg _)]
          have hb := (Complex.abs_re_le_norm _).trans (form_reduced_norm_le (condAmp ξ) (hcond_norm ξ)
            (zId dId) (fun a => by rw [Finset.abs_prod]; exact (Finset.prod_eq_one fun _ _ => by cases qubitToBit _ <;> simp [signBit]).le) p)
          have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          rw [sq_abs] at hb2; linarith [show ((Fintype.card (Config ↥Vact) : ℝ) ^ 2) ^ 2 = (Fintype.card (Config ↥Vact) : ℝ) ^ 4 by ring])
      tag Urel eSeq lAct.length
      (fun j hj => by
        have hj' : j < lAct.reverse.length := by simpa using hj
        exact ⟨lAct.reverse[j], List.getElem?_eq_getElem hj',
          hprop_act _ (List.mem_reverse.mp (List.getElem_mem hj'))⟩)
      (fun j _ p hp => hins_act p (List.mem_reverse.mp (List.mem_of_getElem? hp)))
      marks (fun i A hA x hx => by
        simp only [marks, Finset.mem_coe, mem_image] at hA
        obtain ⟨c, hc, rfl⟩ := hA
        exact htag_eq_of_mem i x (mem_biUnion.mpr ⟨c, (mem_inter.mp (hint_sub i hc)).2,
          mem_preimage.mp (Finset.mem_coe.mp hx)⟩))
      fam fSeq
      (fun dId j hj p hp => by
        have hj' : j < lAct.reverse.length := by simpa using hj
        dsimp only [eSeq] at hp
        rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hp
        subst hp
        rw [List.getElem_reverse hj']
        have hk : (lAct.length - 1 - j) + 1 = lAct.length - j := by omega
        have hpass := avgPauliSq_haarPass μΞ condAmp hcond_norm hcond_meas (zId dId)
          (fun a => by rw [Finset.abs_prod]; exact (Finset.prod_eq_one fun _ _ => by cases qubitToBit _ <;> simp [signBit]).le)
          lAct hprop_act (lAct.length - 1 - j) (by omega)
        have heq1 : fSeq dId j = avgPauliSq μΞ condAmp (zId dId) lAct ((lAct.length - 1 - j) + 1) := by
          simp only [fSeq, hk]
        have heq2 : fSeq dId (j + 1) = avgPauliSq μΞ condAmp (zId dId) lAct (lAct.length - 1 - j) := by
          have : lAct.length - (j + 1) = lAct.length - 1 - j := by omega
          simp only [fSeq, this]
        rwa [heq1, heq2])
      (fun dId p => by simp only [fSeq, Nat.sub_self]; exact avgPauliSq_zero μΞ condAmp (zId dId) lAct p)
      (fun i => (Ji i).card) hcard_D (fun i => ?_)
    have hmass_eq : (∑ h ∈ permitted tag (fun j => optMatching (eSeq j)) lAct.length marks i,
        localWeight tag Urel eSeq lAct.length i h) =
        rectSwapMass L d (Vi i) (Pi i) (Ai i \ Ji i) ((intOcc i).image (cellSites L d)) := by
      have hlrev : lAct.reverse.length = lAct.length := List.length_reverse
      let lri := lAct.reverse.filter fun p => decide (tag p.1 = i)
      have hlri_map : lri.map (fun p => (p.1.1, p.2.1)) = (rectTermEdges L d (Vi i) (Pi i)).reverse := by
        have h2 : lri = (lAct.filter fun p => decide (tag p.1 = i)).reverse := List.filter_reverse
        rw [h2, List.map_reverse]
        congr 1
        have hfilt : ∀ (m : List (GatePos L d × (Site L × Site L)))
            (hm : ∀ g ∈ m, g ∈ lT_all),
            ((m.attach.map fun (x : {g // g ∈ m}) =>
              ((⟨x.1.2.1, (hlT_in_act x.1.2 (hlT_mem x.1 (hm x.1 x.2))).1⟩,
                ⟨x.1.2.2, (hlT_in_act x.1.2 (hlT_mem x.1 (hm x.1 x.2))).2⟩) : ↥Vact × ↥Vact)).filter
              fun p => decide (tag p.1 = i)).map (fun p => (p.1.1, p.2.1)) =
            (m.filter fun g => isTermGate d (Vi i) (Pi i) g.1).map Prod.snd := by
          intro m; induction m with
          | nil => intro _; simp
          | cons g rest ih =>
            intro hm
            have hgm := hm g List.mem_cons_self
            have hgt := (List.mem_filter.mp hgm).2
            have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp (List.mem_filter.mp hgm).1).2
            obtain ⟨j, hgj⟩ := (hterm_eq g.1).mp hgt
            have hgj' := hgj; simp only [isTermGate, decide_eq_true_eq] at hgj'
            have htj : tag ⟨g.2.1, (hlT_in_act g.2 (hlT_mem g hgm)).1⟩ = j :=
              htag_eq_of_mem j _ (by change g.2.1 ∈ Vi j; rw [hpe]; exact hgj'.1)
            have hdec : decide (tag ⟨g.2.1, (hlT_in_act g.2 (hlT_mem g hgm)).1⟩ = i) =
                isTermGate d (Vi i) (Pi i) g.1 := by
              rw [htj]; by_cases hij : j = i
              · subst hij; simp [hgj]
              · have hni : isTermGate d (Vi i) (Pi i) g.1 = false := by
                  cases hi' : isTermGate d (Vi i) (Pi i) g.1
                  · rfl
                  · simp only [isTermGate, decide_eq_true_eq] at hi'
                    exact False.elim (disjoint_left.mp (hVi_disj j i hij) hgj'.1 hi'.1)
                simp [hij, hni]
            simp only [List.attach_cons, List.map_cons, List.filter_cons, hdec, List.map_map,
              Function.comp_def]
            have hrec := ih (fun g' hg' => hm g' (List.mem_cons_of_mem g hg'))
            simp only [Function.comp_def] at hrec
            cases isTermGate d (Vi i) (Pi i) g.1 <;> simp [hrec]
        have hlAct_eq : lAct = lT_all.attach.map fun ⟨g, hg⟩ =>
            (⟨g.2.1, (hlT_in_act g.2 (hlT_mem g hg)).1⟩,
             ⟨g.2.2, (hlT_in_act g.2 (hlT_mem g hg)).2⟩) := by
          apply List.ext_getElem
          · simp [lAct, lT_edges, rectTermEdges, lT_all, isT]
          · intro k hk1 hk2
            simp [lAct, lT_edges, rectTermEdges, lT_all, isT]
        rw [hlAct_eq, hfilt lT_all (fun _ h => h), rectTermEdges, List.filter_filter]
        congr 1; refine List.filter_congr fun g _ => ?_
        cases hi' : isTermGate d (Vi i) (Pi i) g.1
        · simp
        · simp [isT, (hterm_eq g.1).mpr ⟨i, hi'⟩]
      have hlri_len : lri.length = (rectTermEdges L d (Vi i) (Pi i)).length := by
        have := congrArg List.length hlri_map; simpa using this
      have hU_img : (Urel ∩ region tag i).image Subtype.val = Ai i \ Ji i := by
        ext x; constructor
        · intro hx
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
          obtain ⟨haU, haR⟩ := mem_inter.mp ha
          have haA := (mem_inter.mp (mem_preimage.mp haU)).1
          have hta : tag a = i := (mem_filter.mp haR).2
          have haVi : a.1 ∈ Vi i := hta ▸ htag_mem a
          refine mem_sdiff.mpr ⟨?_, fun h => (mem_sdiff.mp a.2).2 (hJall_eq ▸ mem_biUnion.mpr ⟨i, mem_univ i, h⟩)⟩
          obtain ⟨j, _, haj⟩ := mem_biUnion.mp haA
          rcases eq_or_ne i j with rfl | hne
          · exact haj
          · exfalso; obtain ⟨c, hc, hac⟩ := mem_biUnion.mp haj
            exact disjoint_left.mp (hVi_disj i j hne) haVi (mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hac⟩)
        · intro hx
          obtain ⟨hxA, hxnJ⟩ := mem_sdiff.mp hx
          have hxVi : x ∈ Vi i := by
            obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hxA
            exact mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hxc⟩
          have hxnJa : x ∉ Jall := by
            rw [hJall_eq]; intro hm; obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hm
            rcases eq_or_ne i j with rfl | hne
            · exact hxnJ hxj
            · exact disjoint_left.mp (hVi_disj i j hne) hxVi (mem_filter.mp hxj).1
          have hxAct : x ∈ Vact := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hxVi⟩, hxnJa⟩
          exact mem_image.mpr ⟨⟨x, hxAct⟩, mem_inter.mpr
            ⟨mem_preimage.mpr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hxA⟩, hxAct⟩),
             mem_filter.mpr ⟨mem_univ _, htag_eq_of_mem i ⟨x, hxAct⟩ hxVi⟩⟩, rfl⟩
      have hreg_eq : (region tag i).image Subtype.val = Vi i \ Ji i := by
        ext x; constructor
        · intro hx
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
          have hta : tag a = i := (mem_filter.mp ha).2
          exact mem_sdiff.mpr ⟨hta ▸ htag_mem a,
            fun h => (mem_sdiff.mp a.2).2 (hJall_eq ▸ mem_biUnion.mpr ⟨i, mem_univ i, h⟩)⟩
        · intro hx
          obtain ⟨hxVi, hxnJ⟩ := mem_sdiff.mp hx
          have hxnJa : x ∉ Jall := by
            rw [hJall_eq]; intro hm; obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hm
            rcases eq_or_ne i j with rfl | hne
            · exact hxnJ hxj
            · exact disjoint_left.mp (hVi_disj i j hne) hxVi (mem_filter.mp hxj).1
          have hxAct : x ∈ Vact := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hxVi⟩, hxnJa⟩
          exact mem_image.mpr ⟨⟨x, hxAct⟩, mem_filter.mpr ⟨mem_univ _, htag_eq_of_mem i ⟨x, hxAct⟩ hxVi⟩, rfl⟩
      have hcone_c : ∀ c ∈ intOcc i,
          Subtype.val '' cone (fun j => optMatching (eSeq j))
            (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact) lAct.length =
          cone (fun j => optMatching (rectHeisSeq L d (Vi i) (Pi i) j)) (cellSites L d c : Set (Site L))
            (rectTermEdges L d (Vi i) (Pi i)).length := by
        intro c hc
        have hA_tag : ∀ x ∈ (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact),
            tag x = i := fun x hx =>
          htag_eq_of_mem i x (mem_biUnion.mpr ⟨c, (mem_inter.mp (hint_sub i hc)).2, mem_preimage.mp hx⟩)
        have hcf := cone_filter_image Vact tag i _ hA_tag lAct.reverse
          (fun p hp => hins_act p (List.mem_reverse.mp hp))
        rw [hlrev] at hcf
        rw [hcf]
        have hA_img : Subtype.val '' (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact) =
            (cellSites L d c : Set (Site L)) := by
          ext x; simp only [Set.mem_image, Finset.mem_coe, mem_preimage, Subtype.exists]
          constructor
          · rintro ⟨a, _, ha, rfl⟩; exact ha
          · intro hx
            have hxV : x ∈ Vi i := mem_biUnion.mpr ⟨c, (mem_inter.mp (hint_sub i hc)).2, hx⟩
            have hxnJ : x ∉ Jall := by
              rw [hJall_eq]; intro hm; obtain ⟨j, _, hxj⟩ := mem_biUnion.mp hm
              rcases eq_or_ne i j with rfl | hne
              · exact disjoint_left.mp (hint_touched i c hc) hx hxj
              · exact disjoint_left.mp (hVi_disj i j hne) hxV (mem_filter.mp hxj).1
            exact ⟨x, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hxV⟩, hxnJ⟩, hx, rfl⟩
        rw [hA_img, ← hlri_len]
        exact cone_congr _ _ _ _ fun j _ => by dsimp only [rectHeisSeq, lri]; rw [← hlri_map]
      unfold rectSwapMass
      dsimp only
      have hw_eq : ∀ h : Piece tag i,
          localWeight tag Urel eSeq lAct.length i h =
          swapFlow (Ai i \ Ji i) (rectHeisSeq L d (Vi i) (Pi i))
            (rectTermEdges L d (Vi i) (Pi i)).length (h.val.image Subtype.val) := by
        intro h
        have h1 := localWeight_filter_list tag Urel i lAct.reverse
          (fun p hp => hins_act p (List.mem_reverse.mp hp)) h
        rw [hlrev] at h1
        rw [h1]
        have h2 := swapFlow_image_val Vact (Urel ∩ region tag i) lri (h.val.image Subtype.val)
        have hsub : h.val.image Subtype.val ⊆ Vact := fun x hx => by
          obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.2
        rw [dif_pos hsub, hU_img] at h2
        have hpre : (h.val.image Subtype.val).preimage Subtype.val Subtype.val_injective.injOn = h.val := by
          ext a; simp
        rw [hpre] at h2
        rw [← h2, ← hlri_len]
        exact swapFlow_congr _ _ _ _ (fun j _ => by dsimp only [rectHeisSeq]; rw [← hlri_map]) _
      have hperm_iff : ∀ h : Piece tag i,
          h ∈ permitted tag (fun j => optMatching (eSeq j)) lAct.length marks i ↔
            ∀ A ∈ marks i, ∃ x ∈ cone (fun j => optMatching (eSeq j)) A lAct.length, x ∈ h.val :=
        fun h => by simp only [permitted, mem_filter, mem_univ, true_and]
      let Psub : Finset (Finset (Site L)) := univ.filter fun S : Finset (Site L) =>
          S ⊆ Vi i \ Ji i ∧ ∀ C ∈ (intOcc i).image (cellSites L d),
            ∃ x ∈ cone (fun j => optMatching (rectHeisSeq L d (Vi i) (Pi i) j)) (C : Set (Site L))
              (rectTermEdges L d (Vi i) (Pi i)).length, x ∈ S
      let Pall_S : Finset (Finset (Site L)) := univ.filter fun S : Finset (Site L) =>
          S ⊆ Vi i ∧ ∀ C ∈ (intOcc i).image (cellSites L d),
            ∃ x ∈ cone (fun j => optMatching (rectHeisSeq L d (Vi i) (Pi i) j)) (C : Set (Site L))
              (rectTermEdges L d (Vi i) (Pi i)).length, x ∈ S
      rw [sum_congr rfl fun h _ => hw_eq h]
      refine (Finset.sum_nbij' (t := Psub)
        (fun h : Piece tag i => h.val.image Subtype.val)
        (fun S => ⟨(S.preimage Subtype.val Subtype.val_injective.injOn).filter (fun x => tag x = i),
          mem_powerset.mpr (filter_subset_filter _ (subset_univ _))⟩) ?_ ?_ ?_ ?_ ?_).trans
        (Finset.sum_subset (s₂ := Pall_S) ?_ ?_)
      · intro h hh
        have hhm := (hperm_iff h).mp hh
        have hsub : h.val.image Subtype.val ⊆ Vi i \ Ji i := by
          rw [← hreg_eq]; exact image_subset_image (mem_powerset.mp h.2)
        refine mem_filter.mpr ⟨mem_univ _, hsub, fun C hC => ?_⟩
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
        have hA : (((cellSites L d c).preimage Subtype.val Subtype.val_injective.injOn : Finset ↥Vact) : Set ↥Vact) ∈ marks i :=
          Finset.mem_coe.mpr (mem_image.mpr ⟨c, hc, rfl⟩)
        obtain ⟨x, hx, hxh⟩ := hhm _ hA
        rw [← hcone_c c hc]
        exact ⟨x.1, ⟨x, hx, rfl⟩, mem_image_of_mem _ hxh⟩
      · intro S hS
        obtain ⟨hsub, hhit⟩ := (mem_filter.mp hS).2
        refine (hperm_iff _).mpr fun A hA => ?_
        obtain ⟨c, hc, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨x, hx, hxS⟩ := hhit (cellSites L d c) (mem_image_of_mem _ hc)
        rw [← hcone_c c hc] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        refine ⟨y, hy, mem_filter.mpr ⟨mem_preimage.mpr hxS, ?_⟩⟩
        exact htag_eq_of_mem i y (mem_sdiff.mp (hsub hxS)).1
      · intro h _; apply Subtype.ext; ext x
        simp only [mem_filter, mem_preimage, mem_image, Subtype.exists]
        constructor
        · rintro ⟨⟨a, _, ha, hax⟩, _⟩
          have : (⟨a, ‹_›⟩ : ↥Vact) = x := Subtype.ext hax
          rwa [← this]
        · intro hx
          have htx : tag x = i := (mem_filter.mp (mem_powerset.mp h.2 hx)).2
          exact ⟨⟨x.1, x.2, hx, rfl⟩, htx⟩
      · intro S hS; ext x
        obtain ⟨hsub, _⟩ := (mem_filter.mp hS).2
        simp only [mem_image, mem_filter, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨a, _, ⟨haS, _⟩, rfl⟩; exact haS
        · intro hxS
          have hxm : x ∈ Vi i \ Ji i := hsub hxS
          rw [← hreg_eq] at hxm
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hxm
          exact ⟨y.1, y.2, ⟨hxS, (mem_filter.mp hy).2⟩, rfl⟩
      · intro _ _; rfl
      · intro S hS
        obtain ⟨hsub, hhit⟩ := (mem_filter.mp hS).2
        exact mem_filter.mpr ⟨mem_univ _, hsub.trans sdiff_subset, hhit⟩
      · intro S hS hnS
        obtain ⟨hsub, hhit⟩ := (mem_filter.mp hS).2
        have hn : ¬ S ⊆ Vi i \ Ji i := fun h => hnS (mem_filter.mpr ⟨mem_univ _, h, hhit⟩)
        exact swapFlow_support (Vi i \ Ji i) (Ai i \ Ji i)
          (sdiff_subset_sdiff (fun x hx => by
            obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
            exact mem_biUnion.mpr ⟨c, (mem_inter.mp hc).2, hxc⟩) subset_rfl)
          (rectHeisSeq L d (Vi i) (Pi i))
          (fun j p hp => by
            have hm := List.mem_reverse.mp (List.mem_of_getElem? hp)
            simp only [rectTermEdges, List.mem_map, List.mem_filter] at hm
            obtain ⟨g, ⟨hgm, hgt⟩, rfl⟩ := hm
            have hpe := ((mem_allGatesFrom_iff _ g.1 g.2).mp hgm).2
            have hgt' := hgt; simp only [isTermGate, decide_eq_true_eq] at hgt'
            rw [hpe]
            refine ⟨mem_sdiff.mpr ⟨hgt'.1, fun h => ?_⟩, mem_sdiff.mpr ⟨hgt'.2.1, fun h => ?_⟩⟩
            · exact ((mem_filter.mp h).2 g.2 (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hgm, hgt⟩, rfl⟩)).1 (congrArg Prod.fst hpe.symm)
            · exact ((mem_filter.mp h).2 g.2 (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hgm, hgt⟩, rfl⟩)).2 (congrArg Prod.snd hpe.symm))
          _ S hn
    rw [hmass_eq]
    exact sched i
  exact LayerEndpoint.records hfl_rect hfl_b xs hxs_len hint_g hcorner hdisint hlayer

end
end FinalLayer.Repaired
