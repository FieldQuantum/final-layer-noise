import Unconditional.TerminalCircuit
import Unconditional.CellGrid
import Unconditional.Defects

/-! Forward collision `Schedule Z_*` on the growing terminal region
`V_s = {x ∈ V : dist(x, P) > d - s}` (SM Sec. III.C), together with
the `L¹`-shell cardinality bound around `P = nearBdy d V A` and the
time-reversal upper bound `∑ S, swapFlow U lateEdges.reverse ≤ ∑ S, swapFlow V lateEdges`. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real
noncomputable section

/-! ### 1. Purely algebraic time-reversal inequality for total swap mass -/

private def ind03 {V : Type} [Fintype V] (q : Word V) : ℝ :=
  if ∀ x, q x = 0 ∨ q x = 3 then 1 else 0

private theorem swapCoeff_sum_ind03 {V : Type} [DecidableEq V] [Fintype V] (S : Finset V) :
    ∑ q : Word V, swapCoeff S q * ind03 q = 1 := by
  have hterm : ∀ q : Word V, swapCoeff S q * ind03 q =
      ∏ x : V, if x ∈ S then (if q x = 0 ∨ q x = 3 then (1 / 2 : ℝ) else 0)
        else (if q x = 0 then 1 else 0) := by
    intro q
    simp only [swapCoeff, ind03, mul_ite, mul_one, mul_zero]
    by_cases h03 : ∀ x, q x = 0 ∨ q x = 3
    · rw [if_pos h03]
      by_cases hS : ∀ x, q x ≠ 0 → x ∈ S
      · rw [if_pos hS]
        have hf : ∀ x : V, (if x ∈ S then (if q x = 0 ∨ q x = 3 then (1 / 2 : ℝ) else 0)
            else (if q x = 0 then 1 else 0)) = if x ∈ S then 1 / 2 else 1 := by
          intro x; by_cases hx : x ∈ S
          · simp [hx, h03 x]
          · simp [hx, show q x = 0 from not_not.mp (mt (hS x) hx)]
        rw [prod_congr rfl fun x _ => hf x, Finset.prod_ite, filter_mem_eq_inter, univ_inter,
          prod_const, prod_const_one, mul_one]
      · rw [if_neg hS]; push_neg at hS; obtain ⟨x, hqx, hxn⟩ := hS
        symm; exact Finset.prod_eq_zero (mem_univ x) (by simp [hxn, hqx])
    · rw [if_neg h03]; push_neg at h03; obtain ⟨x, h0, h3⟩ := h03
      symm; exact Finset.prod_eq_zero (mem_univ x) (by by_cases hx : x ∈ S <;> simp [hx, h0, h3])
  rw [sum_congr rfl fun q _ => hterm q]
  rw [show (∑ q : Word V, ∏ x : V, if x ∈ S then if q x = 0 ∨ q x = 3 then (1 / 2 : ℝ) else 0
        else if q x = 0 then 1 else 0) =
      ∏ x : V, ∑ c : PLabel, if x ∈ S then if c = 0 ∨ c = 3 then (1 / 2 : ℝ) else 0
        else if c = 0 then 1 else 0 from
    (Fintype.prod_sum fun (x : V) (c : PLabel) => if x ∈ S then if c = 0 ∨ c = 3 then (1 / 2 : ℝ) else 0
        else if c = 0 then 1 else 0).symm]
  exact Finset.prod_eq_one fun x _ => by
    by_cases hx : x ∈ S <;> simp [hx, Fin.sum_univ_four]
    all_goals norm_num

private theorem evolve_congr_word {V : Type} [DecidableEq V] [Fintype V]
    (E : ℕ → Matching V) (c : Word V → ℝ)
    (hc : ∀ p₁ p₂ : Word V, wordSupport p₁ = wordSupport p₂ → c p₁ = c p₂)
    (k : ℕ) (q₁ q₂ : Word V) (hq : wordSupport q₁ = wordSupport q₂) :
    evolve E c k q₁ = evolve E c k q₂ := by
  have hperm : ∀ (q : Word V) (perm : V → Equiv.Perm PLabel),
      (∀ x, perm x 0 = 0) →
      ∀ (M : Matching V) (p : Word V),
        layerKernel M (fun x => perm x (p x)) (fun x => perm x (q x)) = layerKernel M p q := by
    intro q perm hπ0 M p
    simp only [layerKernel]
    have hi : (∀ x, idleWire M x → perm x (p x) = perm x (q x)) ↔ (∀ x, idleWire M x → p x = q x) :=
      forall_congr' fun x => imp_congr_right fun _ => (perm x).injective.eq_iff
    rw [hi]; split_ifs
    · apply prod_congr rfl; intro e _
      have h0 : ∀ (a : PairLabel), (perm e.1 a.1, perm e.2 a.2) = (0, 0) ↔ a = (0, 0) := fun ⟨a1, a2⟩ => by
        simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(perm e.1).injective (h1.trans (hπ0 e.1).symm),
            (perm e.2).injective (h2.trans (hπ0 e.2).symm)⟩,
          fun ⟨h1, h2⟩ => ⟨by rw [h1, hπ0 e.1], by rw [h2, hπ0 e.2]⟩⟩
      simp only [readPair, pairKernel, h0 (p e.1, p e.2), h0 (q e.1, q e.2)]
    · rfl
  have hex_perm : ∃ perm : V → Equiv.Perm PLabel, (∀ x, perm x 0 = 0) ∧ ∀ x, perm x (q₁ x) = q₂ x := by
    have h1 : ∀ a b : PLabel, (a ≠ 0 ↔ b ≠ 0) → ∃ σ : Equiv.Perm PLabel, σ 0 = 0 ∧ σ a = b := by
      intro a b hab
      by_cases ha : a = 0
      · have hb : b = 0 := not_not.mp (fun h => hab.mpr h ha)
        exact ⟨1, rfl, by simp [ha, hb]⟩
      · have hb : b ≠ 0 := hab.mp ha
        exact ⟨Equiv.swap a b, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb),
          Equiv.swap_apply_left a b⟩
    choose perm hπ using fun x => h1 (q₁ x) (q₂ x) (by
      have := Finset.ext_iff.mp hq x; simpa [wordSupport] using this)
    exact ⟨perm, fun x => (hπ x).1, fun x => (hπ x).2⟩
  obtain ⟨perm, hπ0, hπq⟩ := hex_perm
  have hpi : ∀ j (q : Word V), evolve E c j (fun x => perm x (q x)) = evolve E c j q := by
    intro j; induction j with
    | zero =>
      intro q; apply hc; ext x; simp only [wordSupport, mem_filter, mem_univ, true_and]
      exact ⟨fun h h0 => h (by rw [h0, hπ0 x]), fun h h0 => h ((perm x).injective (h0.trans (hπ0 x).symm))⟩
    | succ j ih =>
      intro q; simp only [evolve]
      let eW : Equiv.Perm (Word V) := Equiv.piCongrRight perm
      rw [← Equiv.sum_comp eW]
      apply sum_congr rfl; intro p _
      change evolve E c j (fun x => perm x (p x)) *
          layerKernel (E j) (fun x => perm x (p x)) (fun x => perm x (q x)) = _
      rw [ih p, hperm q perm hπ0 (E j) p]
  rw [← hpi k q₁]; congr 1; exact funext hπq

private theorem sum_word_ind03_eq_relaxed {V : Type} [DecidableEq V] [Fintype V]
    (g : Word V → ℝ) (hg : ∀ q₁ q₂, wordSupport q₁ = wordSupport q₂ → g q₁ = g q₂) :
    ∑ q : Word V, g q * ind03 q = ∑ q : Word V, g q * relaxed univ q := by
  have hrel : ∀ q : Word V, relaxed univ q = (1 / 3 : ℝ) ^ (wordSupport q).card := fun q => by
    unfold relaxed
    have : ∀ x : V, relaxedSite (color univ x) (q x) = if x ∈ wordSupport q then 1 / 3 else 1 := fun x => by
      by_cases hx : q x = 0 <;> simp [relaxedSite, color, wordSupport, hx]
    rw [prod_congr rfl fun x _ => this x, Finset.prod_ite, filter_mem_eq_inter, univ_inter,
      prod_const, prod_const_one, mul_one]
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordSupport) (t := (univ : Finset (Finset V)))
      (fun _ _ => mem_univ _)]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordSupport) (t := (univ : Finset (Finset V)))
      (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro S _
  have hcard : (univ.filter fun q : Word V => wordSupport q = S).card = 3 ^ S.card := by
    let T := ↥S → {c : PLabel // c ≠ 0}
    have hbij : (univ.filter fun q : Word V => wordSupport q = S).card = Fintype.card T := by
      refine Finset.card_bij (fun q hq x => ⟨q x.1, by
        have := (Finset.ext_iff.mp (mem_filter.mp hq).2 x.1).mpr x.2
        simpa [wordSupport] using this⟩)
        (fun _ _ => mem_univ _)
        (fun q₁ h₁ q₂ h₂ heq => funext fun x => by
          by_cases hx : x ∈ S
          · exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
          · have e1 : q₁ x = 0 := not_not.mp fun h => hx ((Finset.ext_iff.mp (mem_filter.mp h₁).2 x).mp (by simp [wordSupport, h]))
            have e2 : q₂ x = 0 := not_not.mp fun h => hx ((Finset.ext_iff.mp (mem_filter.mp h₂).2 x).mp (by simp [wordSupport, h]))
            rw [e1, e2])
        (fun f _ => ⟨fun x => if hx : x ∈ S then (f ⟨x, hx⟩).1 else 0,
          mem_filter.mpr ⟨mem_univ _, by
            ext x; by_cases hx : x ∈ S
            · simp [wordSupport, hx, (f ⟨x, hx⟩).2]
            · simp [wordSupport, hx]⟩,
          funext fun ⟨x, hx⟩ => Subtype.ext (dif_pos hx)⟩)
    rw [hbij]; simp [T, Fintype.card_fun, PLabel]
  have hL : (∑ q ∈ univ.filter fun q => wordSupport q = S, g q * relaxed univ q) =
      g (zWord S) := by
    have : ∀ q ∈ univ.filter fun q => wordSupport q = S, g q * relaxed univ q =
        g (zWord S) * (1 / 3 : ℝ) ^ S.card := fun q hq => by
      have hs := (mem_filter.mp hq).2
      rw [hg q (zWord S) (hs.trans (wordSupport_zWord S).symm), hrel q, hs]
    rw [sum_congr rfl this, sum_const, hcard, nsmul_eq_mul]
    rw [mul_left_comm, one_div, inv_pow, Nat.cast_pow]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hR : (∑ q ∈ univ.filter fun q => wordSupport q = S, g q * ind03 q) = g (zWord S) := by
    rw [Finset.sum_eq_single (zWord S)]
    · simp [ind03, zWord]
    · intro q hq hne
      have hs := (mem_filter.mp hq).2
      have hnot : ¬ ∀ x, q x = 0 ∨ q x = 3 := by
        intro h03; apply hne; funext x
        by_cases hx : x ∈ S
        · have hqx : q x ≠ 0 := by
            have := (Finset.ext_iff.mp hs x).mpr hx; simpa [wordSupport] using this
          simp [zWord, hx, (h03 x).resolve_left hqx]
        · have hqx : q x = 0 := not_not.mp fun h => hx ((Finset.ext_iff.mp hs x).mp (by simp [wordSupport, h]))
          simp [zWord, hx, hqx]
      simp [ind03, hnot]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_univ (zWord S), wordSupport_zWord S⟩) h
  rw [hL, hR]

private theorem evolve_list_adj {V : Type} [DecidableEq V] [Fintype V]
    (l : List (Matching V)) (a b : Word V → ℝ) :
    ∑ q : Word V, evolve (fun j => l[j]?.getD ∅) a l.length q * b q =
      ∑ p : Word V, a p * evolve (fun j => l.reverse[j]?.getD ∅) b l.length p := by
  have hec : ∀ (E₁ E₂ : ℕ → Matching V) (c : Word V → ℝ) (k : ℕ),
      (∀ j < k, E₁ j = E₂ j) → ∀ q, evolve E₁ c k q = evolve E₂ c k q := by
    intro E₁ E₂ c k hE; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro q; simp only [evolve, hE k (Nat.lt_succ_self k)]
      exact sum_congr rfl fun p _ => congrArg (· * _) (ih (fun j hj => hE j (Nat.lt_succ_of_lt hj)) p)
  have hev_cons : ∀ (M : Matching V) (r : List (Matching V)) (c : Word V → ℝ) (q : Word V),
      evolve (fun j => (M :: r)[j]?.getD ∅) c (r.length + 1) q =
        evolve (fun j => r[j]?.getD ∅) (fun p' => ∑ p, c p * layerKernel M p p') r.length q := by
    intro M r c
    suffices h : ∀ k (E : ℕ → Matching V) (q : Word V),
        evolve E c (k + 1) q = evolve (fun j => E (j + 1)) (fun p' => ∑ p, c p * layerKernel (E 0) p p') k q by
      intro q; exact h r.length (fun j => (M :: r)[j]?.getD ∅) q
    intro k E; induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q; simp only [evolve]
      exact sum_congr rfl fun p _ => congrArg (· * _) (ih p)
  induction l generalizing a b with
  | nil => simp [evolve]
  | cons M rest ih =>
    rw [List.length_cons, sum_congr rfl fun q _ => congrArg (· * b q) (hev_cons M rest a q)]
    rw [ih (fun p' => ∑ p, a p * layerKernel M p p') b]
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro p _
    rw [← Finset.mul_sum]
    congr 1
    rw [List.reverse_cons]
    have hlen : (rest.reverse ++ [M]).length = rest.length + 1 := by simp
    rw [evolve]
    have hlast : (rest.reverse ++ [M])[rest.length]?.getD ∅ = M := by
      have : rest.length = rest.reverse.length := by simp
      conv_lhs => rw [this]
      rw [List.getElem?_concat_length]; rfl
    rw [hlast]
    apply sum_congr rfl; intro q _
    rw [hec (fun j => (rest.reverse ++ [M])[j]?.getD ∅) (fun j => rest.reverse[j]?.getD ∅) b rest.length
      (fun j hj => congrArg (fun o => o.getD ∅) (List.getElem?_append_left (show j < rest.reverse.length by simpa using hj))),
      mul_comm, layer_symm]

/-- Total swap mass upper bound by time reversal (SM Sec. III.C, Eq. S17-S18). -/
theorem total_swapFlow_le_reverse {V : Type} [DecidableEq V] [Fintype V]
    (U : Finset V) (l : List (V × V)) (hprop : ∀ e ∈ l, e.1 ≠ e.2) :
    (∑ S : Finset V, swapFlow U (fun j => l.reverse[j]?) l.length S) ≤
      ∑ S : Finset V, swapFlow univ (fun j => l[j]?) l.length S := by
  let El : List (Matching V) := l.map fun e => {e}
  have hsum_eq : ∀ (W : Finset V) (m : List (V × V)), (∀ e ∈ m, e.1 ≠ e.2) →
      (∑ S : Finset V, swapFlow W (fun j => m[j]?) m.length S) =
        ∑ q : Word V, evolve (fun j => (m.map fun e => ({e} : Matching V))[j]?.getD ∅)
          (relaxed W) m.length q * ind03 q := by
    intro W m hm
    have hfb : ∀ q, evolve (fun j => (m.map fun e => ({e} : Matching V))[j]?.getD ∅)
          (relaxed W) m.length q = ∑ S, swapFlow W (fun j => m[j]?) m.length S * swapCoeff S q :=
      flow_basis W _ _ m.length fun j hj =>
        ⟨m[j], List.getElem?_eq_getElem hj, hm m[j] (List.getElem_mem hj), by
          rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl⟩
    simp_rw [hfb, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun S _ => by rw [← Finset.mul_sum, swapCoeff_sum_ind03, mul_one]
  have hrev_len : l.reverse.length = l.length := List.length_reverse
  rw [hsum_eq univ l hprop]
  conv_lhs => rw [← hrev_len]
  rw [hsum_eq U l.reverse (fun e he => hprop e (List.mem_reverse.mp he)), hrev_len]
  have hrel_le : ∀ p, relaxed U p ≤ relaxed univ p := fun p =>
    Finset.prod_le_prod (fun x _ => by unfold relaxedSite; split_ifs <;> norm_num)
      (fun x _ => by by_cases hx : x ∈ U <;> by_cases hp : p x = 0 <;> norm_num [relaxedSite, color, hx, hp])
  have hstep1 : (∑ q, evolve (fun j => (l.reverse.map fun e => ({e} : Matching V))[j]?.getD ∅)
        (relaxed U) l.length q * ind03 q) ≤
      ∑ q, evolve (fun j => (l.reverse.map fun e => ({e} : Matching V))[j]?.getD ∅)
        (relaxed univ) l.length q * ind03 q :=
    sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (evolve_mono _ hrel_le l.length q)
      (by unfold ind03; split_ifs <;> norm_num)
  apply hstep1.trans
  have hsym : ∀ p₁ p₂ : Word V, wordSupport p₁ = wordSupport p₂ →
      relaxed (univ : Finset V) p₁ = relaxed (univ : Finset V) p₂ := by
    intro p₁ p₂ h
    unfold relaxed; apply prod_congr rfl; intro x _
    have hx : p₁ x = 0 ↔ p₂ x = 0 := by
      have := Finset.ext_iff.mp h x; simp [wordSupport] at this; tauto
    by_cases h1 : p₁ x = 0
    · simp [relaxedSite, h1, hx.mp h1]
    · simp [relaxedSite, h1, mt hx.mpr h1]
  apply le_of_eq
  rw [sum_word_ind03_eq_relaxed (V := V) _ (evolve_congr_word (V := V) _ _ hsym _)]
  have hmap_rev : l.reverse.map (fun e => ({e} : Matching V)) = El.reverse := List.map_reverse
  have hEl_len : El.length = l.length := by simp [El]
  rw [hmap_rev, ← hEl_len]
  have hadj := evolve_list_adj El (relaxed univ) (relaxed univ)
  rw [sum_congr rfl (fun _ _ => mul_comm _ (relaxed (univ : Finset V) _)), ← hadj]
  exact (sum_word_ind03_eq_relaxed (V := V) _ (evolve_congr_word (V := V) _ _ hsym _)).symm

/-! ### 2. `L¹`-shell cardinality bound around `nearBdy` of a cell rectangle -/

/-- Distance from a natural number `x` to the closed interval `[a, b]`. -/
def dist1D (x a b : ℕ) : ℕ := if x < a then a - x else if b < x then x - b else 0

def ptDist (p q : Point) : ℕ :=
  Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2)

private theorem ptDist_symm (p q : Point) : ptDist p q = ptDist q p := by
  unfold ptDist; omega

private theorem ptDist_triangle (p q r : Point) : ptDist p r ≤ ptDist p q + ptDist q r := by
  unfold ptDist; omega

private theorem horiz_seg_shell_card (a b y₀ r w : ℕ) (hab : a ≤ b)
    (S : Finset Point)
    (hS : ∀ p ∈ S, (∃ u, a ≤ u ∧ u ≤ b ∧ ptDist p (u, y₀) < r + w) ∧
      (∀ u, a ≤ u → u ≤ b → r ≤ ptDist p (u, y₀))) :
    S.card ≤ (b - a + 2 * (r + w) + 1) * (2 * w) := by
  let xs := Ico (a - (r + w)) (b + (r + w) + 1)
  let ys : ℕ → Finset ℕ := fun x =>
    let dx := dist1D x a b
    let lo := r - dx
    let hi := r + w - dx
    Ico (y₀ + lo) (y₀ + hi) ∪ Ico (y₀ + 1 - hi) (y₀ + 1 - lo)
  have hsub : S ⊆ (xs.sigma ys).map ⟨fun q => (q.1, q.2), fun p q h => by
      cases p; cases q; simp_all⟩ := by
    intro p hp
    obtain ⟨⟨u, hua, hub, hlt⟩, hge⟩ := hS p hp
    have hpu := hlt
    unfold ptDist at hpu
    have hpx : p.1 ∈ xs := mem_Ico.mpr ⟨by omega, by omega⟩
    let u₀ := min b (max a p.1)
    have hu0a : a ≤ u₀ := le_min hab (le_max_left _ _)
    have hu0b : u₀ ≤ b := min_le_left _ _
    have hmin_ge := hge u₀ hu0a hu0b
    unfold ptDist at hmin_ge
    have hdx_eq : dist1D p.1 a b = Int.natAbs ((p.1 : ℤ) - u₀) := by
      unfold dist1D; dsimp only [u₀]; rw [min_def, max_def]; split_ifs <;> omega
    have hdx_le : dist1D p.1 a b ≤ Int.natAbs ((p.1 : ℤ) - u) := by
      unfold dist1D; split_ifs <;> omega
    have hpy : p.2 ∈ ys p.1 := by
      simp only [ys, mem_union, mem_Ico]
      rcases le_or_lt y₀ p.2 with h1 | h1
      · left; omega
      · right; omega
    exact mem_map.mpr ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨hpx, hpy⟩, rfl⟩
  calc S.card ≤ _ := card_le_card hsub
    _ = ∑ x ∈ xs, (ys x).card := by rw [card_map, card_sigma]
    _ ≤ ∑ _x ∈ xs, 2 * w := sum_le_sum fun x _ => by
        dsimp only [ys]
        calc (Ico _ _ ∪ Ico _ _).card ≤ (Ico _ _).card + (Ico _ _).card := card_union_le _ _
          _ ≤ w + w := by simp only [Nat.card_Ico]; omega
          _ = 2 * w := by ring
    _ = xs.card * (2 * w) := by rw [sum_const, smul_eq_mul]
    _ ≤ (b - a + 2 * (r + w) + 1) * (2 * w) :=
        Nat.mul_le_mul_right _ (by simp only [xs, Nat.card_Ico]; omega)

private theorem vert_seg_shell_card (x₀ a b r w : ℕ) (hab : a ≤ b) (S : Finset Point)
    (hS : ∀ p ∈ S, (∃ v, a ≤ v ∧ v ≤ b ∧ ptDist p (x₀, v) < r + w) ∧
      (∀ v, a ≤ v → v ≤ b → r ≤ ptDist p (x₀, v))) :
    S.card ≤ (b - a + 2 * (r + w) + 1) * (2 * w) := by
  let S' := S.image Prod.swap
  have hcard : S.card = S'.card := (card_image_of_injective S Prod.swap_injective).symm
  rw [hcard]
  refine (horiz_seg_shell_card a b x₀ r w hab S' fun q hq => ?_)
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  obtain ⟨⟨v, hva, hvb, hlt⟩, hge⟩ := hS p hp
  have hsw : ∀ v, ptDist p.swap (v, x₀) = ptDist p (x₀, v) := fun v => by unfold ptDist; dsimp; omega
  exact ⟨⟨v, hva, hvb, by rwa [hsw]⟩, fun v h1 h2 => by rw [hsw]; exact hge v h1 h2⟩

set_option maxHeartbeats 2000000 in
/-- Shell of width `w` at distance `[r, r + w)` from `P = nearBdy d V A` inside a cell rectangle
has at most `2800 * b * d` points whenever `r ≤ d + 5` and `d ≥ 1` (with `w ≤ 5`). -/
theorem nearBdy_shell_card_le {L d ax bx ay by_ : ℕ} (hd : 1 ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (hax : ax < bx) (hay : ay < by_)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d)
    (occ : Finset Point) (hocc : occ ⊆ boxCells ax bx ay by_)
    (r w : ℕ) (hr : r ≤ d + 5) (hw : w ≤ 5) :
    let V := cellRect L d ax bx ay by_
    let A := occ.biUnion (cellSites L d)
    let P := nearBdy d V A
    let b := (occ ∩ artSideCells (numCells L d) ax bx ay by_).card
    let sh := V.filter fun x => (∃ p ∈ P, siteDist x p < r + w) ∧ (∀ p ∈ P, r ≤ siteDist x p)
    sh.card ≤ 2800 * b * d := by
  intro V A P b sh
  set M := numCells L d
  set x0 := partStart L M ax
  set x1 := partStart L M bx
  set y0 := partStart L M ay
  set y1 := partStart L M by_
  have hM : 0 < M := numCells_pos hd hL
  have hML : M ≤ L := numCells_le_L hd hL
  have hmemV : ∀ z : Site L, z ∈ V ↔ x0 ≤ z.1.1 ∧ z.1.1 < x1 ∧ y0 ≤ z.2.1 ∧ z.2.1 < y1 :=
    fun z => mem_cellRect_iff hd hL hbx hby z
  have hcw : 20 * d ≤ L / M := (cellWidth_bounds hd hL).1
  have hstep_lo : ∀ k : ℕ, partStart L M k + 20 * d ≤ partStart L M (k + 1) := fun k => by
    have h : 20 * d ≤ partStart L M (k + 1) - partStart L M k := (cellStart_step_bounds hd hL k).1
    omega
  have hP_sub_art : ∀ c ∈ occ, ∀ x ∈ cellSites L d c, ∀ p ∈ artBdy V,
      siteDist p x ≤ 2 * d + 1 → c ∈ artSideCells M ax bx ay by_ := by
    intro c hc x hx p hp hpx
    have hcb := hocc hc
    have ⟨hcx, hcy⟩ := mem_product.mp hcb
    rw [mem_Ico] at hcx hcy
    have hx_in : partStart L M c.1 ≤ x.1.1 ∧ x.1.1 < partStart L M (c.1 + 1) ∧
        partStart L M c.2 ≤ x.2.1 ∧ x.2.1 < partStart L M (c.2 + 1) :=
      (mem_cellRect_iff hd hL (show c.1 + 1 ≤ M by omega) (show c.2 + 1 ≤ M by omega) x).mp
        (by rwa [← cellSites_eq_cellRect])
    obtain ⟨hpV, q, hqV, hpq⟩ := mem_filter.mp hp
    rw [hmemV] at hpV
    have hq_not := mt (hmemV q).mpr hqV
    simp only [not_and_or, not_le, not_lt] at hq_not
    simp only [siteDist] at hpq hpx
    refine mem_filter.mpr ⟨hcb, ?_⟩
    rcases hq_not with hq1 | hq2 | hq3 | hq4
    · have hpx0 : p.1.1 = x0 := by omega
      have hax0 : 0 < ax := by
        by_contra h0; have : ax = 0 := by omega
        subst this; simp [x0, partStart_zero] at hq1
      left; refine ⟨?_, hax0⟩
      by_contra hne
      have hgap := partStart_add_ge (L := L) (M := M) (show ax + 1 ≤ c.1 by omega)
      have hstep : x0 + 20 * d ≤ partStart L M (ax + 1) := hstep_lo ax
      omega
    · have hpx1 : p.1.1 + 1 = x1 := by omega
      have hbxM : bx < M := by
        by_contra hge
        have hbe : bx = M := by omega
        have hx1L : x1 = L := by change partStart L M bx = L; rw [hbe, partStart_end hM]
        have := q.1.2; omega
      right; left; refine ⟨?_, hbxM⟩
      by_contra hne
      have hgap := partStart_add_ge (L := L) (M := M) (show c.1 + 1 ≤ bx - 1 by omega)
      have hstep := hstep_lo (bx - 1)
      have hbm : bx - 1 + 1 = bx := by omega
      rw [hbm] at hstep; change partStart L M (bx - 1) + 20 * d ≤ x1 at hstep; omega
    · have hpy0 : p.2.1 = y0 := by omega
      have hay0 : 0 < ay := by
        by_contra h0; have : ay = 0 := by omega
        subst this; simp [y0, partStart_zero] at hq3
      right; right; left; refine ⟨?_, hay0⟩
      by_contra hne
      have hgap := partStart_add_ge (L := L) (M := M) (show ay + 1 ≤ c.2 by omega)
      have hstep : y0 + 20 * d ≤ partStart L M (ay + 1) := hstep_lo ay
      omega
    · have hpy1 : p.2.1 + 1 = y1 := by omega
      have hbyM : by_ < M := by
        by_contra hge
        have hbe : by_ = M := by omega
        have hy1L : y1 = L := by change partStart L M by_ = L; rw [hbe, partStart_end hM]
        have := q.2.2; omega
      right; right; right; refine ⟨?_, hbyM⟩
      by_contra hne
      have hgap := partStart_add_ge (L := L) (M := M) (show c.2 + 1 ≤ by_ - 1 by omega)
      have hstep := hstep_lo (by_ - 1)
      have hbm : by_ - 1 + 1 = by_ := by omega
      rw [hbm] at hstep; change partStart L M (by_ - 1) + 20 * d ≤ y1 at hstep; omega
  -- Each `(c, sideIdx)` with `c ∈ occ ∩ artSideCells` and `sideIdx : Fin 4` generates one segment of `P`
  let oArt := occ ∩ artSideCells M ax bx ay by_
  have hx0_lt : x0 < x1 := by
    have hg : x0 + (bx - ax) * (L / M) ≤ x1 := partStart_add_ge (L := L) (M := M) (show ax ≤ bx by omega)
    have h1 : 1 ≤ bx - ax := by omega
    nlinarith
  have hy0_lt : y0 < y1 := by
    have hg : y0 + (by_ - ay) * (L / M) ≤ y1 := partStart_add_ge (L := L) (M := M) (show ay ≤ by_ by omega)
    have h1 : 1 ≤ by_ - ay := by omega
    nlinarith
  have hx1_le : x1 ≤ L := (partStart_mono hbx).trans_eq (partStart_end hM)
  have hy1_le : y1 ≤ L := (partStart_mono hby).trans_eq (partStart_end hM)
  -- For a segment `(c, s)` define the exact slice of `sh` whose witness `p ∈ P` comes from `c` on side `s`
  let segSlice (c : Point) (s : Fin 4) : Finset (Site L) :=
    sh.filter fun x => ∃ p ∈ P, siteDist x p < r + w ∧ (∃ a ∈ cellSites L d c, siteDist p a ≤ 2 * d + 1) ∧
      if s.1 = 0 then p.1.1 = x0 ∧ 0 < ax
      else if s.1 = 1 then p.1.1 = x1 - 1 ∧ bx < M
      else if s.1 = 2 then p.2.1 = y0 ∧ 0 < ay
      else p.2.1 = y1 - 1 ∧ by_ < M
  have hsh_cov : sh ⊆ oArt.biUnion fun c => (univ : Finset (Fin 4)).biUnion fun s => segSlice c s := by
    intro x hx
    obtain ⟨⟨p, hp, hxp⟩, _⟩ := (mem_filter.mp hx).2
    obtain ⟨hpa, a, haA, hpa_d⟩ := mem_filter.mp hp
    obtain ⟨c, hc, hac⟩ := mem_biUnion.mp haA
    have hco : c ∈ oArt := mem_inter.mpr ⟨hc, hP_sub_art c hc a hac p hpa hpa_d⟩
    obtain ⟨hpV, q, hqV, hpq⟩ := mem_filter.mp hpa
    rw [hmemV] at hpV
    have hq_not := mt (hmemV q).mpr hqV
    simp only [not_and_or, not_le, not_lt] at hq_not
    simp only [siteDist] at hpq
    refine mem_biUnion.mpr ⟨c, hco, ?_⟩
    rcases hq_not with h1 | h2 | h3 | h4
    · have hax0 : 0 < ax := by
        by_contra h0; have : ax = 0 := by omega
        subst this; simp [x0, partStart_zero] at h1
      exact mem_biUnion.mpr ⟨0, mem_univ _, mem_filter.mpr ⟨hx, p, hp, hxp, ⟨a, hac, hpa_d⟩, by simp only [Fin.val_zero, ↓reduceIte]; exact ⟨by omega, hax0⟩⟩⟩
    · have hbxM : bx < M := by
        by_contra h0; have hbe : bx = M := by omega
        have hx1L : x1 = L := by change partStart L M bx = L; rw [hbe, partStart_end hM]
        have := q.1.2; omega
      exact mem_biUnion.mpr ⟨1, mem_univ _, mem_filter.mpr ⟨hx, p, hp, hxp, ⟨a, hac, hpa_d⟩, by simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; exact ⟨by omega, hbxM⟩⟩⟩
    · have hay0 : 0 < ay := by
        by_contra h0; have : ay = 0 := by omega
        subst this; simp [y0, partStart_zero] at h3
      exact mem_biUnion.mpr ⟨2, mem_univ _, mem_filter.mpr ⟨hx, p, hp, hxp, ⟨a, hac, hpa_d⟩, by simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; exact ⟨by omega, hay0⟩⟩⟩
    · have hbyM : by_ < M := by
        by_contra h0; have hbe : by_ = M := by omega
        have hy1L : y1 = L := by change partStart L M by_ = L; rw [hbe, partStart_end hM]
        have := q.2.2; omega
      exact mem_biUnion.mpr ⟨3, mem_univ _, mem_filter.mpr ⟨hx, p, hp, hxp, ⟨a, hac, hpa_d⟩, by simp only [show (3 : Fin 4).1 = 3 from rfl, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, (by decide : 3 ≠ 2), ↓reduceIte]; exact ⟨by omega, hbyM⟩⟩⟩
  have hslice_bd : ∀ c ∈ oArt, ∀ s : Fin 4, (segSlice c s).card ≤ 700 * d := by
    intro c hc s
    by_cases hne : (segSlice c s).Nonempty
    · obtain ⟨x_w, hxw⟩ := hne
      obtain ⟨_, p_w, hp_w, _, ⟨a_w, haw, hpa_w⟩, hside_w⟩ := mem_filter.mp hxw
      have hpwV := (hmemV p_w).mp (mem_filter.mp (mem_filter.mp hp_w).1).1
      have hcb := hocc (mem_inter.mp hc).1
      have ⟨hcx, hcy⟩ := mem_product.mp hcb
      rw [mem_Ico] at hcx hcy
      set cx0 := partStart L M c.1
      set cx1 := partStart L M (c.1 + 1)
      set cy0 := partStart L M c.2
      set cy1 := partStart L M (c.2 + 1)
      have hcx_lo : cx0 + 20 * d ≤ cx1 := hstep_lo c.1
      have hcx_hi : cx1 - cx0 ≤ 40 * d := (cellStart_step_bounds hd hL c.1).2
      have hcy_lo : cy0 + 20 * d ≤ cy1 := hstep_lo c.2
      have hcy_hi : cy1 - cy0 ≤ 40 * d := (cellStart_step_bounds hd hL c.2).2
      have hcx_le : cx0 < cx1 := by omega
      have hcy_le : cy0 < cy1 := by omega
      have ha_rect : ∀ a ∈ cellSites L d c, cx0 ≤ a.1.1 ∧ a.1.1 < cx1 ∧ cy0 ≤ a.2.1 ∧ a.2.1 < cy1 :=
        fun a ha => (mem_cellRect_iff hd hL (show c.1 + 1 ≤ M by omega) (show c.2 + 1 ≤ M by omega) a).mp (by rwa [← cellSites_eq_cellRect])
      have hdist_1d : ∀ a ∈ cellSites L d c, ∀ u : ℕ,
          dist1D u cx0 (cx1 - 1) ≤ Int.natAbs ((u : ℤ) - a.1.1) ∧
          dist1D u cy0 (cy1 - 1) ≤ Int.natAbs ((u : ℤ) - a.2.1) := by
        intro a ha u; have hr' := ha_rect a ha; unfold dist1D; constructor <;> (split_ifs <;> omega)
      let S := (segSlice c s).image sitePoint
      have hScard : (segSlice c s).card = S.card := (card_image_of_injective _ sitePoint_injective).symm
      rw [hScard]
      -- Helper: any interval of length `≤ 45 d + 2` gives shell card `≤ 700 d`
      have hnum : ∀ lo hi : ℕ, hi - lo ≤ 45 * d + 2 →
          (hi - lo + 2 * (r + w) + 1) * (2 * w) ≤ 700 * d := by
        intro lo hi hlen
        have h1 : hi - lo + 2 * (r + w) + 1 ≤ 70 * d := by omega
        have h2 : 2 * w ≤ 10 := by omega
        nlinarith
      have hclamp : ∀ a b t : ℕ, a ≤ b → Int.natAbs ((t : ℤ) - ↑(min b (max a t))) = dist1D t a b := by
        intro a b t hab; unfold dist1D; rw [min_def, max_def]; split_ifs <;> omega
      have hmemC : ∀ z : Site L, z ∈ cellSites L d c ↔ cx0 ≤ z.1.1 ∧ z.1.1 < cx1 ∧ cy0 ≤ z.2.1 ∧ z.2.1 < cy1 :=
        fun z => by rw [cellSites_eq_cellRect]; exact mem_cellRect_iff hd hL (show c.1 + 1 ≤ M by omega) (show c.2 + 1 ≤ M by omega) z
      have hdist_in : ∀ a b t δ : ℕ, a - δ ≤ t → t ≤ b + δ → dist1D t a b ≤ δ := by
        intro a b t δ h1 h2; unfold dist1D; split_ifs <;> omega
      have hdx_lo_gen : ∀ (q0 : ℕ), 0 < q0 → 0 < partStart L M q0 := fun q0 hq => by
        have hs : 20 * d ≤ partStart L M 1 := by simpa [partStart_zero] using hstep_lo 0
        exact (Nat.mul_pos (by decide) hd).trans_le (hs.trans (partStart_mono (L := L) (M := M) hq))
      have hdx_hi_gen : ∀ (q1 : ℕ), q1 < M → partStart L M q1 < L := fun q1 hq => by
        have hs := hstep_lo q1
        have hm := partStart_mono (L := L) (M := M) (show q1 + 1 ≤ M by omega)
        rw [partStart_end hM] at hm; omega
      -- Split on the 4 sides `s = 0, 1, 2, 3`
      rcases s with ⟨sv, hsv⟩
      rcases sv with _ | _ | _ | _ | sv'
      · simp only [↓reduceIte] at hside_w
        have haw_r := ha_rect a_w haw
        set dx := dist1D x0 cx0 (cx1 - 1)
        have hdx_le : dx ≤ Int.natAbs ((x0 : ℤ) - a_w.1.1) := (hdist_1d a_w haw x0).1
        set δ := 2 * d + 1 - dx
        set lo := max y0 (cy0 - δ)
        set hi := min (y1 - 1) (cy1 - 1 + δ)
        have hlohi : lo ≤ hi := by
          simp only [siteDist, hside_w.1] at hpa_w; dsimp only [lo, hi, δ]; omega
        refine (vert_seg_shell_card x0 lo hi r w hlohi S ?_).trans (hnum lo hi (by dsimp only [lo, hi, δ]; omega))
        intro pt hpt
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hpt
        obtain ⟨hxsh, p, hp, hxp, ⟨a, ha, hpa⟩, hs_p⟩ := mem_filter.mp hx
        simp only [↓reduceIte] at hs_p; obtain ⟨hpx0, hax0⟩ := hs_p
        have hpV := (hmemV p).mp (mem_filter.mp (mem_filter.mp hp).1).1
        have har := ha_rect a ha
        have hdx_a := (hdist_1d a ha x0).1
        refine ⟨⟨p.2.1, ?_, ?_, ?_⟩, fun v hvlo hvhi => ?_⟩
        · simp only [siteDist] at hpa; dsimp only [lo, δ]; omega
        · simp only [siteDist] at hpa; dsimp only [hi, δ]; omega
        · simp only [ptDist, sitePoint, siteDist] at hxp ⊢; omega
        · have hx0_pos : 0 < x0 := hdx_lo_gen ax hax0
          let pv : Site L := (⟨x0, by omega⟩, ⟨v, by dsimp only [hi] at hvhi; omega⟩)
          have hpvP : pv ∈ P := by
            have hpvV : pv ∈ V := (hmemV pv).mpr ⟨le_rfl, hx0_lt, by dsimp only [pv, lo] at hvlo ⊢; omega, by dsimp only [pv, hi] at hvhi ⊢; omega⟩
            have hpvA : pv ∈ artBdy V := mem_filter.mpr ⟨hpvV, (⟨x0 - 1, by omega⟩, ⟨v, by omega⟩),
              fun h => by have := (hmemV _).mp h; dsimp at this; omega,
              by simp [pv, siteDist]; omega⟩
            let av : Site L := (⟨min (cx1 - 1) (max cx0 x0), by omega⟩, ⟨min (cy1 - 1) (max cy0 v), by omega⟩)
            have havc : av ∈ cellSites L d c := (hmemC av).mpr ⟨by dsimp only [av]; omega, by dsimp only [av]; omega, by dsimp only [av]; omega, by dsimp only [av]; omega⟩
            refine mem_filter.mpr ⟨hpvA, av, mem_biUnion.mpr ⟨c, (mem_inter.mp hc).1, havc⟩, ?_⟩
            change Int.natAbs ((x0 : ℤ) - ↑(min (cx1 - 1) (max cx0 x0))) + Int.natAbs ((v : ℤ) - ↑(min (cy1 - 1) (max cy0 v))) ≤ 2 * d + 1
            rw [hclamp cx0 (cx1 - 1) x0 (by omega), hclamp cy0 (cy1 - 1) v (by omega)]
            have hv_le : dist1D v cy0 (cy1 - 1) ≤ δ := hdist_in cy0 (cy1 - 1) v δ
              (by dsimp only [lo] at hvlo; omega) (by dsimp only [hi] at hvhi; omega)
            have hdx_b : dx ≤ 2 * d + 1 := by simp only [siteDist, hside_w.1] at hpa_w; omega
            change dx + dist1D v cy0 (cy1 - 1) ≤ 2 * d + 1; omega
          have hge := (mem_filter.mp hxsh).2.2 pv hpvP
          simpa [ptDist, sitePoint, siteDist, pv] using hge
      · simp only [one_ne_zero, ↓reduceIte] at hside_w
        have haw_r := ha_rect a_w haw
        set dx := dist1D (x1 - 1) cx0 (cx1 - 1)
        have hdx_le : dx ≤ Int.natAbs (((x1 - 1 : ℕ) : ℤ) - a_w.1.1) := (hdist_1d a_w haw (x1 - 1)).1
        set δ := 2 * d + 1 - dx
        set lo := max y0 (cy0 - δ)
        set hi := min (y1 - 1) (cy1 - 1 + δ)
        have hlohi : lo ≤ hi := by
          simp only [siteDist, hside_w.1] at hpa_w; dsimp only [lo, hi, δ]; omega
        refine (vert_seg_shell_card (x1 - 1) lo hi r w hlohi S ?_).trans (hnum lo hi (by dsimp only [lo, hi, δ]; omega))
        intro pt hpt
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hpt
        obtain ⟨hxsh, p, hp, hxp, ⟨a, ha, hpa⟩, hs_p⟩ := mem_filter.mp hx
        simp only [one_ne_zero, ↓reduceIte] at hs_p; obtain ⟨hpx1, hbxM⟩ := hs_p
        have hpV := (hmemV p).mp (mem_filter.mp (mem_filter.mp hp).1).1
        have har := ha_rect a ha
        have hdx_a := (hdist_1d a ha (x1 - 1)).1
        refine ⟨⟨p.2.1, ?_, ?_, ?_⟩, fun v hvlo hvhi => ?_⟩
        · simp only [siteDist] at hpa; dsimp only [lo, δ]; omega
        · simp only [siteDist] at hpa; dsimp only [hi, δ]; omega
        · simp only [ptDist, sitePoint, siteDist] at hxp ⊢; omega
        · have hx1_lt_L : x1 < L := hdx_hi_gen bx hbxM
          let pv : Site L := (⟨x1 - 1, by omega⟩, ⟨v, by dsimp only [hi] at hvhi; omega⟩)
          have hpvP : pv ∈ P := by
            have hpvV : pv ∈ V := (hmemV pv).mpr ⟨by dsimp only [pv]; omega, by dsimp only [pv]; omega, by dsimp only [pv, lo] at hvlo ⊢; omega, by dsimp only [pv, hi] at hvhi ⊢; omega⟩
            have hpvA : pv ∈ artBdy V := mem_filter.mpr ⟨hpvV, (⟨x1, hx1_lt_L⟩, ⟨v, by omega⟩),
              fun h => by have := (hmemV _).mp h; dsimp at this; omega,
              by simp [pv, siteDist]; omega⟩
            let av : Site L := (⟨min (cx1 - 1) (max cx0 (x1 - 1)), by omega⟩, ⟨min (cy1 - 1) (max cy0 v), by omega⟩)
            have havc : av ∈ cellSites L d c := (hmemC av).mpr ⟨by dsimp only [av]; omega, by dsimp only [av]; omega, by dsimp only [av]; omega, by dsimp only [av]; omega⟩
            refine mem_filter.mpr ⟨hpvA, av, mem_biUnion.mpr ⟨c, (mem_inter.mp hc).1, havc⟩, ?_⟩
            change Int.natAbs (((x1 - 1 : ℕ) : ℤ) - ↑(min (cx1 - 1) (max cx0 (x1 - 1)))) + Int.natAbs ((v : ℤ) - ↑(min (cy1 - 1) (max cy0 v))) ≤ 2 * d + 1
            rw [hclamp cx0 (cx1 - 1) (x1 - 1) (by omega), hclamp cy0 (cy1 - 1) v (by omega)]
            have hv_le : dist1D v cy0 (cy1 - 1) ≤ δ := hdist_in cy0 (cy1 - 1) v δ
              (by dsimp only [lo] at hvlo; omega) (by dsimp only [hi] at hvhi; omega)
            have hdx_b : dx ≤ 2 * d + 1 := by simp only [siteDist, hside_w.1] at hpa_w; omega
            change dx + dist1D v cy0 (cy1 - 1) ≤ 2 * d + 1; omega
          have hge := (mem_filter.mp hxsh).2.2 pv hpvP
          simpa [ptDist, sitePoint, siteDist, pv] using hge
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hside_w
        have haw_r := ha_rect a_w haw
        set dy := dist1D y0 cy0 (cy1 - 1)
        have hdy_le : dy ≤ Int.natAbs ((y0 : ℤ) - a_w.2.1) := (hdist_1d a_w haw y0).2
        set δ := 2 * d + 1 - dy
        set lo := max x0 (cx0 - δ)
        set hi := min (x1 - 1) (cx1 - 1 + δ)
        have hlohi : lo ≤ hi := by
          simp only [siteDist, hside_w.1] at hpa_w; dsimp only [lo, hi, δ]; omega
        refine (horiz_seg_shell_card lo hi y0 r w hlohi S ?_).trans (hnum lo hi (by dsimp only [lo, hi, δ]; omega))
        intro pt hpt
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hpt
        obtain ⟨hxsh, p, hp, hxp, ⟨a, ha, hpa⟩, hs_p⟩ := mem_filter.mp hx
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hs_p; obtain ⟨hpy0, hay0⟩ := hs_p
        have hpV := (hmemV p).mp (mem_filter.mp (mem_filter.mp hp).1).1
        have har := ha_rect a ha
        have hdy_a := (hdist_1d a ha y0).2
        refine ⟨⟨p.1.1, ?_, ?_, ?_⟩, fun u hulo huhi => ?_⟩
        · simp only [siteDist] at hpa; dsimp only [lo, δ]; omega
        · simp only [siteDist] at hpa; dsimp only [hi, δ]; omega
        · simp only [ptDist, sitePoint, siteDist] at hxp ⊢; omega
        · have hy0_pos : 0 < y0 := hdx_lo_gen ay hay0
          let pu : Site L := (⟨u, by dsimp only [hi] at huhi; omega⟩, ⟨y0, by omega⟩)
          have hpuP : pu ∈ P := by
            have hpuV : pu ∈ V := (hmemV pu).mpr ⟨by dsimp only [pu, lo] at hulo ⊢; omega, by dsimp only [pu, hi] at huhi ⊢; omega, le_rfl, hy0_lt⟩
            have hpuA : pu ∈ artBdy V := mem_filter.mpr ⟨hpuV, (⟨u, by omega⟩, ⟨y0 - 1, by omega⟩),
              fun h => by have := (hmemV _).mp h; dsimp at this; omega,
              by simp [pu, siteDist]; omega⟩
            let au : Site L := (⟨min (cx1 - 1) (max cx0 u), by omega⟩, ⟨min (cy1 - 1) (max cy0 y0), by omega⟩)
            have hauc : au ∈ cellSites L d c := (hmemC au).mpr ⟨by dsimp only [au]; omega, by dsimp only [au]; omega, by dsimp only [au]; omega, by dsimp only [au]; omega⟩
            refine mem_filter.mpr ⟨hpuA, au, mem_biUnion.mpr ⟨c, (mem_inter.mp hc).1, hauc⟩, ?_⟩
            change Int.natAbs ((u : ℤ) - ↑(min (cx1 - 1) (max cx0 u))) + Int.natAbs ((y0 : ℤ) - ↑(min (cy1 - 1) (max cy0 y0))) ≤ 2 * d + 1
            rw [hclamp cx0 (cx1 - 1) u (by omega), hclamp cy0 (cy1 - 1) y0 (by omega)]
            have hu_le : dist1D u cx0 (cx1 - 1) ≤ δ := hdist_in cx0 (cx1 - 1) u δ
              (by dsimp only [lo] at hulo; omega) (by dsimp only [hi] at huhi; omega)
            have hdy_b : dy ≤ 2 * d + 1 := by simp only [siteDist, hside_w.1] at hpa_w; omega
            change dist1D u cx0 (cx1 - 1) + dy ≤ 2 * d + 1; omega
          have hge := (mem_filter.mp hxsh).2.2 pu hpuP
          simpa [ptDist, sitePoint, siteDist, pu] using hge
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, (by decide : 3 ≠ 2), ↓reduceIte] at hside_w
        have haw_r := ha_rect a_w haw
        set dy := dist1D (y1 - 1) cy0 (cy1 - 1)
        have hdy_le : dy ≤ Int.natAbs (((y1 - 1 : ℕ) : ℤ) - a_w.2.1) := (hdist_1d a_w haw (y1 - 1)).2
        set δ := 2 * d + 1 - dy
        set lo := max x0 (cx0 - δ)
        set hi := min (x1 - 1) (cx1 - 1 + δ)
        have hlohi : lo ≤ hi := by
          simp only [siteDist, hside_w.1] at hpa_w; dsimp only [lo, hi, δ]; omega
        refine (horiz_seg_shell_card lo hi (y1 - 1) r w hlohi S ?_).trans (hnum lo hi (by dsimp only [lo, hi, δ]; omega))
        intro pt hpt
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hpt
        obtain ⟨hxsh, p, hp, hxp, ⟨a, ha, hpa⟩, hs_p⟩ := mem_filter.mp hx
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, (by decide : 3 ≠ 2), ↓reduceIte] at hs_p; obtain ⟨hpy1, hbyM⟩ := hs_p
        have hpV := (hmemV p).mp (mem_filter.mp (mem_filter.mp hp).1).1
        have har := ha_rect a ha
        have hdy_a := (hdist_1d a ha (y1 - 1)).2
        refine ⟨⟨p.1.1, ?_, ?_, ?_⟩, fun u hulo huhi => ?_⟩
        · simp only [siteDist] at hpa; dsimp only [lo, δ]; omega
        · simp only [siteDist] at hpa; dsimp only [hi, δ]; omega
        · simp only [ptDist, sitePoint, siteDist] at hxp ⊢; omega
        · have hy1_lt_L : y1 < L := hdx_hi_gen by_ hbyM
          let pu : Site L := (⟨u, by dsimp only [hi] at huhi; omega⟩, ⟨y1 - 1, by omega⟩)
          have hpuP : pu ∈ P := by
            have hpuV : pu ∈ V := (hmemV pu).mpr ⟨by dsimp only [pu, lo] at hulo ⊢; omega, by dsimp only [pu, hi] at huhi ⊢; omega, by dsimp only [pu]; omega, by dsimp only [pu]; omega⟩
            have hpuA : pu ∈ artBdy V := mem_filter.mpr ⟨hpuV, (⟨u, by omega⟩, ⟨y1, hy1_lt_L⟩),
              fun h => by have := (hmemV _).mp h; dsimp at this; omega,
              by simp [pu, siteDist]; omega⟩
            let au : Site L := (⟨min (cx1 - 1) (max cx0 u), by omega⟩, ⟨min (cy1 - 1) (max cy0 (y1 - 1)), by omega⟩)
            have hauc : au ∈ cellSites L d c := (hmemC au).mpr ⟨by dsimp only [au]; omega, by dsimp only [au]; omega, by dsimp only [au]; omega, by dsimp only [au]; omega⟩
            refine mem_filter.mpr ⟨hpuA, au, mem_biUnion.mpr ⟨c, (mem_inter.mp hc).1, hauc⟩, ?_⟩
            change Int.natAbs ((u : ℤ) - ↑(min (cx1 - 1) (max cx0 u))) + Int.natAbs (((y1 - 1 : ℕ) : ℤ) - ↑(min (cy1 - 1) (max cy0 (y1 - 1)))) ≤ 2 * d + 1
            rw [hclamp cx0 (cx1 - 1) u (by omega), hclamp cy0 (cy1 - 1) (y1 - 1) (by omega)]
            have hu_le : dist1D u cx0 (cx1 - 1) ≤ δ := hdist_in cx0 (cx1 - 1) u δ
              (by dsimp only [lo] at hulo; omega) (by dsimp only [hi] at huhi; omega)
            have hdy_b : dy ≤ 2 * d + 1 := by simp only [siteDist, hside_w.1] at hpa_w; omega
            change dist1D u cx0 (cx1 - 1) + dy ≤ 2 * d + 1; omega
          have hge := (mem_filter.mp hxsh).2.2 pu hpuP
          simpa [ptDist, sitePoint, siteDist, pu] using hge
      · exact absurd hsv (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  calc sh.card ≤ ∑ c ∈ oArt, ((univ : Finset (Fin 4)).biUnion fun s => segSlice c s).card :=
        (card_le_card hsh_cov).trans card_biUnion_le
    _ ≤ ∑ c ∈ oArt, ∑ s : Fin 4, (segSlice c s).card := sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _c ∈ oArt, ∑ _s : Fin 4, 700 * d := sum_le_sum fun c hc => sum_le_sum fun s _ => hslice_bd c hc s
    _ = 2800 * b * d := by simp [b, oArt]; ring

/-- Untouched sites `J` lie within distance 4 of `P`, hence `|J| ≤ 2800 * b * d`. -/
theorem rectUntouched_card_le {L d ax bx ay by_ : ℕ} (hd : 4 ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (hax : ax < bx) (hay : ay < by_)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d)
    (occ : Finset Point) (hocc : occ ⊆ boxCells ax bx ay by_) :
    let V := cellRect L d ax bx ay by_
    let A := occ.biUnion (cellSites L d)
    let P := nearBdy d V A
    let b := (occ ∩ artSideCells (numCells L d) ax bx ay by_).card
    (rectUntouched L d V P).card ≤ 2800 * b * d := by
  intro V A P b
  set M := numCells L d
  have hM := numCells_pos (by omega) hL
  have hsub : rectUntouched L d V P ⊆
      V.filter fun x => (∃ p ∈ P, siteDist x p < 0 + 5) ∧ (∀ p ∈ P, 0 ≤ siteDist x p) := by
    intro x hx
    obtain ⟨hxV, hut⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxV, ?_, fun _ _ => Nat.zero_le _⟩
    by_contra hfar; push_neg at hfar
    have hxr : partStart L M ax ≤ x.1.1 ∧ x.1.1 < partStart L M bx ∧
        partStart L M ay ≤ x.2.1 ∧ x.2.1 < partStart L M by_ :=
      (mem_cellRect_iff (by omega) hL hbx hby x).mp hxV
    have hwidth : partStart L M ax + 2 ≤ partStart L M bx := by
      have hg := partStart_add_ge (L := L) (M := M) (show ax ≤ bx by omega)
      have hcw : 20 * d ≤ L / M := (cellWidth_bounds (by omega) hL).1
      have h1 : 1 ≤ bx - ax := by omega
      nlinarith
    have ⟨y, hyV, hne, hside⟩ : ∃ y ∈ V, x ≠ y ∧ side (sitePoint x) (sitePoint y) := by
      by_cases hright : x.1.1 + 1 < partStart L M bx
      · have hltL : x.1.1 + 1 < L := hright.trans_le ((partStart_mono hbx).trans_eq (partStart_end hM))
        refine ⟨(⟨x.1.1 + 1, hltL⟩, x.2), (mem_cellRect_iff (by omega) hL hbx hby _).mpr
          ⟨by change partStart L M ax ≤ x.1.1 + 1; omega, hright, hxr.2.2.1, hxr.2.2.2⟩,
          fun h => by have := congrArg (fun z : Site L => z.1.1) h; dsimp at this; omega,
          ⟨⟨by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega,
            by dsimp [sitePoint]; omega⟩, Or.inr rfl⟩⟩
      · refine ⟨(⟨x.1.1 - 1, by omega⟩, x.2), (mem_cellRect_iff (by omega) hL hbx hby _).mpr
          ⟨by change partStart L M ax ≤ x.1.1 - 1; omega,
           by change x.1.1 - 1 < partStart L M bx; omega, hxr.2.2.1, hxr.2.2.2⟩,
          fun h => by have := congrArg (fun z : Site L => z.1.1) h; dsimp at this; omega,
          ⟨⟨by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega,
            by dsimp [sitePoint]; omega⟩, Or.inr rfl⟩⟩
    obtain ⟨ph, hph⟩ := matchingSet_covers_sides hne hside
    -- Pick `t ∈ {d - 4, d - 3, d - 2, d - 1}` with `t % 4 = ph.1`
    let off := (ph.1 + 4 - (d - 4) % 4) % 4
    let t : Fin d := ⟨d - 4 + off, by omega⟩
    have hphase : layerPhase t.1 = ph := Fin.ext (by simp [layerPhase, t, off]; omega)
    have hxy_d : siteDist x y = 1 := by
      simp only [side, touch, sitePoint] at hside; simp only [siteDist]
      rcases eq_or_ne x.1.1 y.1.1 with hx1 | hx1
      · have hy1 : x.2.1 ≠ y.2.1 := fun hy1 => hne (Prod.ext (Fin.ext hx1) (Fin.ext hy1)); omega
      · omega
    have hgood : ∀ p ∈ P, d < siteDist x p + t.1 + 1 ∧ d < siteDist y p + t.1 + 1 := by
      intro p hp
      have hxp := hfar p hp
      have htri := siteDist_triangle x y p
      dsimp only [t]; omega
    rcases hph with hm | hm
    · rw [← hphase] at hm
      let g : GatePos L d := ⟨t, ⟨(x, y), hm⟩⟩
      have hgt : isTermGate d V P g = true :=
        decide_eq_true ⟨hxV, hyV, hgood⟩
      exact (hut (x, y) (List.mem_map.mpr ⟨(g, (x, y)),
        List.mem_filter.mpr ⟨allGates_mem g, hgt⟩, rfl⟩)).1 rfl
    · rw [← hphase] at hm
      let g : GatePos L d := ⟨t, ⟨(y, x), hm⟩⟩
      have hgt : isTermGate d V P g = true :=
        decide_eq_true ⟨hyV, hxV, fun p hp => ⟨(hgood p hp).2, (hgood p hp).1⟩⟩
      exact (hut (y, x) (List.mem_map.mpr ⟨(g, (y, x)),
        List.mem_filter.mpr ⟨allGates_mem g, hgt⟩, rfl⟩)).2 rfl
  exact (card_le_card hsub).trans (nearBdy_shell_card_le (by omega) hL hax hay hbx hby occ hocc 0 5 (by omega) le_rfl)

/-- Every interior occupied cell (`c ∉ artSideCells`) is disjoint from `rectUntouched`. -/
theorem interior_cell_disjoint_untouched {L d ax bx ay by_ : ℕ} (hd : 4 ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (hax : ax < bx) (hay : ay < by_)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d)
    {c : Point} (hc : c ∈ boxCells ax bx ay by_) (hnot : c ∉ artSideCells (numCells L d) ax bx ay by_)
    (A : Finset (Site L)) :
    Disjoint (cellSites L d c) (rectUntouched L d (cellRect L d ax bx ay by_)
      (nearBdy d (cellRect L d ax bx ay by_) A)) := by
  set V := cellRect L d ax bx ay by_
  set P := nearBdy d V A
  set M := numCells L d
  have hM : 0 < M := numCells_pos (by omega) hL
  refine disjoint_left.mpr fun x hxc hxu => ?_
  have ⟨hxV, hut⟩ := mem_filter.mp hxu
  obtain ⟨hcx, hcy⟩ := mem_product.mp hc
  rw [mem_Ico] at hcx hcy
  have hna := mt (fun h => mem_filter.mpr ⟨hc, h⟩) hnot
  simp only [not_or, not_and] at hna
  have hxc' : x ∈ cellRect L d c.1 (c.1 + 1) c.2 (c.2 + 1) := by rwa [← cellSites_eq_cellRect]
  have hxr : partStart L M c.1 ≤ x.1.1 ∧ x.1.1 < partStart L M (c.1 + 1) ∧
      partStart L M c.2 ≤ x.2.1 ∧ x.2.1 < partStart L M (c.2 + 1) :=
    (mem_cellRect_iff (by omega) hL (by omega) (by omega) x).mp hxc'
  have hfar : ∀ p ∈ artBdy V, 20 * d ≤ siteDist x p := by
    have hmemV : ∀ z : Site L, z ∈ V ↔ partStart L M ax ≤ z.1.1 ∧ z.1.1 < partStart L M bx ∧
        partStart L M ay ≤ z.2.1 ∧ z.2.1 < partStart L M by_ :=
      fun z => mem_cellRect_iff (by omega) hL hbx hby z
    have hstep_lo : ∀ k, partStart L M k + 20 * d ≤ partStart L M (k + 1) := fun k => by
      have h : 20 * d ≤ partStart L M (k + 1) - partStart L M k := (cellStart_step_bounds (by omega) hL k).1
      omega
    intro p hp
    obtain ⟨hpV, q, hqV, hpq⟩ := mem_filter.mp hp
    rw [hmemV] at hpV
    have hq_not := mt (hmemV q).mpr hqV
    simp only [not_and_or, not_le, not_lt] at hq_not
    simp only [siteDist] at hpq ⊢
    rcases hq_not with h1 | h2 | h3 | h4
    · have hax0 : 0 < ax := by
        by_contra h0; have h : ax = 0 := by omega
        subst h; simp [partStart_zero] at h1
      have hne : c.1 ≠ ax := fun h => hna.1 h hax0
      have hs := hstep_lo ax
      have hm := partStart_mono (L := L) (M := M) (show ax + 1 ≤ c.1 by omega)
      omega
    · have hbxM : bx < M := by
        by_contra h0; have hbe : bx = M := by omega
        have h : partStart L M bx = L := by rw [hbe, partStart_end hM]
        have := q.1.2; omega
      have hne : c.1 + 1 ≠ bx := fun h => hna.2.1 h hbxM
      have hs := hstep_lo (bx - 1)
      have hbm : bx - 1 + 1 = bx := by omega
      rw [hbm] at hs
      have hm := partStart_mono (L := L) (M := M) (show c.1 + 1 ≤ bx - 1 by omega)
      omega
    · have hay0 : 0 < ay := by
        by_contra h0; have h : ay = 0 := by omega
        subst h; simp [partStart_zero] at h3
      have hne : c.2 ≠ ay := fun h => hna.2.2.1 h hay0
      have hs := hstep_lo ay
      have hm := partStart_mono (L := L) (M := M) (show ay + 1 ≤ c.2 by omega)
      omega
    · have hbyM : by_ < M := by
        by_contra h0; have hbe : by_ = M := by omega
        have h : partStart L M by_ = L := by rw [hbe, partStart_end hM]
        have := q.2.2; omega
      have hne : c.2 + 1 ≠ by_ := fun h => hna.2.2.2 h hbyM
      have hs := hstep_lo (by_ - 1)
      have hbm : by_ - 1 + 1 = by_ := by omega
      rw [hbm] at hs
      have hm := partStart_mono (L := L) (M := M) (show c.2 + 1 ≤ by_ - 1 by omega)
      omega
  have hxr_V : partStart L M ax ≤ x.1.1 ∧ x.1.1 < partStart L M bx ∧
      partStart L M ay ≤ x.2.1 ∧ x.2.1 < partStart L M by_ :=
    (mem_cellRect_iff (by omega) hL hbx hby x).mp hxV
  have hwidth : partStart L M ax + 2 ≤ partStart L M bx := by
    have hg := partStart_add_ge (L := L) (M := M) (show ax ≤ bx by omega)
    have hcw : 20 * d ≤ L / M := (cellWidth_bounds (by omega) hL).1
    have h1 : 1 ≤ bx - ax := by omega
    nlinarith
  have ⟨y, hyV, hne, hside⟩ : ∃ y ∈ V, x ≠ y ∧ side (sitePoint x) (sitePoint y) := by
    by_cases hright : x.1.1 + 1 < partStart L M bx
    · exact ⟨(⟨x.1.1 + 1, hright.trans_le ((partStart_mono hbx).trans_eq (partStart_end hM))⟩, x.2),
        (mem_cellRect_iff (by omega) hL hbx hby _).mpr ⟨by change partStart L M ax ≤ x.1.1 + 1; omega, hright, hxr_V.2.2.1, hxr_V.2.2.2⟩,
        fun h => by have := congrArg (fun z : Site L => z.1.1) h; dsimp at this; omega,
        ⟨⟨by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega,
          by dsimp [sitePoint]; omega⟩, Or.inr rfl⟩⟩
    · exact ⟨(⟨x.1.1 - 1, by omega⟩, x.2),
        (mem_cellRect_iff (by omega) hL hbx hby _).mpr ⟨by change partStart L M ax ≤ x.1.1 - 1; omega,
          by change x.1.1 - 1 < partStart L M bx; omega, hxr_V.2.2.1, hxr_V.2.2.2⟩,
        fun h => by have := congrArg (fun z : Site L => z.1.1) h; dsimp at this; omega,
        ⟨⟨by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega, by dsimp [sitePoint]; omega,
          by dsimp [sitePoint]; omega⟩, Or.inr rfl⟩⟩
  obtain ⟨ph, hph⟩ := matchingSet_covers_sides hne hside
  let off := (ph.1 + 4 - (d - 4) % 4) % 4
  let t : Fin d := ⟨d - 4 + off, by omega⟩
  have hphase : layerPhase t.1 = ph := Fin.ext (by simp [layerPhase, t, off]; omega)
  have hxy_d : siteDist x y = 1 := by
    simp only [side, touch, sitePoint] at hside; simp only [siteDist]
    rcases eq_or_ne x.1.1 y.1.1 with hx1 | hx1
    · have hy1 : x.2.1 ≠ y.2.1 := fun hy1 => hne (Prod.ext (Fin.ext hx1) (Fin.ext hy1)); omega
    · omega
  have hgood : ∀ p ∈ P, d < siteDist x p + t.1 + 1 ∧ d < siteDist y p + t.1 + 1 := fun p hp => by
    have hxp := hfar p (mem_filter.mp hp).1; have htri := siteDist_triangle x y p; dsimp only [t]; omega
  rcases hph with hm | hm
  · rw [← hphase] at hm
    exact (hut (x, y) (List.mem_map.mpr ⟨(⟨t, ⟨(x, y), hm⟩⟩, (x, y)),
      List.mem_filter.mpr ⟨allGates_mem _, decide_eq_true ⟨hxV, hyV, hgood⟩⟩, rfl⟩)).1 rfl
  · rw [← hphase] at hm
    exact (hut (y, x) (List.mem_map.mpr ⟨(⟨t, ⟨(y, x), hm⟩⟩, (y, x)),
      List.mem_filter.mpr ⟨allGates_mem _, decide_eq_true ⟨hyV, hxV, fun p hp => ⟨(hgood p hp).2, (hgood p hp).1⟩⟩⟩, rfl⟩)).2 rfl

end
end FinalLayer.Repaired
