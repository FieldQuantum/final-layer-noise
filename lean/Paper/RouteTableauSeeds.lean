import Paper.RouteTableauSampler

/-!
# A forward Clifford sampler with fair Boolean seeds

The running state contains the traced echelon list and the current
assignment. A retained site uses one insertion. Its discarded row, if
available inside the window, determines a bit by a signed Z query.
Otherwise a fresh seed bit supplies the result. Counting complete seed
arrays gives the law even for an empty retained set.
-/

set_option autoImplicit false
namespace Paper.RouteTableau

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.Empirical.Binary

variable {I : Type} [Fintype I] [LinearOrder I] {L d : ℕ}

/-- A transition uses only the dependency returned by this insertion. -/
def fromDrop (prog : List (Instruction (Site L))) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (r : Option (Traced I L)) : Option Bool :=
  match r with
  | none => none
  | some y =>
    if i.1.val - w ≤ y.row.stamp then
      (query prog y.sites).map (fun b => parity x (y.sites.erase i) ^^ b)
    else none

variable (M : I → Site L → F) (prog : List (Instruction (Site L)))
  (T : Finset (Site L)) (w : ℕ) (seed : ↥T → Bool)

private theorem fromDrop_eq (i : Site L) (x : Site L → Bool) :
    fromDrop prog w i x (put (single M i) (history M T i)).2 = predict M prog T w i x := by
  unfold predict dependency fromDrop
  cases (put (single M i) (history M T i)).2 with
  | none => rfl
  | some r => by_cases h : i.1.val - w ≤ r.row.stamp <;> simp [h]

/-- A one-pass implementation. Each seed bit is used at most once. -/
def sample : ℕ → List (Traced I L) × (Site L → Bool)
  | 0 => ([],fun _ => false)
  | n+1 =>
    let z := sample n
    if hn : n < L * L then
      let i := rowMajor L ⟨n,hn⟩
      if hi : i ∈ T then
        let r := put (single M i) z.1
        let v := fromDrop prog w i z.2 r.2
        (r.1,Function.update z.2 i (v.getD (seed ⟨i,hi⟩)))
      else z
    else z

def output : ↥T → Bool :=
  let z := sample M prog T w seed (L*L)
  fun i => z.2 i

theorem sample_basis (n : ℕ) :
    (sample M prog T w seed n).1 = scan M T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sample,scan]
    split
    · split <;> simp only [ih]
    · exact ih

private def pos (i : Site L) := ((rowMajor L).symm i).val

private theorem sample_now (i : ↥T) :
    (sample M prog T w seed (pos i.val + 1)).2 i =
      (predict M prog T w i (sample M prog T w seed (pos i.val)).2).getD (seed i) := by
  rw [sample]
  simp only [pos,dif_pos ((rowMajor L).symm i).isLt,Fin.eta,Equiv.apply_symm_apply,
    dif_pos i.property,Function.update_self,sample_basis]
  rw [← history,fromDrop_eq]

private theorem sample_stays (i : ↥T) {k : ℕ} (hi : pos i.val < k) :
    (sample M prog T w seed (k+1)).2 i = (sample M prog T w seed k).2 i := by
  by_cases hk : k < L*L
  · have hn : i.val ≠ rowMajor L ⟨k,hk⟩ := by
      intro he
      simp [pos,he] at hi
    simp only [sample,dif_pos hk]
    split
    · exact Function.update_of_ne hn _ _
    · rfl
  · simp only [sample,dif_neg hk]

private theorem prefix_test (z : ↥T → Bool) (k : ℕ) :
    (∀ i : ↥T, pos i.val < k → (sample M prog T w seed k).2 i = z i) ↔
      ∀ i : ↥T, pos i.val < k → (predict M prog T w i (pad T z)).getD (seed i) = z i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have now (i : ↥T) (hi : pos i.val = k)
        (hp : ∀ j : ↥T, pos j.val < k → (sample M prog T w seed k).2 j = z j) :
        (sample M prog T w seed (k+1)).2 i =
          (predict M prog T w i (pad T z)).getD (seed i) := by
      subst k
      rw [sample_now]
      suffices h : agreeOn (retainedWindow T w i)
          (sample M prog T w seed (pos i.val)).2 (pad T z) by rw [predict_reads _ _ _ _ _ h]
      intro j hj
      obtain ⟨ht,hw⟩ := mem_inter.mp hj
      have hl : pos j < pos i.val := (mem_filter.mp (mem_filter.mp hw).1).2
      rw [pad,dif_pos ht]
      exact (hp ⟨j,ht⟩ hl).symm
    constructor
    · intro h i hi
      have hp (j : ↥T) (hj : pos j.val < k) :=
        (sample_stays M prog T w seed j hj).symm.trans (h j (Nat.lt_succ_of_lt hj))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | he
      · exact ih.mp hp i hl
      · exact (now i he hp).symm.trans (h i hi)
    · intro h i hi
      have hp := ih.mpr fun j hj => h j (Nat.lt_succ_of_lt hj)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | he
      · exact (sample_stays M prog T w seed i hl).trans (hp i hl)
      · exact (now i he hp).trans (h i hi)

theorem output_iff (z : ↥T → Bool) :
    output M prog T w seed = z ↔
      ∀ i : ↥T, (predict M prog T w i (pad T z)).getD (seed i) = z i := by
  have h (i : Site L) : pos i < L*L := ((rowMajor L).symm i).isLt
  rw [funext_iff]
  simpa only [h,forall_true_left] using prefix_test M prog T w seed z (L*L)

noncomputable section

private theorem coin_count (a : Option Bool) (b : Bool) :
    ((univ.filter (fun c : Bool => a.getD c = b)).card : ℝ) / 2 = chance a b := by
  cases a with
  | none =>
    rw [chance_none]
    have he : univ.filter (fun c : Bool => (none : Option Bool).getD c = b) = {b} := by
      ext c; simp
    rw [he,card_singleton,Nat.cast_one]
  | some c =>
    rw [chance_some]
    by_cases h : b = c
    · simp [h]
    · simp [h,Ne.symm h]

theorem fraction (z : ↥T → Bool) :
    ((univ.filter (fun u => output M prog T w u = z)).card : ℝ) /
      Fintype.card (↥T → Bool) =
      ∏ i ∈ T, chance (predict M prog T w i (pad T z)) (pad T z i) := by
  let P := fun (i : ↥T) (c : Bool) => (predict M prog T w i (pad T z)).getD c = z i
  have he : univ.filter (fun u => output M prog T w u = z) =
      univ.filter (fun u => ∀ i, P i (u i)) := by
    ext u
    simp only [mem_filter,output_iff,P]
  have hc : (univ.filter (fun u => output M prog T w u = z)).card =
      ∏ i, (univ.filter (P i)).card := by
    rw [he,← Fintype.card_subtype,Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)),
      Fintype.card_pi]
    exact prod_congr rfl fun i _ => Fintype.card_subtype (P i)
  rw [hc,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,← prod_coe_sort T]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_bool,Nat.cast_ofNat,show pad T z i.val = z i by simp [pad]]
  exact coin_count _ _

/-- Exact law of the Boolean program for one Clifford trajectory, with
arbitrary losses and arbitrary window width. -/
theorem output_law (gs : List (Pulse (Site L))) (z : ↥T → Bool) :
    ((univ.filter (fun u => output (table gs) (gs.map encode) T w u = z)).card : ℝ) /
      Fintype.card (↥T → Bool) = rowSampler (run gs).law T w z := by
  rw [fraction,← generated_law]
  rfl

/-- With all previous rows available the same program samples the exact
retained marginal of the quantum circuit. -/
theorem output_marginal (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (hu : ∀ j, CliffordGate (U j)) (z : ↥T → Bool) :
    let gs := clean U hu
    ((univ.filter (fun u => output (table gs) (gs.map encode) T L u = z)).card : ℝ) /
      Fintype.card (↥T → Bool) = marginalDist (circuitBorn L d U) T z := by
  intro gs
  have he : (run gs).law = circuitBorn L d U := clean_law U hu
  rw [output_law,← generated_law,generated_full,he]

end
end Paper.RouteTableau
