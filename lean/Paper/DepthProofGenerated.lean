import Paper.DepthProofTilt
import Paper.ContourPressureGrowing

/-!
# Forward coefficient families for a growing sequence of matchings

The unrestricted mass is evaluated with the existing swap-duality and
purity theorems. Fresh inputs are commuted past exactly those earlier
gates which act on the old region.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Paper.DepthGeometry Paper.SwapScheduleConcrete
open Paper.DepthCount Paper.DepthNumbers Finset Real
open scoped Classical
noncomputable section

/-- W i is the active region just after gate layer i. Layers are indexed
from the first gate after the split, ending with the unweighted gate n+1. -/
structure Front (σ : ℕ → Fin 4) (W : ℕ → Labels) (L : Layers) (n : ℕ) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ n+1 → W i ⊆ W j
  layer : ∀ i ≤ n+1, IsLayer (W i) (σ i) (L i)

def forwardLaw (W : ℕ → Labels) (L : Layers) (i : ℕ) : SwapLaw :=
  fun f => grow (W i).toList (evalList (through L (i+1)) f) ∅

def weighted (σ : ℕ → Fin 4) (W : ℕ → Labels) (L : Layers) (i : ℕ) : ℝ :=
  forwardLaw W L i (fun S => exp ((κ:ℝ) * potential σ i (W i) S))

private theorem generated_seed (V : Labels) : Generated V (fun f => grow V.toList f ∅) := by
  have hg := generated_grow Generated.start V.toList V.nodup_toList (by simp)
  simpa using hg


namespace Front
variable {σ : ℕ → Fin 4} {W : ℕ → Labels} {L : Layers} {n i : ℕ}

theorem proper (h : Front σ W L n) (hi : i ≤ n+1) :
    ∀ e ∈ through L (i+1), e.1 ∈ W i ∧ e.2 ∈ W i ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨j, hj, hje⟩ := List.mem_flatMap.mp he
  have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
  exact (h.layer j (hj'.trans hi)).proper (h.mono j i hj' hi) e hje

theorem generated (h : Front σ W L n) (hi : i ≤ n+1) :
    Generated (W i) (forwardLaw W L i) :=
  generated_evalList (generated_seed _) _ (h.proper hi)

theorem support (h : Front σ W L n) (hi : i ≤ n+1) (S : Labels)
    (hp : 0 < forwardLaw W L i (atom S)) : Aligned (W i) S (σ i) := by
  by_contra hn
  have g := h.layer i hi
  have hzero : evalList (L i) (atom S) = fun _ => 0 := by
    funext T
    rw [(fair _).eval g.serial]
    have hne (k : Coins (L i)) : run (L i) (coinAt _ k) T ≠ S :=
      fun he => hn (he ▸ g.run_aligned (coinAt _ k) T)
    simp [atom,hne]
  have hgen : Generated (W i) (fun f => grow (W i).toList (evalList (through L i) f) ∅) := by
    apply generated_evalList (generated_seed _)
    intro e he
    apply h.proper hi
    rw [through_succ]
    exact List.mem_append_left _ he
  obtain ⟨a,_,ha⟩ := generated_rep hgen
  dsimp only at ha
  unfold forwardLaw at hp
  rw [through_succ, evalList_append, hzero, ha] at hp
  simp at hp


theorem coefficients (h : Front σ W L n) (hi : i ≤ n+1) :
    ∃ a : Labels → ℝ, (∀ S ∈ (W i).powerset, 0 ≤ a S) ∧
      (∀ f, forwardLaw W L i f = ∑ S ∈ (W i).powerset, a S * f S) ∧
      (∀ S ∈ (W i).powerset, 0 < a S → Aligned (W i) S (σ i)) ∧
      ∀ Y ∈ (W i).powerset, (∑ S ∈ (W i).powerset,
        a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1 := by
  obtain ⟨a,ha,hf,hp⟩ := generated_purity (h.generated hi)
  refine ⟨a,ha,hf,?_,hp⟩
  intro S hs hpos
  apply h.support hi
  rw [hf]
  simpa [atom,mul_ite,hs] using hpos

theorem law_step (h : Front σ W L n) (hi : i ≤ n) (f : TestFn) :
    forwardLaw W L (i+1) f =
      forwardLaw W L i (grow (W (i+1) \ W i).toList (evalList (L (i+1)) f)) := by
  let U := W (i+1) \ W i
  have hw := h.mono i (i+1) (by omega) (by omega)
  have hd : ∀ x ∈ U.toList, ∀ e ∈ through L (i+1), x ≠ e.1 ∧ x ≠ e.2 := by
    intro x hx e he
    have hne := (mem_sdiff.mp (mem_toList.mp hx)).2
    obtain ⟨he₁,he₂,_⟩ := h.proper (by omega : i ≤ n+1) e he
    exact ⟨fun h => hne (h ▸ he₁), fun h => hne (h ▸ he₂)⟩
  have hnd : ((W i).toList ++ U.toList).Nodup := by
    rw [List.nodup_append]
    exact ⟨nodup_toList _,nodup_toList _, fun _ h₁ h₂ =>
      (mem_sdiff.mp (mem_toList.mp h₂)).2 (mem_toList.mp h₁)⟩
  have hall : (W (i+1)).toList.toFinset = ((W i).toList ++ U.toList).toFinset := by
    simp [U,union_sdiff_of_subset hw]
  unfold forwardLaw
  rw [through_succ L (i+1), evalList_append, grow_nodup_congr (nodup_toList _) hnd hall _ ∅
    (by simp), grow_append, funext (grow_comm_evalList hd _)]


private theorem first_sum (V : Labels) (f : TestFn) {x : ℝ}
    (h : ∀ S, f S ≤ exp x) :
    grow V.toList f ∅ ≤ exp (V.card * log (4/3) + x) := by
  rw [grow_toList_eq_sum]
  apply (sum_le_sum (s := V.powerset) (fun S _ => mul_le_mul_of_nonneg_left (h S)
    (show (0:ℝ) ≤ (2/3:ℝ)^V.card by positivity))).trans
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
    ← mul_pow,exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 4/3)]
  norm_num

theorem first (h : Front σ W L n) {x : ℝ}
    (hsize : ((W 0).card:ℝ) ≤ 487872000^2*x^4) :
    weighted σ W L 0 ≤ exp (startCost x) := by
  unfold weighted forwardLaw
  rw [through_succ,show through L 0 = [] from rfl,List.nil_append]
  have g := h.layer 0 (by omega)
  apply le_trans (first_sum _ _ (x := (κ:ℝ)*(W 0).card) ?_)
  · apply exp_le_exp.mpr
    unfold startCost
    linarith only [hsize,mul_le_mul_of_nonneg_right initial_cost.le
      (Nat.cast_nonneg (α := ℝ) (W 0).card)]
  · intro S
    rw [(fair _).eval g.serial]
    have hs := (fair (L 0)).normal
    apply le_trans _ ((mul_le_of_le_one_left (exp_pos _).le hs.le))
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((fair _).nonneg k)
    rw [loss,← exp_add,exp_le_exp]
    exact (add_le_of_nonpos_left (neg_nonpos.mpr
      (mul_nonneg (log_nonneg (by norm_num)) (Nat.cast_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left (potential_upper _ _ _ _) Paper.DepthProof.kappa_pos.le)


theorem last (h : Front σ W L n) :
    forwardLaw W L (n+1) (fun _ => 1) ≤
      weighted σ W L n * exp (364/1000 * (W (n+1) \ W n).card) := by
  obtain ⟨a,ha,hf⟩ := generated_rep (h.generated (by omega : n ≤ n+1))
  rw [h.law_step le_rfl, weighted, hf, hf, sum_mul]
  apply sum_le_sum
  intro S hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (growing_last (σ := σ) (i := n)
    (h.layer _ le_rfl) (h.mono _ _ (by omega) le_rfl) (mem_powerset.mp hs)) (ha _ hs)

theorem terminal (h : Front σ W L n) {U : Labels} (hU : U ⊆ W (n+1)) :
    ∑ S ∈ (W (n+1)).powerset, flowList (W (n+1)) (through L (n+2)).reverse
      (seedPts (W (n+1)) U) S ≤
        weighted σ W L n * exp (364/1000 * (W (n+1) \ W n).card) :=
  (swap_duality_bound hU _ (h.proper le_rfl)).trans h.last


/-- Combining the generated coefficient law with the six contour estimates
gives the scalar recurrence for the entire forward sequence. -/
theorem recurrence (h : Front σ W L n) (hσ : Cyclic σ) {x ℓ B : ℝ}
    (hx : 1 ≤ x) (hℓ : 0 ≤ ℓ) (hb : 0 ≤ B)
    (hsize : ((W 0).card:ℝ) ≤ 487872000^2*x^4)
    (hp : ∀ i < n, ContourPressure.SlicePressure (W i) (σ i) x B ℓ)
    (τ : ℕ) {g : ℕ → ℝ} (hgn : ∀ i, 0 ≤ g i)
    (hg : ∀ i ≤ n, g (n-i) = ((W (i+1) \ W i).card:ℝ)) :
    Recurrence x τ n (weighted σ W L) g (35/100*B*ℓ) (kind σ) := by
  refine ⟨hx,by positivity,hgn,h.first hsize,kind_succ hσ,?_⟩
  intro i hi θ ht Y hY
  obtain ⟨a,ha,hf,hal,hpur⟩ := h.coefficients (by omega : i ≤ n+1)
  rw [weighted,hf] at hY
  rw [weighted,h.law_step hi.le,hf,hg i hi.le]
  exact ContourPressure.SlicePressure.growing_step (hp i hi) hσ (h.layer _ (by omega))
    (h.mono _ _ (by omega) (by omega)) hx ha hal hpur θ ht hY

end Front
end
end Paper.DepthProof
