import Paper.TensorChainContinuity
import Paper.TensorChainRounding

/-!
# Entrywise error on the doubled tensor network

For a fixed wire history, every occurrence contributes two entries.
Write the occurrence list explicitly, including its repetitions, for the
telescoping inequality. The boundary constraints are exact. The resulting
estimate is independent of how many histories have zero weight.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Exact
open Finset FinalLayer Paper.Circuit Paper.Strip Paper.TensorCost
noncomputable section

variable {L d : ℕ}

/-- The two copies use the same gate at different matrix positions. -/
structure Position where
  gate : Gate EdgeSpace
  row : EdgeSpace
  col : EdgeSpace
  adjoint : Bool

def value (F : Values) (p : Position) : ℂ :=
  if p.adjoint then star (F p.gate p.row p.col) else F p.gate p.row p.col

def pair (t : Fin d) (h : Site L → Hist d) (g : Occ L) : List Position :=
  let u := h g.1
  let v := h g.2.1
  [⟨g.2.2, ((u t.succ).1,(v t.succ).1), ((u t.castSucc).1,(v t.castSucc).1), false⟩,
   ⟨g.2.2, ((u t.succ).2,(v t.succ).2), ((u t.castSucc).2,(v t.castSucc).2), true⟩]

def positions (ls : Physical L d) (h : Site L → Hist d) : List Position :=
  (List.ofFn fun t => (ls t).flatMap (pair t h)).flatten

def count (ls : Physical L d) := 2*(List.ofFn ls).flatten.length

theorem positions_length (ls : Physical L d) (h : Site L → Hist d) :
    (positions ls h).length = count ls := by
  simp only [positions, count, List.length_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, List.length_flatMap, pair, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm 2, sum_mul]

private theorem layer_product (F : Values) (l : Layer L) (t : Fin d) (h : Site L → Hist d) :
    ((l.flatMap (pair t h)).map (value F)).prod =
      (l.map fun g => doubled F t g.2.2 (h g.1) (h g.2.1)).prod := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
    simp [pair, value, doubled]

theorem positions_prod (ls : Physical L d) (F : Values) (h : Site L → Hist d) :
    ((positions ls h).map (value F)).prod =
      ∏ t, ((ls t).map fun g => doubled F t g.2.2 (h g.1) (h g.2.1)).prod := by
  simp only [positions, List.map_flatten, List.prod_flatten, List.map_ofFn,
    List.prod_ofFn, Function.comp_def, layer_product]

theorem boundary_norm (ls : Physical L d) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (u : Hist d) :
    ‖boundary ls A i x s v u‖ ≤ 1 := by
  have ho (P : Prop) [Decidable P] :
      ‖GaussianInt.toComplex (if P then 1 else 0)‖ ≤ 1 := by
    split <;> simp
  simp only [boundary, wire, map_mul, map_prod, norm_mul, norm_prod]
  exact mul_le_one₀ (mul_le_one₀ (ho _) (norm_nonneg _) (ho _))
    (prod_nonneg fun _ _ => norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun _ _ => ho _))

private theorem list_product (l : List Position) (F : Values) :
    (l.map (value F)).prod = ∏ j, value F (l.get j) := by
  rw [← List.prod_ofFn]
  change _ = (List.ofFn (value F ∘ l.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]

private theorem position_norm (F : Values) {B : ℝ} (h : ∀ U a b, ‖F U a b‖ ≤ B)
    (p : Position) : ‖value F p‖ ≤ B := by
  rw [value]
  split
  · rw [norm_star]
    exact h _ _ _
  · exact h _ _ _

private theorem position_error (F G : Values) {δ : ℝ}
    (h : ∀ U a b, ‖F U a b - G U a b‖ ≤ δ) (p : Position) :
    ‖value F p - value G p‖ ≤ δ := by
  rw [value, value]
  split
  · rw [← star_sub, norm_star]
    exact h _ _ _
  · exact h _ _ _

variable (ls : Physical L d) (F G : Values) (A : Finset (Site L)) (i : Site L)
  (x : Site L → Bool) (s : Bool)
variable {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hf : ∀ U a b, ‖F U a b‖ ≤ B)
  (hg : ∀ U a b, ‖G U a b‖ ≤ B) (he : ∀ U a b, ‖F U a b - G U a b‖ ≤ δ)
include hB hδ hf hg he

theorem path_perturbation (h : Site L → Hist d) :
    ‖pathValue ls F A i x s h - pathValue ls G A i x s h‖ ≤
      (count ls : ℝ) * B^(count ls - 1) * δ := by
  rw [pathValue, pathValue, ← mul_sub, norm_mul, norm_prod,
    ← positions_prod ls F h, ← positions_prod ls G h, list_product, list_product]
  apply (mul_le_of_le_one_left (norm_nonneg _) (prod_le_one
    (fun _ _ => norm_nonneg _) (fun _ _ => boundary_norm _ _ _ _ _ _ _))).trans
  have ht := product_error (fun j => value F ((positions ls h).get j))
    (fun j => value G ((positions ls h).get j)) hB hδ
    (fun _ => position_norm F hf _) (fun _ => position_norm G hg _)
    (fun _ => position_error F G he _)
  exact ht.trans_eq (by rw [positions_length])

theorem network_perturbation :
    ‖(∑ h, pathValue ls F A i x s h) - ∑ h, pathValue ls G A i x s h‖ ≤
      2^(2*(d+1)*(L*L)) * ((count ls : ℝ) * B^(count ls - 1) * δ) := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := univ) fun h _ =>
    path_perturbation ls F G A i x s hB hδ hf hg he h).trans
  rw [sum_const, card_univ, nsmul_eq_mul, history_count, Nat.cast_pow, Nat.cast_ofNat]

end
end Paper.TensorChain.Exact
