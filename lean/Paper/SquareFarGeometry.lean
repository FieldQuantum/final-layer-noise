import Paper.SquareFarProduct
import Paper.ShellCutCircuit
import Paper.CycleCircuitLightCone

/-!
# Independent gate sets in the four-matching circuit

The coloring works right up to the boundary. A gate at layer t (numbered
from zero) is kept if an endpoint has distance strictly below d − t.
Earlier omitted gates commute past every later kept gate. The omitted
gates then act off the measured site and cancel.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration
noncomputable section

variable {L d : ℕ}

/-- The number of residue classes used for spacing the selected sites. -/
def colors (d : ℕ) : ℕ := (2*d+1)^2

theorem colors_pos (d : ℕ) : 0 < colors d := by unfold colors; positivity

def color (d : ℕ) (v : Site L) : Site (2*d+1) :=
  (⟨v.1.val % (2*d+1), Nat.mod_lt _ (by omega)⟩,
    ⟨v.2.val % (2*d+1), Nat.mod_lt _ (by omega)⟩)

theorem nearby_same_color {x y : Site L} (h : color d x = color d y)
    (hd : gridDist x y ≤ 2*d) : x = y := by
  have h₁ : x.1.val ≡ y.1.val [MOD 2*d+1] := congrArg (fun v : Site (2*d+1) => v.1.val) h
  have h₂ : x.2.val ≡ y.2.val [MOD 2*d+1] := congrArg (fun v : Site (2*d+1) => v.2.val) h
  unfold gridDist at hd
  exact Prod.ext (Fin.ext (h₁.eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)))
    (Fin.ext (h₂.eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)))

/-- A separated set of density at least 1/(2d+1)², with no lower cutoff on L. -/
theorem exists_separated (L d : ℕ) :
    ∃ J : Finset (Site L), Separated d J ∧ L^2 ≤ colors d * J.card := by
  let F (c : Site (2*d+1)) := univ.filter (fun i : Site L => color d i = c)
  obtain ⟨c, _, hc⟩ := (univ : Finset (Site (2*d+1))).exists_max_image
    (fun a => (F a).card) univ_nonempty
  refine ⟨F c, ?_, ?_⟩
  · intro x hx y hy hne
    exact lt_of_not_ge fun h =>
      hne (nearby_same_color ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h)
  · have hsum : ∑ a, (F a).card = L^2 := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter]
      simp [Site, sq]
    rw [← hsum]
    calc
      _ ≤ ∑ _ : Site (2*d+1), (F c).card := sum_le_sum hc
      _ = _ := by simp [Site, colors, sq]

abbrev Key (L d : ℕ) := Fin (circuitEdges L d).length
abbrev Gates (L d : ℕ) := Key L d → Gate EdgeSpace

/-- The explicit interior lattice in S8. In each direction take the
sites d, d + (2d + 1), ... stopping at least d sites before the edge. -/
theorem interior_packing (h : 2*d+1 ≤ L) :
    ∃ J : Finset (Site L), Separated d J ∧
      (∀ i ∈ J, d ≤ i.1.val ∧ i.1.val + d < L ∧ d ≤ i.2.val ∧ i.2.val + d < L) ∧
      J.card = (L / (2*d+1)) ^ 2 ∧ L^2 ≤ 4 * colors d * J.card := by
  let step := 2*d+1
  let m := L / step
  have hs : 0 < step := by unfold step; omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hs).mpr (by simpa [step] using h)
  have hbound (i : Fin m) : d + step*i.val + d < L := by
    have he := (Nat.mul_le_mul_left step i.isLt).trans (Nat.mul_div_le L step)
    rw [Nat.mul_succ] at he
    unfold step at *
    omega
  let pick (i : Fin m) : Fin L := ⟨d+step*i.val, by have := hbound i; omega⟩
  let pair (x : Site m) : Site L := (pick x.1, pick x.2)
  have hinj : Function.Injective pick := by
    intro x y e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel (congrArg Fin.val e)))
  have hp : Function.Injective pair := fun _ _ h =>
    Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
  let J := univ.image pair
  have hj : J.card = m^2 := by
    rw [Finset.card_image_of_injective univ hp]
    simp [Site, sq]
  refine ⟨J,?_,?_,hj,?_⟩
  · intro x hx y hy hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    apply lt_of_not_ge
    intro hd
    apply hne
    apply nearby_same_color _ hd
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [color, pair, pick, step, Nat.add_mul_mod_self_left]
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact ⟨Nat.le_add_right _ _, hbound a.1, Nat.le_add_right _ _, hbound a.2⟩
  · have he : L ≤ step * (2*m) :=
      (Nat.lt_mul_div_succ L hs).le.trans (Nat.mul_le_mul_left step (show m+1 ≤ 2*m by omega))
    rw [hj]
    exact (Nat.pow_le_pow_left he 2).trans_eq (by unfold colors step; ring)

def maxGates (d : ℕ) := d * colors d

namespace Scheduled
open Paper.Sampler

variable {σ : ℕ → Fin 4}

theorem separated_moments (U : CycleCircuit.Gates σ L d)
    {J : Finset (Site L)} (hj : Separated d J) (A : Finset (Site L)) (ha : A ⊆ J) :
    walsh (CycleCircuit.born σ L d U) A = ∏ i ∈ A, walsh (CycleCircuit.born σ L d U) {i} := by
  induction A using Finset.induction_on with
  | empty => simp [walsh, character, CycleCircuit.born_sum]
  | @insert i A hi ih =>
    obtain ⟨hiJ,hA⟩ := insert_subset_iff.mp ha
    rw [prod_insert hi, ← ih hA, show insert i A = {i} ∪ A by ext; simp]
    apply CycleCircuit.light_cone_factorization
    intro j hj' k hk
    obtain rfl := mem_singleton.mp hj'
    exact hj _ hiJ _ (hA hk) (fun e => hi (e ▸ hk))

theorem separated_marginal (U : CycleCircuit.Gates σ L d)
    {J : Finset (Site L)} (hj : Separated d J) (z : ↥J → Bool) :
    marginalDist (CycleCircuit.born σ L d U) J z = ∏ i : ↥J, single (CycleCircuit.born σ L d U) i.val (z i) :=
  marginal_of_moments (CycleCircuit.born_sum σ L d U) J (separated_moments U hj) z

/-- Independent local replacement preserves the product law on separated sites. -/
theorem separated_noisy_marginal (γ : ℝ)
    (U : CycleCircuit.Gates σ L d)
    {J : Finset (Site L)} (hj : Separated d J) (z : ↥J → Bool) :
    marginalDist (depol γ (CycleCircuit.born σ L d U)) J z =
      ∏ i : ↥J, single (depol γ (CycleCircuit.born σ L d U)) i.val (z i) := by
  rw [marginal_depol, depol, push]
  simp_rw [separated_marginal U hj, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ↥J) (b : Bool) =>
    single (CycleCircuit.born σ L d U) i.val b * depBit γ b (z i))]
  apply prod_congr rfl
  intro i _
  have hs := single_sum (CycleCircuit.born_sum σ L d U) i.val
  rw [single_depol (CycleCircuit.born_sum σ L d U)]
  rw [Fintype.sum_bool] at hs ⊢
  cases z i <;> simp [depBit_eq] <;> linear_combination γ / 2 * hs

def wire (k : CycleCircuit.Index σ L d) := (CycleCircuit.edges σ L d).get k

theorem wire_spec (k : CycleCircuit.Index σ L d) :
    (wire k).1 ≠ (wire k).2 ∧ gridDist (wire k).1 (wire k).2 = 1 :=
  CycleCircuit.edges_proper (List.get_mem _ k)

def omitted (i : Site L) (k : CycleCircuit.Index σ L d) : Bool :=
  decide (d ≤ ShellCut.layerOf σ L d k + gridDist (wire k).1 i ∧
    d ≤ ShellCut.layerOf σ L d k + gridDist (wire k).2 i)

/-- The order of the keys agrees with the order of circuit execution. -/
def localList (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) : List (CycleCircuit.Index σ L d) :=
  (List.finRange _).filter (fun k => !omitted i k)

def keys (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) : Finset (CycleCircuit.Index σ L d) := (localList σ d i).toFinset

theorem mem_keys {i : Site L} {k : CycleCircuit.Index σ L d} : k ∈ keys σ d i ↔ omitted i k = false := by
  simp [keys, localList]

theorem kept_distance {i : Site L} {k : CycleCircuit.Index σ L d} (h : omitted i k = false) :
    ShellCut.layerOf σ L d k + gridDist (wire k).1 i ≤ d ∧
    ShellCut.layerOf σ L d k + gridDist (wire k).2 i ≤ d := by
  simp only [omitted, decide_eq_false_iff_not] at h
  have h₁ := gridDist_triangle (wire k).1 (wire k).2 i
  have h₂ := gridDist_triangle (wire k).2 (wire k).1 i
  rw [gridDist_symm (wire k).2 (wire k).1] at h₂
  have he := (wire_spec k).2
  omega

theorem keys_disjoint {i j : Site L} (hsep : 2*d < gridDist i j) :
    Disjoint (keys σ d i) (keys σ d j) := by
  rw [disjoint_left]
  intro k hi hj
  have h₁ := (kept_distance (mem_keys.mp hi)).1
  have h₂ := (kept_distance (mem_keys.mp hj)).1
  have h := gridDist_triangle i (wire k).1 j
  rw [gridDist_symm i (wire k).1] at h
  omega

/-- A gate is identified within one light cone by its layer and the
residue class of its first endpoint. Matching disjointness is essential. -/
theorem card_keys (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) : (keys σ d i).card ≤ maxGates d := by
  let code (k : CycleCircuit.Index σ L d) : Fin d × Site (2*d+1) :=
    (⟨ShellCut.layerOf σ L d k, (ShellCut.layerOf_spec σ L d k).1⟩, color d (wire k).1)
  rw [show maxGates d = (univ : Finset (Fin d × Site (2*d+1))).card by
    simp [maxGates, colors, Site, sq]]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  intro a ha b hb he
  have hl : ShellCut.layerOf σ L d a = ShellCut.layerOf σ L d b := congrArg (fun c => c.1.val) he
  have hc : color d (wire a).1 = color d (wire b).1 := congrArg Prod.snd he
  have h₁ := (kept_distance (mem_keys.mp ha)).1
  have h₂ := (kept_distance (mem_keys.mp hb)).1
  have h := gridDist_triangle (wire a).1 i (wire b).1
  rw [gridDist_symm i] at h
  by_contra hab
  have hh : gridDist (wire a).1 (wire b).1 ≤ 2*d := by omega
  exact (ShellCut.layer_disjoint hab hl).1 (nearby_same_color hc hh)

theorem localList_length (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) : (localList σ d i).length ≤ maxGates d := by
  have hn : (localList σ d i).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hn]
  exact card_keys σ d i

/-- Omitted gates can be commuted to the end. -/
theorem omitted_disjoint (i : Site L) (a b : CycleCircuit.Index σ L d) (hab : a < b)
    (ha : omitted i a = true) (hb : omitted i b = false) :
    (wire a).1 ≠ (wire b).1 ∧ (wire a).1 ≠ (wire b).2 ∧
    (wire a).2 ≠ (wire b).1 ∧ (wire a).2 ≠ (wire b).2 := by
  rcases (ShellCut.layerOf_mono hab.le).eq_or_lt with h | h
  · exact ShellCut.layer_disjoint hab.ne h
  have ⟨h₁,h₂⟩ := kept_distance hb
  have ⟨h₃,h₄⟩ := of_decide_eq_true ha
  refine ⟨?_,?_,?_,?_⟩
  · intro e; rw [e] at h₃; omega
  · intro e; rw [e] at h₃; omega
  · intro e; rw [e] at h₄; omega
  · intro e; rw [e] at h₄; omega

def packed (U : CycleCircuit.Gates σ L d) (k : CycleCircuit.Index σ L d) : Site L × Site L × Gate EdgeSpace :=
  ((wire k).1, (wire k).2, U k)

def localState (U : CycleCircuit.Gates σ L d) (i : Site L) : State (Site L) :=
  applyGateList ((localList σ d i).map (packed U)) (ketZero (Site L))

theorem packed_proper (U : CycleCircuit.Gates σ L d) (ks : List (CycleCircuit.Index σ L d)) :
    ∀ g ∈ ks.map (packed U), g.1 ≠ g.2.1 := by
  intro g hg
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
  exact (wire_spec k).1

theorem localState_norm (U : CycleCircuit.Gates σ L d) (i : Site L) :
    normSqState (localState U i) = 1 := by
  rw [localState, applyGateList_normSq _ (packed_proper U _), ketZero_normSq]

/-- Exact light-cone cancellation, retaining the gate indices for the
subsequent probabilistic argument. -/
theorem single_local (U : CycleCircuit.Gates σ L d) (i : Site L) (b : Bool) :
    single (CycleCircuit.born σ L d U) i b = single (bornProb (localState U i)) i b := by
  let out := ((List.finRange _).filter (omitted i : CycleCircuit.Index σ L d → Bool)).map (packed U)
  have hu : CycleCircuit.state σ L d U = applyGateList out (localState U i) :=
    zipGates_commute_partition (CycleCircuit.edges σ L d) U (omitted i)
      (omitted_disjoint i) (ketZero (Site L))
  have ho : ∀ g ∈ out, g.1 ∉ ({i} : Finset (Site L)) ∧ g.2.1 ∉ ({i} : Finset (Site L)) := by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    have ⟨h₁,h₂⟩ := of_decide_eq_true (List.mem_filter.mp hk).2
    have ht := (ShellCut.layerOf_spec σ L d k).1
    simp only [packed, mem_singleton]
    constructor
    · intro e; rw [e, gridDist_self] at h₁; omega
    · intro e; rw [e, gridDist_self] at h₂; omega
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [single_walsh (CycleCircuit.born_sum σ L d U),
    single_walsh (bornProb_sum _ (localState_norm U i))]
  unfold CycleCircuit.born
  rw [hu, walsh_bornProb_eq_expectZ, walsh_bornProb_eq_expectZ,
    applyGateList_expectZ_outside out (packed_proper U _) ho]

theorem single_congr {U W : CycleCircuit.Gates σ L d} {i : Site L}
    (h : ∀ k ∈ keys σ d i, U k = W k) (b : Bool) :
    single (CycleCircuit.born σ L d U) i b = single (CycleCircuit.born σ L d W) i b := by
  rw [single_local, single_local]
  have he : (localList σ d i).map (packed U) = (localList σ d i).map (packed W) := by
    apply List.map_congr_left
    intro k hk
    simp [packed, h k (List.mem_toFinset.mpr hk)]
  rw [localState, localState, he]

end Scheduled
end
end Paper.SquareFar
