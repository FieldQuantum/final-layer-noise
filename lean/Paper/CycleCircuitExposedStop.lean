import Paper.CycleCircuitExposedGap

/-!
# First admissible shell and its local certificate

Only the pattern inside the stopping rectangle is recorded. The same
pattern simultaneously verifies the stop and rules out earlier stops.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


def tolerance (K : ℕ) := log (3*(K:ℝ)^2) / ((K/8:ℕ):ℝ)

def ratio (N K : ℕ) (v u : Point) (A : Labels) (j : ℕ) :=
  ((chargeCells N K v u A j).card:ℝ) / ((occ N K v u A j).card:ℝ)

def Pass (N K : ℕ) (v u : Point) (A : Labels) (j : ℕ) :=
  1 ≤ j ∧ ratio N K v u A j ≤ tolerance K

def First (N K : ℕ) (v u : Point) (A : Labels) (j : ℕ) :=
  Pass N K v u A j ∧ ∀ s < j, ¬Pass N K v u A s

variable {A A' : Labels}

theorem first_exists (hK : 8 ≤ K) (hv : v ∈ grid N) (hu : u ∈ grid N)
    (hs : side v u) (ha : selected K v u A) :
    ∃ j ≤ K/8, First N K v u A j := by
  have h : 0 < K := by omega
  let k (j : ℕ) := ((occ N K v u A j).card:ℝ)
  let b (j : ℕ) := ((chargeCells N K v u A (j+1)).card:ℝ)
  have hp (j : ℕ) (_ : j ≤ K/8) : 1 ≤ k j := by
    unfold k
    exact_mod_cast occupied_pos h hv hu ha j
  have hb (j : ℕ) (_ : j < K/8) : b j ≤ k (j+1) - k j := by
    rw [le_sub_iff_add_le]
    unfold b k
    exact_mod_cast charge_count h hv u A j
  obtain ⟨j,hj,hb⟩ := shell_estimate (show 0 < K/8 by omega) k b hp hb
  have hk : k (K/8) ≤ 3*(K:ℝ)^2 := by
    unfold k
    exact_mod_cast (occupied_le h hv hu hs ha (le_refl (K/8))).trans
      (Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide))
  have hpass : Pass N K v u A (j+1) :=
    ⟨Nat.succ_pos _,hb.trans (div_le_div_of_nonneg_right
      (log_le_log (zero_lt_one.trans_le (hp _ (le_refl _))) hk) (by positivity))⟩
  have he : ∃ s, Pass N K v u A s := ⟨_,hpass⟩
  exact ⟨Nat.find he,(Nat.find_min' he hpass).trans hj, Nat.find_spec he,
    fun _ h => Nat.find_min he h⟩

theorem first_unique (hj : First N K v u A j) (hs : First N K v u A s) : j = s :=
  le_antisymm (le_of_not_gt fun h => hj.2 s h hs.1) (le_of_not_gt fun h => hs.2 j h hj.1)

theorem occ_local (hK : 0 < K) (hv : v ∈ grid N)
    (he : occ N K v u A j = occ N K v u A' j) (hs : s ≤ j) :
    occ N K v u A s = occ N K v u A' s := by
  have h := congrArg (fun B => B ∩ tiles N K v u s) he
  have hsub : tiles N K v u s ⊆ tiles N K v u j := tiles_mono hK hv hs
  simpa only [occ,inter_assoc,inter_eq_right.mpr hsub] using h

theorem first_local (hK : 0 < K) (hv : v ∈ grid N)
    (he : occ N K v u A j = occ N K v u A' j) :
    First N K v u A j ↔ First N K v u A' j := by
  have h (s : ℕ) (hs : s ≤ j) : Pass N K v u A s ↔ Pass N K v u A' s := by
    unfold Pass ratio chargeCells
    rw [occ_local hK hv he hs]
  exact ⟨fun f => ⟨(h _ (le_refl _)).mp f.1,
      fun s hs e => f.2 s hs ((h s hs.le).mpr e)⟩,
    fun f => ⟨(h _ (le_refl _)).mpr f.1,
      fun s hs e => f.2 s hs ((h s hs.le).mp e)⟩⟩

theorem selected_occ (hK : 0 < K) (hv : v ∈ grid N) (hu : u ∈ grid N) (j : ℕ) :
    selected K v u (occ N K v u A j) ↔ selected K v u A := by
  have h := contains hK hv hu j
  have hv' : blockCells K v ⊆ tiles N K v u j := subset_union_left.trans h
  have hu' : blockCells K u ⊆ tiles N K v u j := subset_union_right.trans h
  simp only [selected,occ,disjoint_iff_inter_eq_empty,inter_assoc,inter_eq_right.mpr hv',
    inter_eq_right.mpr hu']

end
end Paper.CycleCircuit.Exposed
