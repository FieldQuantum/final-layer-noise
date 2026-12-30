import Paper.SquareFarIndependence

/-!
# A uniform positive probability of single-site bias

We use the amplitude of the all-zero string in the reduced circuit.
A gate whose entries differ by at most ε from the identity changes each
amplitude of a normalized state by at most 4ε. This gives a single open
neighbourhood in SU(4) valid at all system sizes for each fixed depth.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.SpecialUnitary
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

theorem amplitude_le_one {ψ : State V} (h : normSqState ψ = 1) (x : Config V) :
    ‖ψ x‖ ≤ 1 := by
  have hb : ‖ψ x‖ ^ 2 ≤ normSqState ψ :=
    single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
  nlinarith

/-- An entrywise perturbation of the identity, acting on the full state. -/
theorem gate_displacement {ψ : State V} (h : normSqState ψ = 1)
    (e : V × V) (U : Gate EdgeSpace) {ε : ℝ}
    (hu : ∀ a b, ‖U.val a b - (1 : Gate EdgeSpace).val a b‖ ≤ ε) (x : Config V) :
    ‖applyGate e U ψ x - ψ x‖ ≤ 4 * ε := by
  conv_lhs => arg 1; rhs; rw [← applyGate_one e ψ]
  unfold applyGate
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : EdgeSpace, ε := by
      apply sum_le_sum
      intro a _
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (amplitude_le_one h _)).trans (hu _ a)
    _ = _ := by simp [EdgeSpace, Qubit]

theorem list_displacement {ψ : State V} (h : normSqState ψ = 1)
    (gs : List (V × V × Gate EdgeSpace)) {ε : ℝ}
    (hgs : ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ ∀ a b,
      ‖g.2.2.val a b - (1 : Gate EdgeSpace).val a b‖ ≤ ε) (x : Config V) :
    ‖applyGateList gs ψ x - ψ x‖ ≤ gs.length * (4 * ε) := by
  induction gs generalizing ψ with
  | nil => simp [applyGateList]
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    let φ := applyGate (g.1, g.2.1) g.2.2 ψ
    have hn : normSqState φ = 1 := (applyGate_normSq hg.1 _ _).trans h
    have ht := ih hn (fun k hk => hgs k (List.mem_cons_of_mem g hk))
    change ‖applyGateList gs φ x - ψ x‖ ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (φ x) _).trans
      (add_le_add ht (gate_displacement h (g.1, g.2.1) g.2.2 hg.2 x))

/-- Entry threshold, positive also at depth zero. -/
def threshold (d : ℕ) : ℝ := 1 / (64 * ((maxGates d : ℝ) + 1))

theorem threshold_pos (d : ℕ) : 0 < threshold d := by unfold threshold; positivity

def nearIdentity (d : ℕ) : Set SU4 :=
  {U | ∀ a b, ‖U.val.val a b - (1 : Gate EdgeSpace).val a b‖ < threshold d}

theorem nearIdentity_open (d : ℕ) : IsOpen (nearIdentity d) := by
  unfold nearIdentity
  simp only [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  have hc : Continuous (fun U : SU4 => U.val.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  exact isOpen_lt (hc.sub continuous_const).norm continuous_const

theorem nearIdentity_pos (d : ℕ) : 0 < haarSU4.real (nearIdentity d) := by
  have h : (1 : SU4) ∈ nearIdentity d := by
    intro a b
    change ‖(1 : Gate EdgeSpace).val a b - (1 : Gate EdgeSpace).val a b‖ < _
    simpa using threshold_pos d
  exact ENNReal.toReal_pos ((nearIdentity_open d).measure_pos haarSU4 ⟨1,h⟩).ne'
    (measure_ne_top _ _)

/-- A uniform positive lower bound for the good-gate event. -/
def biasProbability (d : ℕ) := haarSU4.real (nearIdentity d) ^ maxGates d

theorem biasProbability_pos (d : ℕ) : 0 < biasProbability d :=
  pow_pos (nearIdentity_pos d) _

theorem biasProbability_le_one (d : ℕ) : biasProbability d ≤ 1 :=
  pow_le_one₀ (nearIdentity_pos d).le measureReal_le_one

variable {L d : ℕ}

namespace Scheduled
variable {σ : ℕ → Fin 4}

theorem identity_state (σ : ℕ → Fin 4) (L d : ℕ) : CycleCircuit.state σ L d 1 = ketZero (Site L) := by
  have he (gs : List (Site L × Site L × Gate EdgeSpace)) (hg : ∀ g ∈ gs, g.2.2 = 1) :
      applyGateList gs (ketZero (Site L)) = ketZero (Site L) := by
    induction gs with
    | nil => rfl
    | cons g l ih =>
      rw [applyGateList, List.foldl_cons, hg g List.mem_cons_self, applyGate_one]
      exact ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))
  apply he
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  rfl

theorem identity_probability (σ : ℕ → Fin 4) (L d : ℕ) (x : Site L → Bool) :
    CycleCircuit.born σ L d 1 x = if x = (fun _ => false) then 1 else 0 := by
  let z := fun _ : Site L => false
  have he : configBoolEquiv (Site L) x = (fun _ => 0) ↔ x = z := by
    change configBoolEquiv (Site L) x = configBoolEquiv (Site L) z ↔ x = z
    exact (configBoolEquiv (Site L)).injective.eq_iff
  rw [CycleCircuit.born, identity_state, bornProb, ketZero]
  by_cases h : x = z
  · simp [h, he, z, configBoolEquiv, boolToQubit]
  · rw [if_neg (mt he.mp h),if_neg h]
    simp

/-- It suffices to set just the cone gates to identity. -/
theorem single_identity {U : CycleCircuit.Gates σ L d} {i : Site L}
    (h : ∀ k ∈ keys σ d i, U k = 1) : single (CycleCircuit.born σ L d U) i false = 1 := by
  rw [single_congr (W := 1) (i := i) h]
  unfold single
  rw [sum_eq_single_of_mem (fun _ => false) (mem_univ _) (fun x _ hx => by
    rw [identity_probability, if_neg hx, zero_mul])]
  simp [identity_probability]

def goodGates (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) : Set (Ensemble σ L d) :=
  {U | ∀ k ∈ keys σ d i, U k ∈ nearIdentity d}

theorem goodGates_probability (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) :
    (productHaar (CycleCircuit.Index σ L d)).real (goodGates σ d i) =
      haarSU4.real (nearIdentity d) ^ (keys σ d i).card := by
  have he : goodGates σ d i =
      Set.univ.pi (fun k : CycleCircuit.Index σ L d => if k ∈ keys σ d i then nearIdentity d else Set.univ) := by
    ext U
    simp [Set.mem_pi, goodGates, Set.mem_ite_univ_right]
  rw [he, measureReal_def, productHaar, Measure.pi_pi, ENNReal.toReal_prod]
  have h (k : CycleCircuit.Index σ L d) :
      (haarSU4 (if k ∈ keys σ d i then nearIdentity d else Set.univ)).toReal =
        if k ∈ keys σ d i then haarSU4.real (nearIdentity d) else 1 := by
    split <;> simp [measureReal_def]
  simp_rw [h]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem goodGates_lower (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) :
    biasProbability d ≤ (productHaar (CycleCircuit.Index σ L d)).real (goodGates σ d i) := by
  rw [goodGates_probability]
  exact pow_le_pow_of_le_one (nearIdentity_pos d).le measureReal_le_one (card_keys σ d i)

theorem displacement_bound (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) :
    ((localList σ d i).length : ℝ) * (4 * threshold d) ≤ 1/16 := by
  have hm : ((localList σ d i).length : ℝ) ≤ maxGates d := by
    exact_mod_cast localList_length σ d i
  unfold threshold
  have hp : 0 < (maxGates d : ℝ) + 1 := by positivity
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem goodGates_ideal {U : Ensemble σ L d} {i : Site L} (hu : U ∈ goodGates σ d i) :
    7/8 ≤ single (CycleCircuit.born σ L d (embed U)) i false := by
  let ψ := localState (embed U) i
  let x : Site L → Bool := fun _ => false
  let y := configBoolEquiv (Site L) x
  let gs := (localList σ d i).map (packed (embed U))
  have hg : ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ ∀ a b,
      ‖g.2.2.val a b - (1 : Gate EdgeSpace).val a b‖ ≤ threshold d := by
    intro g h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    exact ⟨(wire_spec k).1, fun a b => (hu k (List.mem_toFinset.mpr hk) a b).le⟩
  have h := list_displacement (ketZero_normSq (Site L)) gs hg y
  rw [show gs.length = (localList σ d i).length by simp [gs]] at h
  have hz : ketZero (Site L) y = 1 := by
    simp [ketZero, y, x, configBoolEquiv, boolToQubit]
  rw [hz] at h
  have hs : ‖ψ y - 1‖ ≤ 1/16 := h.trans (displacement_bound σ d i)
  have ha : 15/16 ≤ ‖ψ y‖ := by
    have ht := (abs_norm_sub_norm_le (ψ y) 1).trans hs
    rw [norm_one] at ht
    linarith [(abs_le.mp ht).1]
  rw [single_local]
  have hb : bornProb ψ x ≤ single (bornProb ψ) i false := by
    have ht := single_le_sum
      (f := fun z : Site L → Bool => bornProb ψ z * (if z i = false then 1 else 0))
      (fun z _ => mul_nonneg (bornProb_nonneg _ _) (by split <;> norm_num)) (mem_univ x)
    simpa only [x, if_true, mul_one, single] using ht
  exact (show 7/8 ≤ ‖ψ y‖ ^ 2 by nlinarith).trans hb

theorem goodGates_noisy {γ : ℝ} (hγ : γ ≤ 1/3) {U : Ensemble σ L d} {i : Site L}
    (hu : U ∈ goodGates σ d i) : 3/4 ≤ zeroProb σ d γ i U := by
  rw [zeroProb, single_depol (CycleCircuit.born_sum σ L d (embed U))]
  have hm := mul_le_mul_of_nonneg_left (goodGates_ideal hu) (show 0 ≤ 1 - γ by linarith)
  linarith

/-- This lower bound is independent of both the site and the lattice size. -/
theorem zeroProb_lower (σ : ℕ → Fin 4) {γ : ℝ} (hγ : γ ≤ 1/3) (d : ℕ) (i : Site L) :
    biasProbability d ≤
      (productHaar (CycleCircuit.Index σ L d)).real {U | 3/4 ≤ zeroProb σ d γ i U} :=
  (goodGates_lower σ d i).trans (measureReal_mono fun _ hu => goodGates_noisy hγ hu)

end Scheduled
end
end Paper.SquareFar
