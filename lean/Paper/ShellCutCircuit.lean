import Paper.CircuitDisintegration
import Paper.CycleCircuit

/-!
# Timed gates and Walsh coefficients of an arbitrarily ordered four-matching circuit

The proofs generalize the clock and marginal-distribution constructions
in `Paper.CircuitDisintegration` to the ordering used by the S11 cut.
-/

set_option autoImplicit false

namespace Paper.ShellCut

open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.LightCone Paper.CoarseGrid Paper.LocalGeometry
open Paper.CircuitDisintegration Paper.CycleCircuit
open scoped Kronecker ComplexConjugate Classical

noncomputable section

variable (σ : ℕ → Fin 4)

/-- Layer-tagged gate list `(t, e)` of the concrete depth-`d` four-matching circuit. -/
def timedEdges (L d : ℕ) : List (ℕ × (Site L × Site L)) :=
  (List.range d).flatMap fun t =>
    (matchingEdges L (σ t)).map fun e => (t, e)

theorem timedEdges_map_snd (L d : ℕ) :
    (timedEdges σ L d).map Prod.snd = edges σ L d := by
  simp [timedEdges, edges, List.map_flatMap, List.map_map, Function.comp_def]

theorem timedEdges_length (L d : ℕ) :
    (timedEdges σ L d).length = (edges σ L d).length := by
  rw [← timedEdges_map_snd σ L d, List.length_map]

theorem timedEdges_nodup (L d : ℕ) : (timedEdges σ L d).Nodup := by
  unfold timedEdges
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (matchingEdges_nodup L _).map fun _ _ h => congrArg Prod.snd h, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun t₁ _ t₂ _ hne x hx1 hx2 => ?_
  simp only [List.mem_map] at hx1 hx2
  rcases hx1 with ⟨e₁, _, rfl⟩; rcases hx2 with ⟨e₂, _, h2⟩
  exact hne (congrArg Prod.fst h2).symm

/-- Exact layer index `t ∈ {0, ..., d - 1}` of gate `k` in `edges σ L d`. -/
def layerOf (L d : ℕ) (k : Fin (edges σ L d).length) : ℕ :=
  ((timedEdges σ L d).get ⟨k.1, (timedEdges_length σ L d).symm ▸ k.2⟩).1

theorem timedEdges_get_eq (L d : ℕ) (k : Fin (edges σ L d).length) :
    (timedEdges σ L d).get ⟨k.1, (timedEdges_length σ L d).symm ▸ k.2⟩ =
      (layerOf σ L d k, (edges σ L d).get k) := by
  refine Prod.ext rfl ?_
  have hlen : k.1 < (timedEdges σ L d).length := by rw [timedEdges_length]; exact k.2
  have h := congrArg (fun l : List (Site L × Site L) => l[k.1]?) (timedEdges_map_snd σ L d)
  dsimp only at h
  rw [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem k.2] at h
  exact Option.some.inj h

theorem layerOf_spec (L d : ℕ) (k : Fin (edges σ L d).length) :
    layerOf σ L d k < d ∧
    (edges σ L d).get k ∈
      matchingEdges L (σ (layerOf σ L d k)) := by
  have hmem : (layerOf σ L d k, (edges σ L d).get k) ∈ timedEdges σ L d := by
    rw [← timedEdges_get_eq]
    exact List.get_mem _ _
  simp only [timedEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
  rcases hmem with ⟨t, ht, e, he, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨ht, he⟩

/-- Layers are weakly increasing along `edges σ L d`. -/
theorem layerOf_mono {σ : ℕ → Fin 4} {L d : ℕ} {k₁ k₂ : Fin (edges σ L d).length} (h : k₁ ≤ k₂) :
    layerOf σ L d k₁ ≤ layerOf σ L d k₂ := by
  have hpair : ((timedEdges σ L d).map Prod.fst).Pairwise (· ≤ ·) := by
    unfold timedEdges
    rw [List.map_flatMap]
    have hinner : ∀ t : ℕ, ((matchingEdges L (σ t)).map
        (fun e => (t, e))).map Prod.fst =
        List.replicate (matchingEdges L (σ t)).length t := fun t => by
      induction matchingEdges L (σ t) with
      | nil => rfl
      | cons _ _ ih => simp [List.replicate_succ, ih]
    simp_rw [hinner]
    rw [List.pairwise_flatMap]
    refine ⟨fun t _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    refine List.pairwise_lt_range.imp fun {t₁ t₂} hlt => ?_
    intro x hx y hy
    rw [List.mem_replicate.mp hx |>.2, List.mem_replicate.mp hy |>.2]
    exact hlt.le
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hlen : ((timedEdges σ L d).map Prod.fst).length = (edges σ L d).length := by
      rw [List.length_map, timedEdges_length]
    have hrel := List.pairwise_iff_getElem.mp hpair k₁.1 k₂.1 (by omega) (by omega) hlt
    simpa [layerOf] using hrel

/-- Two distinct gates in the same layer of `edges σ L d` are vertex-disjoint. -/
theorem layer_disjoint {σ : ℕ → Fin 4} {L d : ℕ} {k₁ k₂ : Fin (edges σ L d).length}
    (hne : k₁ ≠ k₂) (hlay : layerOf σ L d k₁ = layerOf σ L d k₂) :
    ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
    ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
    ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
    ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2 := by
  have hs1 := (layerOf_spec σ L d k₁).2
  have hs2 := (layerOf_spec σ L d k₂).2
  rw [← hlay] at hs2
  have hene : (edges σ L d).get k₁ ≠ (edges σ L d).get k₂ := by
    intro heq
    have hnd := timedEdges_nodup σ L d
    have hpair_eq : (timedEdges σ L d).get ⟨k₁.1, (timedEdges_length σ L d).symm ▸ k₁.2⟩ =
        (timedEdges σ L d).get ⟨k₂.1, (timedEdges_length σ L d).symm ▸ k₂.2⟩ := by
      rw [timedEdges_get_eq, timedEdges_get_eq, hlay, heq]
    have hidx := List.nodup_iff_injective_get.mp hnd hpair_eq
    have hval : k₁.1 = k₂.1 := by simpa using congrArg Fin.val hidx
    exact hne (Fin.ext hval)
  exact matchingEdges_disjoint hs1 hs2 hene

/-- Exact layer-by-layer forward causal reachability in the concrete depth-`d` 4-matching circuit. -/
inductive FwdPath (σ : ℕ → Fin 4) (L d : ℕ) : ℕ → Site L → ℕ → Site L → Prop
  | refl (t : ℕ) (x : Site L) : FwdPath σ L d t x t x
  | stay {t₁ t₂ : ℕ} {x₁ x₂ : Site L} (h : FwdPath σ L d t₁ x₁ t₂ x₂) :
      FwdPath σ L d t₁ x₁ (t₂ + 1) x₂
  | cross {t₁ t₂ : ℕ} {x₁ x₂ y : Site L} (h : FwdPath σ L d t₁ x₁ t₂ x₂)
      (he : (x₂, y) ∈ matchingEdges L (σ t₂) ∨
            (y, x₂) ∈ matchingEdges L (σ t₂)) :
      FwdPath σ L d t₁ x₁ (t₂ + 1) y

theorem fwdPath_le_time {σ : ℕ → Fin 4} {L d t₁ t₂ : ℕ} {x₁ x₂ : Site L}
    (h : FwdPath σ L d t₁ x₁ t₂ x₂) : t₁ ≤ t₂ := by
  induction h with
  | refl => exact le_rfl
  | stay _ ih => omega
  | cross _ _ ih => omega

/-- Transitivity of `FwdPath`. -/
theorem fwdPath_trans {σ : ℕ → Fin 4} {L d t₁ t₂ t₃ : ℕ} {x₁ x₂ x₃ : Site L}
    (h1 : FwdPath σ L d t₁ x₁ t₂ x₂) (h2 : FwdPath σ L d t₂ x₂ t₃ x₃) :
    FwdPath σ L d t₁ x₁ t₃ x₃ := by
  induction h2 with
  | refl => exact h1
  | stay _ ih => exact FwdPath.stay (ih h1)
  | cross _ he ih => exact FwdPath.cross (ih h1) he

/-- Repeated `stay`: any wire reaches itself at any later time `t₁ ≤ t₂`. -/
theorem fwdPath_stay_le {σ : ℕ → Fin 4} {L d t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : Site L) :
    FwdPath σ L d t₁ x t₂ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact FwdPath.refl t₁ x
  | succ k ih => exact FwdPath.stay ih

/-- Marginal Born distribution of `born σ L d U` on a measured site subset `M_sites`. -/
def marginal (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (edges σ L d).length → Gate EdgeSpace)
    (y : {x : Site L // x ∈ M_sites} → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ M_sites}, x v.1 = y v),
    born σ L d U x

theorem marginal_nonneg (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (edges σ L d).length → Gate EdgeSpace) (y : {x : Site L // x ∈ M_sites} → Bool) :
    0 ≤ marginal σ L d M_sites U y :=
  sum_nonneg fun x _ => born_nonneg σ L d U x

theorem marginal_sum (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (edges σ L d).length → Gate EdgeSpace) :
    ∑ y : {x : Site L // x ∈ M_sites} → Bool, marginal σ L d M_sites U y = 1 := by
  unfold marginal
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Site L → Bool)))
    (t := (univ : Finset ({x : Site L // x ∈ M_sites} → Bool)))
    (g := fun (x : Site L → Bool) (v : {x : Site L // x ∈ M_sites}) => x v.1)
    (fun _ _ => mem_univ _) (born σ L d U)
  have hfilt : ∀ y : {x : Site L // x ∈ M_sites} → Bool,
      univ.filter (fun x : Site L → Bool => (fun v : {x : Site L // x ∈ M_sites} => x v.1) = y) =
      univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ M_sites}, x v.1 = y v) := fun y => by
    ext x; simp [funext_iff]
  simp_rw [hfilt] at hfib
  rw [hfib, born_sum]

theorem walsh_marginal (L d : ℕ) (M_sites : Finset (Site L))
    (U : Fin (edges σ L d).length → Gate EdgeSpace)
    (S : Finset {x : Site L // x ∈ M_sites}) :
    walsh (marginal σ L d M_sites U) S = walsh (born σ L d U) (S.image Subtype.val) := by
  unfold walsh marginal
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Site L → Bool)))
    (t := (univ : Finset ({x : Site L // x ∈ M_sites} → Bool)))
    (g := fun (x : Site L → Bool) (v : {x : Site L // x ∈ M_sites}) => x v.1)
    (fun _ _ => mem_univ _)
    (fun x => born σ L d U x * character x (S.image Subtype.val))
  rw [← hfib]
  apply sum_congr rfl; intro y _
  have hfilt : univ.filter (fun x : Site L → Bool => (fun v : {x : Site L // x ∈ M_sites} => x v.1) = y) =
      univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ M_sites}, x v.1 = y v) := by
    ext x; simp [funext_iff]
  rw [hfilt, Finset.sum_mul]
  apply sum_congr rfl; intro x hx
  have hxy := (mem_filter.mp hx).2
  congr 1
  unfold character
  rw [Finset.prod_image (fun a _ b _ hab => Subtype.ext hab)]
  exact prod_congr rfl fun v _ => by rw [hxy v]

theorem continuous_marginal (L d : ℕ) (M_sites : Finset (Site L))
    (y : {x : Site L // x ∈ M_sites} → Bool) :
    Continuous (fun U : Fin (edges σ L d).length → Gate EdgeSpace =>
      marginal σ L d M_sites U y) :=
  continuous_finset_sum _ fun x _ => born_continuous σ L d x

/-- Product probability measure `ν_M = circuitHaar × unifBool` on `(U, z)` for measured sites `M_sites`. -/
def flipMeasure (L d : ℕ) (M_sites : Finset (Site L)) :
    Measure ((Fin (edges σ L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) :=
  (circuitHaar (Fin (edges σ L d).length)).prod (unifBool {x : Site L // x ∈ M_sites})

instance instIsProbabilityMeasureCircuitFlip (L d : ℕ) (M_sites : Finset (Site L)) :
    IsProbabilityMeasure (flipMeasure σ L d M_sites) := by
  unfold flipMeasure; infer_instance

/-- Signed Walsh table on `M_sites` for `(U, z)`. -/
def table (L d : ℕ) (M_sites : Finset (Site L))
    (u : (Fin (edges σ L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool))
    (S : Finset {x : Site L // x ∈ M_sites}) : ℝ :=
  signedWalsh (marginal σ L d M_sites u.1) u.2 S

theorem table_stat (L d : ℕ) (M_sites : Finset (Site L))
    (S : Finset {x : Site L // x ∈ M_sites}) :
    Statistic (fun u => table σ L d M_sites u S) := by
  refine ⟨?_, 1, fun ⟨U, z⟩ => ?_⟩
  · refine measurable_prod_finite_right fun z => ?_
    have hc : Continuous (fun U => signedWalsh (marginal σ L d M_sites U) z S) :=
      (continuous_finset_sum _ fun y _ =>
        (continuous_marginal σ L d M_sites y).mul continuous_const).mul continuous_const
    exact hc.measurable
  · unfold table signedWalsh walsh
    have hch : ∀ y, |character y S| = 1 := fun y => by
      unfold character
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun v _ => by cases y v <;> simp [signBit]
    rw [abs_mul, hch z, mul_one]
    calc |∑ y, marginal σ L d M_sites U y * character y S|
        ≤ ∑ y, |marginal σ L d M_sites U y * character y S| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, marginal σ L d M_sites U y := sum_congr rfl fun y _ => by
          rw [abs_mul, abs_of_nonneg (marginal_nonneg σ L d M_sites U y), hch y, mul_one]
      _ = 1 := marginal_sum σ L d M_sites U

theorem table_flipLaw (L d : ℕ) (M_sites : Finset (Site L)) :
    FlipLaw (flipMeasure σ L d M_sites) (table σ L d M_sites) := by
  refine ⟨table_stat σ L d M_sites, fun i => ?_⟩
  refine ⟨fun p => (p.1, invertBit p.2 i),
    (MeasurePreserving.id _).prod (measurePreserving_invertBit i), fun ⟨U, z⟩ S => ?_⟩
  unfold table signedWalsh
  rw [character_flip, mul_assoc]

theorem table_avgNorm_eq_one (L d : ℕ) (M_sites : Finset (Site L)) :
    avgNorm (flipMeasure σ L d M_sites) (table σ L d M_sites) = 1 := by
  unfold avgNorm flipMeasure
  have hint : Integrable (fun u => |series (table σ L d M_sites) u|)
      ((circuitHaar _).prod (unifBool _)) :=
    (stat_int (flip_stat (table_flipLaw σ L d M_sites))).abs
  rw [integral_prod _ hint]
  have hinner : ∀ U, (∫ z, |series (table σ L d M_sites) (U, z)| ∂unifBool _) = 1 := fun U => by
    rw [integral_unifBool]
    have hterm : ∀ z, |series (table σ L d M_sites) (U, z)| =
        (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} * marginal σ L d M_sites U z := fun z => by
      change |∑ S, signedWalsh (marginal σ L d M_sites U) z S| = _
      rw [walsh_invert, abs_of_nonneg (mul_nonneg (by positivity) (marginal_nonneg σ L d M_sites U z))]
    rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum, marginal_sum, mul_one]
    have hpos : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} ≠ 0 := by positivity
    field_simp [hpos]
  simp_rw [hinner]
  simp

private lemma unifBool_cellEntries_mass_eq_one {I : Type} [DecidableEq I] [Fintype I]
    (p : (I → Bool) → ℝ) (hsum : ∑ z : I → Bool, p z = 1) (i₀ j₀ : I) :
    (∫ z : I → Bool,
      FinalLayer.mass (entry p z) (entry p (invertBit z j₀)) (entry p (invertBit z i₀))
        (entry p (invertBit (invertBit z i₀) j₀)) ∂unifBool I) = 1 := by
  rw [integral_unifBool]
  let inv (k : I) : Equiv.Perm (I → Bool) := {
    toFun := fun z => invertBit z k
    invFun := fun z => invertBit z k
    left_inv := fun z => by funext v; by_cases h : v = k <;> simp [invertBit, h]
    right_inv := fun z => by funext v; by_cases h : v = k <;> simp [invertBit, h]
  }
  have hsum_eq : ∀ g : Equiv.Perm (I → Bool), (∑ z : I → Bool, p (g z)) = 1 := fun g => by
    rw [Equiv.sum_comp g p, hsum]
  have hsum4 : (∑ z : I → Bool,
      FinalLayer.mass (entry p z) (entry p (invertBit z j₀)) (entry p (invertBit z i₀))
        (entry p (invertBit (invertBit z i₀) j₀))) = (2 : ℝ) ^ Fintype.card I := by
    unfold FinalLayer.mass entry
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have h1 : ∑ z : I → Bool, p z = 1 := hsum
    have h2 : ∑ z : I → Bool, p (invertBit z j₀) = 1 := hsum_eq (inv j₀)
    have h3 : ∑ z : I → Bool, p (invertBit z i₀) = 1 := hsum_eq (inv i₀)
    have h4 : ∑ z : I → Bool, p (invertBit (invertBit z i₀) j₀) = 1 := hsum_eq ((inv i₀).trans (inv j₀))
    rw [h1, h2, h3, h4]; ring
  rw [hsum4]
  have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp [hpos]

private lemma cellEntries_mass_abs_le {I : Type} [DecidableEq I] [Fintype I]
    (p : (I → Bool) → ℝ) (hnn : ∀ y, 0 ≤ p y) (hle1 : ∀ y, p y ≤ 1) (i₀ j₀ : I) (z : I → Bool) :
    |FinalLayer.mass (entry p z) (entry p (invertBit z j₀)) (entry p (invertBit z i₀))
      (entry p (invertBit (invertBit z i₀) j₀))| ≤ (2 : ℝ) ^ Fintype.card I := by
  unfold FinalLayer.mass entry
  set c : ℝ := (2 : ℝ) ^ Fintype.card I
  have hc : 0 ≤ c := by positivity
  have h0 : 0 ≤ c * p z / 4 + c * p (invertBit z j₀) / 4 + c * p (invertBit z i₀) / 4 +
      c * p (invertBit (invertBit z i₀) j₀) / 4 := by
    have := hnn z; have := hnn (invertBit z j₀); have := hnn (invertBit z i₀)
    have := hnn (invertBit (invertBit z i₀) j₀); positivity
  rw [abs_of_nonneg h0]
  have h1 := hle1 z; have h2 := hle1 (invertBit z j₀)
  have h3 := hle1 (invertBit z i₀); have h4 := hle1 (invertBit (invertBit z i₀) j₀)
  calc c * p z / 4 + c * p (invertBit z j₀) / 4 + c * p (invertBit z i₀) / 4 +
        c * p (invertBit (invertBit z i₀) j₀) / 4
      ≤ c * 1 / 4 + c * 1 / 4 + c * 1 / 4 + c * 1 / 4 := by gcongr
    _ = c := by ring

theorem flipMeasure_cellEntries_mass_eq_one (L d : ℕ) (M_sites : Finset (Site L))
    (i₀ j₀ : {x : Site L // x ∈ M_sites}) :
    Integrable (cellEntries (fun u => marginal σ L d M_sites u.1) Prod.snd i₀ j₀ FinalLayer.mass)
      (flipMeasure σ L d M_sites) ∧
    (∫ u, cellEntries (fun u => marginal σ L d M_sites u.1) Prod.snd i₀ j₀ FinalLayer.mass u
      ∂flipMeasure σ L d M_sites) = 1 := by
  have hmeas : Measurable (cellEntries (fun u => marginal σ L d M_sites u.1) Prod.snd i₀ j₀ FinalLayer.mass) := by
    refine measurable_prod_finite_right fun z => ?_
    unfold cellEntries FinalLayer.mass entry
    have hc : ∀ y, Continuous (fun U => (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} *
        marginal σ L d M_sites U y / 4) := fun y =>
      (continuous_const.mul (continuous_marginal σ L d M_sites y)).div_const 4
    exact (((hc z).add (hc (invertBit z j₀))).add (hc (invertBit z i₀))).add
      (hc (invertBit (invertBit z i₀) j₀)) |>.measurable
  have hbd : ∀ u, |cellEntries (fun u => marginal σ L d M_sites u.1) Prod.snd i₀ j₀ FinalLayer.mass u| ≤
      (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ M_sites} := fun ⟨U, z⟩ =>
    cellEntries_mass_abs_le (marginal σ L d M_sites U) (marginal_nonneg σ L d M_sites U)
      (fun y => by
        rw [← marginal_sum σ L d M_sites U]
        exact single_le_sum (fun y' _ => marginal_nonneg σ L d M_sites U y') (mem_univ y))
      i₀ j₀ z
  have hint : Integrable (cellEntries (fun u => marginal σ L d M_sites u.1) Prod.snd i₀ j₀ FinalLayer.mass)
      (flipMeasure σ L d M_sites) :=
    integrable_of_bounded_measurable hmeas hbd
  refine ⟨hint, ?_⟩
  rw [flipMeasure, integral_prod _ hint]
  have hinner : ∀ U, (∫ z, cellEntries (fun u => marginal σ L d M_sites u.1) Prod.snd i₀ j₀ FinalLayer.mass (U, z)
      ∂unifBool {x : Site L // x ∈ M_sites}) = 1 := fun U =>
    unifBool_cellEntries_mass_eq_one (marginal σ L d M_sites U) (marginal_sum σ L d M_sites U) i₀ j₀
  simp_rw [hinner]
  simp

/-- The original periodic ordering, as a special case. -/
def standardOrder (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt t (by decide)⟩

theorem flipMeasure_standard (L d : ℕ) (M : Finset (Site L)) :
    flipMeasure standardOrder L d M = circuitFlipMeasure L d M := rfl

theorem table_standard (L d : ℕ) (M : Finset (Site L)) :
    table standardOrder L d M = circuitSignedWalsh L d M := rfl

end
end Paper.ShellCut
