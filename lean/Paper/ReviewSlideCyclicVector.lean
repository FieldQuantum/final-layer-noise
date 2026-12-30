import Paper.ReviewSlideCyclicBranch

/-!
# The conditional vector and the exact retained gate law
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

namespace Projector
open Paper.ReviewSlide.Cut (weight joint normalized weight_born joint_born)

variable {V : Type} [DecidableEq V] [Fintype V]

theorem normalized_norm (ψ : State V) (hp : 0 < normSqState ψ) :
    normSqState (normalized ψ) = 1 := by
  simp only [normSqState,normalized,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow]
  unfold normSqState at hp
  rw [←mul_sum,Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

theorem weight_scale (R : Finset V) (z : ↥R → Bool) (ψ : State V) {w : ℝ} (hw : 0 ≤ w) :
    weight R z (fun x => (Real.sqrt w : ℂ)⁻¹ * ψ x) = weight R z ψ / w := by
  simp only [weight_born,bornProb,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,
    Real.sq_sqrt hw,←mul_sum,div_eq_inv_mul]

theorem walsh_weight (R : Finset V) (ψ : State V) (S : Finset ↥R) :
    walsh (fun z => weight R z ψ) S =
      (innerState ψ (applyZ (S.image Subtype.val) ψ)).re := by
  rw [← walsh_bornProb_eq_expectZ]
  unfold walsh
  simp_rw [weight_born,sum_filter,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (fun v : ↥R => x v.val) (mem_univ _)]
  · simp only [↓reduceIte,character,implies_true]
    rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
  · intro z _ hz
    rw [if_neg (fun h => hz (funext h).symm),zero_mul]

variable (P : ShellCut.Cut σ L d)

def run (G : ↥P.retained → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
  applyGateList (P.indices.attach.map fun k =>
    let e := (edges σ L d).get k.1
    (e.1, e.2, G ⟨k.1, P.index_mem.mp k.2⟩)) ψ

def restrict (W : Table σ L d) (k : ↥P.retained) := W k.1

def extend (G : ↥P.retained → Gate EdgeSpace) (k : Index σ L d) :=
  if h : k ∈ P.retained then G ⟨k,h⟩ else 1

theorem extend_continuous : Continuous (extend P) := by
  apply continuous_pi
  intro k
  by_cases hk : k ∈ P.retained
  · simp only [extend,dif_pos hk]; exact continuous_apply _
  · simp only [extend,dif_neg hk]; exact continuous_const

theorem left_inverse (G : ↥P.retained → Gate EdgeSpace) : restrict P (extend P G) = G := by
  funext k
  simp [restrict,extend,k.2]

theorem run_restrict (W : Table σ L d) (ψ : State (Site L)) :
    run P (restrict P W) ψ = applyGateList (gates P.indices W) ψ := by
  refine congrArg (fun l => applyGateList l ψ) ?_
  refine List.ext_getElem (by simp [gates]) fun i hi1 hi2 => ?_
  simp only [gates,List.getElem_map,List.getElem_attach]
  rfl

theorem retained_draws : MeasurePreserving (restrict P)
    (circuitHaar (Index σ L d)) (circuitHaar ↥P.retained) := by
  have h := (mp_fst_prob _ _).comp
    (measurePreserving_circuitHaar_partition (fun k => k ∈ P.retained))
  convert h using 1
  exact congrArg (@circuitHaar ↥P.retained) (Subsingleton.elim _ _)

variable (E : Finset (Site L)) (e : ↥E → Bool) (U : Table σ L d)

def vector := normalized (projectState E e (before P E U))

theorem vector_norm (hp : 0 < weight E e (before P E U)) : normSqState (vector P E e U) = 1 :=
  normalized_norm _ hp

theorem branch_weight (he : Disjoint E P.region) (hp : 0 < weight E e (before P E U))
    (W : Table σ L d) (R : Finset (Site L)) (z : ↥R → Bool) :
    branch P E R e U W z =
      weight R z (run P (restrict P W) (vector P E e U)) := by
  have hg : ∀ g ∈ gates P.indices W, g.1 ∉ E ∧ g.2.1 ∉ E := by
    intro g h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hh := P.endpoints k (P.index_mem.mp hk)
    exact ⟨disjoint_right.mp he (mem_filter.mp hh.1).1,
      disjoint_right.mp he (mem_filter.mp hh.2).1⟩
  rw [branch,after,joint_born,←applyGateList_projectState_comm _ hg,
    run_restrict,vector]
  unfold normalized
  unfold weight at hp
  rw [applyGateList_smul,weight_scale _ _ _ hp.le]
  rfl

theorem branch_z (he : Disjoint E P.region) (hp : 0 < weight E e (before P E U))
    (W : Table σ L d) (R : Finset (Site L)) (S : Finset ↥R) :
    let φ := run P (restrict P W) (vector P E e U)
    walsh (branch P E R e U W) S = (innerState φ (applyZ (S.image Subtype.val) φ)).re := by
  rw [funext (branch_weight P E e U he hp W R)]
  exact walsh_weight _ _ _

end Projector

end
end Paper.ReviewSlideCyclic
