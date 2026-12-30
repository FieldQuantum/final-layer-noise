import Paper.EmpiricalPatch

/-!
# SM S9. Separate retained marginals for arbitrary patch masks

The coordinates of each patch are partitioned into retained and missing
ones. A sum over all completions of all patches equals the product of the
retained marginal laws computed from the individual circuit states.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.MainTheorems
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X]

def join (T : Finset X) (z : ↥T → Bool) (u : ↥(Tᶜ) → Bool) : X → Bool :=
  fun i => if h : i ∈ T then z ⟨i,h⟩ else u ⟨i,mem_compl.mpr h⟩

def joinEquiv (T : Finset X) :
    ((↥T → Bool) × (↥(Tᶜ) → Bool)) ≃ (X → Bool) where
  toFun a := join T a.1 a.2
  invFun x := (Sampler.restrict T x,Sampler.restrict Tᶜ x)
  left_inv a := by
    apply Prod.ext
    · funext i
      simp [join,Sampler.restrict,i.property]
    · funext i
      simp [join,Sampler.restrict,mem_compl.mp i.property]
  right_inv x := by
    funext i
    by_cases hi : i ∈ T <;> simp [join,Sampler.restrict,hi]

theorem join_agree (T : Finset X) (z a : ↥T → Bool) (u : ↥(Tᶜ) → Bool) :
    agreeOn T (pad T z) (joinEquiv T (a,u)) ↔ a = z := by
  rw [agreeOn_pad_iff Subset.rfl,funext_iff]
  apply forall_congr'
  intro i
  simp [joinEquiv,join,i.property]

theorem marginal_completions (P : (X → Bool) → ℝ) (T : Finset X) (z : ↥T → Bool) :
    marginalDist P T z = ∑ u, P (join T z u) := by
  rw [marginalDist,marginalOn,sum_filter,← Equiv.sum_comp (joinEquiv T),
    Fintype.sum_prod_type,sum_eq_single z]
  · refine sum_congr rfl fun u _ => ?_
    rw [if_pos ((join_agree T z z u).mpr rfl)]
    rfl
  · intro a _ ha
    exact sum_eq_zero fun u _ => if_neg (mt (join_agree T z a u).mp ha)
  · exact fun h => (h (mem_univ _)).elim

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]

def exactLaw (gs : List (Instruction V)) (T : ∀ r, Finset (V r))
    (z : ∀ r, ↥(T r) → Bool) : ℝ :=
  ∏ r, marginalDist (bornProb (patchState gs r)) (T r) (z r)

theorem exact_nonneg (gs : List (Instruction V)) (T : ∀ r, Finset (V r))
    (z : ∀ r, ↥(T r) → Bool) : 0 ≤ exactLaw gs T z :=
  prod_nonneg fun _ _ => sampler_marginalDist_nonneg (bornProb_nonneg _) _ _

theorem exact_sum (gs : List (Instruction V)) (T : ∀ r, Finset (V r)) :
    ∑ z, exactLaw gs T z = 1 :=
  patch_normalized (fun r => marginalDist (bornProb (patchState gs r)) (T r))
    (fun r => sampler_marginalDist_sum_one (patch_sum gs r) _)

theorem exact_formula (gs : List (Instruction V)) (T : ∀ r, Finset (V r))
    (z : ∀ r, ↥(T r) → Bool) :
    exactLaw gs T z =
      ∏ r, ∑ u, ‖patchState gs r (configBoolEquiv _ (join (T r) (z r) u))‖ ^ 2 := by
  simp only [exactLaw,marginal_completions,bornProb]

theorem exact_full (gs : List (Instruction V)) (T : ∀ r, Finset (V r))
    (z : ∀ r, ↥(T r) → Bool) :
    (∑ u : ∀ r, ↥((T r)ᶜ) → Bool,
      bornProb (gs.foldl together (ketZero (Σ r, V r)))
        (fun v => join (T v.1) (z v.1) (u v.1) v.2)) = exactLaw gs T z := by
  simp only [born_product,exactLaw,marginal_completions]
  exact (Fintype.prod_sum (fun r y =>
    bornProb (patchState gs r) (join (T r) (z r) y))).symm

end
end Paper.Empirical.Patch
