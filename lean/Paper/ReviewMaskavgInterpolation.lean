import Paper.ReviewMaskavgLipschitz
import Paper.BlochRateBasis
import FinalLayer.Born

/-!
# S4. Four-direction interpolation of separately affine functions
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

open Paper.Circuit Paper.HaarMeasure Paper.SphereAxis
abbrev AxisPoint := Gate Qubit
abbrev Frame (m : ℕ) := Cube m AxisPoint
abbrev Index4 (m : ℕ) := Fin m → Fin 4
variable {m : ℕ} {g h : Frame m → ℝ}

def node : Fin 4 → Fin 3 → ℝ :=
  ![![1,0,0],![-1,0,0],![0,1,0],![0,0,1]]

def coefficient (v : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(1+v 0-v 1-v 2)/2,(1-v 0-v 1-v 2)/2,v 1,v 2]

theorem vec2 (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

theorem nodes_available (i : Fin 4) : ∃ U : AxisPoint, dirU2 U = node i := by
  apply BlochRate.exists_basis
  fin_cases i <;> norm_num [ChannelsConcrete.normSq3,node,Fin.sum_univ_three,vec2]

def basisAt (i : Fin 4) := (nodes_available i).choose

theorem basisAt_dir (i : Fin 4) : dirU2 (basisAt i) = node i :=
  (nodes_available i).choose_spec

theorem coeff_one (v : Fin 3 → ℝ) : ∑ i, coefficient v i = 1 := by
  simp [Fin.sum_univ_four,coefficient]
  ring

theorem expand_slice (v b : Fin 3 → ℝ) (a : ℝ) :
    a + dot3 b v = ∑ i, coefficient v i * (a + dot3 b (node i)) := by
  simp [Fin.sum_univ_four,dot3,Fin.sum_univ_three,coefficient,node]
  ring

theorem interpolate_axis (hg : AffineAxes concreteAxisLaw g) (i : Fin m) (x : Frame m) :
    g x = ∑ d, coefficient (dirU2 (x i)) d * g (Function.update x i (basisAt d)) := by
  obtain ⟨a,b,h⟩ := hg.affine i x
  have hx := h (x i)
  rw [Function.update_eq_self] at hx
  rw [hx,expand_slice]
  refine sum_congr rfl fun j _ => ?_
  rw [h]
  simp only [show concreteAxisLaw.dir = dirU2 from rfl,basisAt_dir]

def frameOf (s : Index4 m) : Frame m := fun i => basisAt (s i)

theorem interpolation_unique (hg : AffineAxes concreteAxisLaw g)
    (hh : AffineAxes concreteAxisLaw h) (he : ∀ s, g (frameOf s) = h (frameOf s)) : g = h := by
  have H (R : Finset (Fin m)) : ∀ x : Frame m,
      (∀ i ∉ R, ∃ k, x i = basisAt k) → g x = h x := by
    induction R using Finset.induction with
    | empty =>
      intro x hx
      choose s hs using fun i => hx i (by simp)
      rw [show x = frameOf s from funext hs]
      exact he s
    | @insert i R hi ih =>
      intro x hx
      rw [interpolate_axis hg i x,interpolate_axis hh i x]
      refine sum_congr rfl fun k _ => congrArg (_ * ·) (ih _ ?_)
      intro j hj
      by_cases hij : j = i
      · subst j
        exact ⟨k,Function.update_self _ _ _⟩
      rw [Function.update_of_ne hij]
      exact hx j (by simp [hij,hj])
  funext x
  exact H univ x (by simp)

theorem coefficient_node (i k : Fin 4) :
    coefficient (node i) k = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [node,coefficient,vec2]

def intercept : Fin 4 → ℝ := ![1/2,1/2,0,0]

def slope : Fin 4 → Fin 3 → ℝ :=
  ![![1/2,-1/2,-1/2],![-1/2,-1/2,-1/2],![0,1,0],![0,0,1]]

theorem coefficient_eq (v : Fin 3 → ℝ) (i : Fin 4) :
    coefficient v i = intercept i + dot3 (slope i) v := by
  fin_cases i <;> simp [coefficient,dot3,intercept,slope,Fin.sum_univ_three,vec2] <;> ring

def extension (c : Index4 m → ℝ) (x : Frame m) :=
  ∑ s, c s * ∏ i, coefficient (dirU2 (x i)) (s i)

theorem extension_affine (c : Index4 m → ℝ) :
    AffineAxes concreteAxisLaw (extension c) := by
  unfold extension
  simp only [coefficient_eq]
  exact response_affine (A := concreteAxisLaw) measurable_dirU2 c (fun s i => intercept (s i)) (fun s i => slope (s i))

theorem extension_values (c : Index4 m → ℝ) (z : Index4 m) :
    extension c (frameOf z) = c z := by
  simp only [extension,frameOf,basisAt_dir,coefficient_node]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp
  · intro s _ hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi)),mul_zero]

theorem interpolate (hg : AffineAxes concreteAxisLaw g) :
    g = extension (fun s => g (frameOf s)) :=
  interpolation_unique hg (extension_affine _) fun s => (extension_values (fun s => g (frameOf s)) s).symm

theorem affine_continuous (hg : AffineAxes concreteAxisLaw g) : Continuous g := by
  rw [interpolate hg]
  unfold extension
  apply continuous_finset_sum
  intro s _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro i _
  simp only [coefficient_eq,dot3]
  exact continuous_const.add (continuous_finset_sum _ fun k _ => continuous_const.mul
    ((continuous_apply k).comp (continuous_dirU2.comp (continuous_apply i))))

end
end Paper.ReviewMaskavg
