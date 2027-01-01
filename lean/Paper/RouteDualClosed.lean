import Paper.RouteDualComponents
import Mathlib.Topology.Order.DenselyOrdered

/-!
# SM 1364. Closures of the square, triangle and exterior faces

Every non-strict boundary inequality can be approached by points
satisfying the strict ones. In a bounded region use a straight path
from the face center. In the exterior it suffices to approach through
one of the four open half-planes.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {p a : Point} {z w : Plane} {f : Face}
  {t u d : ℝ} {i j : ℕ} {tag : Option Point}

def box (p : Point) (z : Plane) : Prop :=
  (p.1 ≤ z.1 ∧ z.1 ≤ p.1+1) ∧ (p.2 ≤ z.2 ∧ z.2 ≤ p.2+1)

def solid (n : ℕ) : Face → Set Plane
  | none => {z | z.1 ≤ 0 ∨ z.2 ≤ 0 ∨ (n:ℝ)-1 ≤ z.1 ∨ (n:ℝ)-1 ≤ z.2}
  | some (p,none) => {z | box p z}
  | some (p,some a) => {z | box p z ∧ radius p a z ≤ 1}

private theorem box_closed (p : Point) : IsClosed {z : Plane | box p z} :=
  ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

theorem solid_closed (n : ℕ) (f : Face) : IsClosed (solid n f) := by
  obtain _|⟨p,_|a⟩ := f
  · exact (isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_snd continuous_const).union
        ((isClosed_le continuous_const continuous_fst).union
          (isClosed_le continuous_const continuous_snd)))
  · exact box_closed p
  exact (box_closed p).inter (isClosed_le (radius_continuous p a) continuous_const)

theorem region_subset_solid (n : ℕ) (f : Face) : region n f ⊆ solid n f := by
  have h (p : Point) (w : Plane) (hw : Interior p w) : box p w :=
    ⟨⟨hw.1.1.le,hw.1.2.le⟩,hw.2.1.le,hw.2.2.le⟩
  obtain _|⟨p,_|a⟩ := f
  · rintro z (hz|hz|hz|hz)
    · exact .inl hz.le
    · exact .inr (.inl hz.le)
    · exact .inr (.inr (.inl hz.le))
    · exact .inr (.inr (.inr hz.le))
  · exact h p
  exact fun _ hz => ⟨h p _ hz.1,hz.2.le⟩

theorem closure_by_path {U : Set Plane} (γ : Path w z)
    (h : ∀ s : I, s.val < 1 → γ s ∈ U) : z ∈ closure U := by
  let D := Set.Iio (1:I)
  have h₁ : (1:I) ∈ closure D := by
    rw [closure_Iio' (show D.Nonempty from ⟨0,show (0:ℝ) < 1 by norm_num⟩)]
    exact (le_rfl : (1:I) ≤ 1)
  have hsub : γ '' D ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  have ht := closure_mono hsub (mem_closure_image γ.continuous.continuousAt h₁)
  rwa [γ.target] at ht

private theorem below {s : I} (hs : s.val < 1) (ht : t < d) (hu : u ≤ d) :
    blend s t u < d := by
  unfold blend
  nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht),
    mul_nonneg s.2.1 (sub_nonneg.mpr hu)]

private theorem above {s : I} (hs : s.val < 1) (ht : d < t) (hu : d ≤ u) :
    d < blend s t u := by
  unfold blend
  nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht),
    mul_nonneg s.2.1 (sub_nonneg.mpr hu)]

private theorem closure_exterior (h : z ∈ solid n none) : z ∈ closure (region n none) := by
  rcases h with h|h|h|h
  · exact closure_by_path (line (-1,0) z) fun _ hs =>
      .inl (below hs (show (-1:ℝ) < 0 by norm_num) h)
  · exact closure_by_path (line (0,-1) z) fun _ hs =>
      .inr (.inl (below hs (show (-1:ℝ) < 0 by norm_num) h))
  · exact closure_by_path (line ((n:ℝ),0) z) fun _ hs =>
      .inr (.inr (.inl (above hs (show (n:ℝ)-1 < n by linarith) h)))
  · exact closure_by_path (line (0,(n:ℝ)) z) fun _ hs =>
      .inr (.inr (.inr (above hs (show (n:ℝ)-1 < n by linarith) h)))

theorem bounded_line (hw : w ∈ region n (some (p,tag))) (hz : z ∈ solid n (some (p,tag)))
    (s : I) (hs : s.val < 1) : line w z s ∈ region n (some (p,tag)) := by
  have h (h₁ : Interior p w) (h₂ : box p z) : Interior p (line w z s) :=
    ⟨blend_inner s.2.1 hs h₁.1 h₂.1,blend_inner s.2.1 hs h₁.2 h₂.2⟩
  cases tag with
  | none => exact h hw hz
  | some a =>
    refine ⟨h hw.1 hz.1,?_⟩
    rw [radius_line]
    exact below hs hw.2 hz.2

theorem closure_region (hf : valid n V f) : closure (region n f) = solid n f := by
  refine Set.Subset.antisymm (closure_minimal (region_subset_solid n f) (solid_closed n f)) ?_
  intro z hz
  obtain _|⟨p,tag⟩ := f
  · exact closure_exterior hz
  exact closure_by_path (line _ z) (bounded_line (center_mem hf) hz)

theorem solid_line (hz : z ∈ solid n (some (p,tag))) (hw : w ∈ solid n (some (p,tag)))
    (s : I) : line z w s ∈ solid n (some (p,tag)) := by
  have h (h₁ : box p z) (h₂ : box p w) : box p (line z w s) :=
    ⟨blend_bounds s.2.1 s.2.2 h₁.1 h₂.1,blend_bounds s.2.1 s.2.2 h₁.2 h₂.2⟩
  cases tag with
  | none => exact h hz hw
  | some a =>
    refine ⟨h hz.1 hw.1,?_⟩
    rw [radius_line]
    exact (blend_bounds s.2.1 s.2.2 ⟨min_le_left _ _,hz.2⟩ ⟨min_le_right _ _,hw.2⟩).2

end
end Paper.RouteDual
