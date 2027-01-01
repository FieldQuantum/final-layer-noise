import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Path
import Mathlib.Topology.Order.IntermediateValue

/-!
# SM 1366. An open partition of the complement of a plane loop

A pair a, b of points away from a closed curve z is compared by asking
whether (z-a)/(z-b) admits a continuous square root that closes up.
Nearby points are compatible because their quotient stays in the open
unit ball about 1. Compatibility is locally constant on the complement.
The next file uses one transverse crossing to distinguish two classes.
-/

set_option autoImplicit false
namespace Paper.RouteDual.Sides
open Filter Topology unitInterval
noncomputable section

def Compatible (z : I → ℂ) (a b : ℂ) : Prop :=
  ∃ g : I → ℂ, Continuous g ∧ g 0 = g 1 ∧ ∀ t, (g t)^2 * (z t-b) = z t-a

variable {z : I → ℂ} {a b c : ℂ}

theorem Compatible.refl (z : I → ℂ) (a : ℂ) : Compatible z a a :=
  ⟨fun _ => 1,continuous_const,rfl,fun _ => by simp⟩

theorem Compatible.trans (h : Compatible z a b) (h' : Compatible z b c) :
    Compatible z a c := by
  obtain ⟨f,hf,he,ha⟩ := h
  obtain ⟨g,hg,he',hb⟩ := h'
  exact ⟨fun t => f t * g t,hf.mul hg,by simp only [he,he'],fun t => by
    rw [mul_pow,mul_assoc,hb,ha]⟩

theorem Compatible.symm (h : Compatible z a b) (ha : ∀ t, z t ≠ a) :
    Compatible z b a := by
  obtain ⟨f,hf,he,h⟩ := h
  have hn (t : I) : f t ≠ 0 := by
    intro hz
    exact sub_ne_zero.mpr (ha t) (by rw [← h t,hz]; simp)
  refine ⟨fun t => (f t)⁻¹,hf.inv₀ hn,by simp only [he],?_⟩
  intro t
  rw [← h t,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (hn t))]

/-- Positive distance from a fixed point to the compact drawing gives
a single branch of square roots for all sufficiently close points. -/
theorem nearby (hz : Continuous z) (hloop : z 0 = z 1) (hb : ∀ t, z t ≠ b) :
    ∀ᶠ c in 𝓝 b, (∀ t, z t ≠ c) ∧ Compatible z c b := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (show Continuous (fun t => ‖z t-b‖) from (hz.sub continuous_const).norm).continuousOn
  have hpos (t : I) : 0 < ‖z t-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hb t))
  refine Metric.eventually_nhds_iff.mpr ⟨_,hpos u,?_⟩
  intro c hc
  have hdist (t : I) : ‖b-c‖ < ‖z t-b‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact lt_of_lt_of_le hc (hu (Set.mem_univ t))
  have hn (t : I) : z t ≠ c := by
    intro he
    have hh := hdist t
    rw [he,norm_sub_rev] at hh
    exact (lt_irrefl _ hh)
  let f := fun t => 1 + (b-c) / (z t-b)
  have hf : Continuous f :=
    continuous_const.add (continuous_const.div (hz.sub continuous_const)
      (fun t => sub_ne_zero.mpr (hb t)))
  have hmem (t : I) : f t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div,div_lt_one (hpos t)]
    exact hdist t
  refine ⟨hn,fun t => Complex.exp (Complex.log (f t)/2),
    ((hf.clog hmem).div_const 2).cexp,by simp only [f,hloop],?_⟩
  intro t
  rw [pow_two,← Complex.exp_add,add_halves,Complex.exp_log (Complex.slitPlane_ne_zero (hmem t))]
  dsimp only [f]
  rw [add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr (hb t))]
  ring

theorem locally_constant (hz : Continuous z) (hloop : z 0 = z 1) (a : ℂ)
    (hb : ∀ t, z t ≠ b) :
    ∀ᶠ c in 𝓝 b, (∀ t, z t ≠ c) ∧ (Compatible z a c ↔ Compatible z a b) := by
  filter_upwards [nearby hz hloop hb] with c hc
  exact ⟨hc.1,fun h => h.trans hc.2,fun h => h.trans (hc.2.symm hc.1)⟩

/-- Two incompatible points are separated by disjoint open subsets
whose union is the whole complement. This does not require a general
Jordan curve theorem or an injective parametrization. -/
theorem open_partition (hz : Continuous z) (hloop : z 0 = z 1)
    (ha : ∀ t, z t ≠ a) (hb : ∀ t, z t ≠ b) (h : ¬Compatible z a b) :
    ∃ U W : Set ℂ, IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧ a ∈ U ∧ b ∈ W ∧
      U ∪ W = (Set.range z)ᶜ := by
  let U : Set ℂ := {c | (∀ t, z t ≠ c) ∧ Compatible z a c}
  let W : Set ℂ := {c | (∀ t, z t ≠ c) ∧ ¬Compatible z a c}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro c hc
    filter_upwards [locally_constant hz hloop a hc.1] with x hx
    exact ⟨hx.1,hx.2.mpr hc.2⟩
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro c hc
    filter_upwards [locally_constant hz hloop a hc.1] with x hx
    exact ⟨hx.1,mt hx.2.mp hc.2⟩
  refine ⟨U,W,hu,hw,Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2),
    ⟨ha,Compatible.refl _ _⟩,⟨hb,h⟩,?_⟩
  ext c
  simp only [U,W,Set.mem_union,Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_range,
    not_exists,← and_or_left,or_not,and_true]

end
end Paper.RouteDual.Sides
