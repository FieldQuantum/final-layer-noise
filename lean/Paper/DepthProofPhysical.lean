import Paper.DepthProofGenerated
import Paper.DepthProofReverse
import Paper.DepthGeometryHistory
import Paper.DepthGeometryWires
import Paper.ContourPressurePhysical

/-!
# The split estimate for a physical circuit

All quantities refer to the same list of retained gates. The output-side
forward sequence is the reverse of the backward prefix ending at the split.
The input-side backward sequence starts there with the opposite clock.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Paper.DepthGeometry Paper.ShellCut
open Paper.DepthNumbers Finset Real
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {d L ℓ n q k τ : ℕ} {V : Box} {I : Finset Incidence}
  {U R : Labels}

/-- Rephasing a cyclic order preserves the admissible four-layer windows. -/
def clock (σ : ℕ → Fin 4) (k t : ℕ) : Fin 4 := σ (k+t)

theorem cyclic_clock (hσ : Cyclic σ) (k : ℕ) : Cyclic (clock σ k) := by
  intro t
  obtain ⟨perm,hperm⟩ := hσ (k+t)
  exact ⟨perm, fun i => by simpa [clock, Nat.add_assoc] using hperm i⟩

theorem cut_layer (hV : V.sites ⊆ grid L) (σ : ℕ → Fin 4) (d : ℕ)
    (I : Finset Incidence) (t : ℕ) :
    IsLayer (active V I (remaining σ d (t+1))) (σ t) (layers σ L d V I t) := by
  refine ⟨layers_nodup _ _ _ _ _ _, ?_⟩
  ext ⟨p,q⟩
  rw [List.mem_toFinset, mem_layers_iff hV, mem_bonds]

def slice (σ : ℕ → Fin 4) (d : ℕ) (V : Box) (I : Finset Incidence)
    (q i : ℕ) : Labels := active V I (remaining σ d (q+i+1))

theorem slice_front (hV : V.sites ⊆ grid L) (ht : q + (n+2) = d)
    (σ : ℕ → Fin 4) (I : Finset Incidence) :
    Front (clock σ q) (slice σ d V I q) (offset (layers σ L d V I) q) n := by
  refine ⟨?_, fun i _ => cut_layer hV σ d I (q+i)⟩
  intro i j hij hj
  apply active_mono
  intro b
  rw [remaining_add σ (show q+i+1 ≤ q+j+1 by omega) (by omega), Pi.add_apply]
  exact Nat.le_add_left _ _

theorem slice_last (ht : q + (n+2) = d) :
    slice σ d V I q (n+1) = V.sites := by
  rw [slice, show q+(n+1)+1 = d by omega, remaining_end, active_zero]

theorem slice_fresh (ht : q + (n+2) = d) (i : ℕ) (hi : i ≤ n) :
    fresh σ d V I (n-i) =
      ((slice σ d V I q (i+1) \ slice σ d V I q i).card : ℝ) := by
  rw [fresh, show d-(n-i)-1 = q+i+1 by omega, show d-(n-i) = q+(i+1)+1 by omega]
  rfl

theorem through_cut (ht : q + k = d) :
    through (reverseLayers σ L d V I) k =
      (through (offset (layers σ L d V I) q) k).reverse := by
  rw [through,through,List.reverse_flatMap]
  have he : (List.range k).reverse = (List.range k).map (fun t => k-1-t) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  rw [he,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have hil := List.mem_range.mp hi
  simp only [reverseLayers, offset, Function.comp_apply, show d-1-i = q+(k-1-i) by omega]


/-- The reversed suffix is exactly a cyclic sweep containing the core. -/
theorem core_sweep (hσ : Cyclic σ) (hV : V.sites ⊆ grid L)
    (hR : ∀ t, R ⊆ active V I (remaining σ d t)) (ht : q+k=d) (hk : 0 < k) :
    CoreSweep V.sites R (clock (CycleCircuit.reverseAt σ d) (k-1))
      (offset (reverseLayers σ L d V I) k) q := by
  intro i hi
  refine ⟨_,hR (d-1-(k+i)+1),active_subset _ _ _,?_⟩
  rw [clock,show k-1+(i+1)=k+i by omega,CycleCircuit.reverseAt_eq hσ (by omega)]
  exact (cut_layer hV σ d I _).reverse

theorem split_terminal (ht : q+(n+2)=d) (hU : U ⊆ V.sites)
    (hf : Front (clock σ q) (slice σ d V I q) (offset (layers σ L d V I) q) n) :
    splitZ V.sites U (reverseLayers σ L d V I) (n+2) ≤
      weighted (clock σ q) (slice σ d V I q) (offset (layers σ L d V I) q) n *
        exp (364/1000 * fresh σ d V I 0) := by
  have hlast : U ⊆ slice σ d V I q (n+1) := by rwa [slice_last ht]
  have hg := slice_fresh (σ := σ) (V := V) (I := I) ht n le_rfl
  rw [Nat.sub_self] at hg
  have hz := hf.terminal hlast
  rw [← hg, slice_last ht] at hz
  rw [splitZ, through_cut ht]
  exact hz


/-- A single upper bound for every prefix up to the chosen split, including
all released wires and the last unweighted output layer. -/
theorem split_physical (hσ : Cyclic σ) (hd : 550 ≤ d) (hτ : Admissible τ)
    (hV : V.sites ⊆ grid L) (hU : U ⊆ V.sites)
    (hℓ : 1320 * scale d ≤ ℓ)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3)
    (hsize : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000 * (scale d)^2)
    (hp : ∀ t, ContourPressure.SlicePressure (active V I (remaining σ d (t+1))) (σ t)
      (scale d) I.card ℓ) :
    splitZ V.sites U (reverseLayers σ L d V I) (outputLayers d τ) *
      exp ((3/1000 + 5/100)*(I.card:ℝ)*ℓ) ≤
      exp ((baseline τ:ℝ) + (wire τ:ℝ) * √(scale d) * I.card * ℓ) := by
  obtain ⟨hq,_,hn,_⟩ := split_valid hd hτ
  have ht : inputLayers d τ + (interpLayers d τ + 2) = d := hn ▸ hq
  have hf := slice_front hV ht σ I
  have hw := wire_budget hσ (by omega : interpLayers d τ < d) hwidth V
  have hrec := hf.recurrence (cyclic_clock hσ _) (scale_ge hd) (Nat.cast_nonneg ℓ)
    (Nat.cast_nonneg I.card) (ContourPressure.active_area hsize)
    (fun i _ => hp (inputLayers d τ + i)) τ hw.nonneg (slice_fresh ht)
  apply split_mass hd hτ (Nat.cast_nonneg I.card) hℓ hrec hw
  rw [← hn]
  exact split_terminal ht hU hf


/-- The one-record estimate for a concrete incidence cut. The geometric
obligations are stated for its own coefficients and positive histories. -/
theorem price_physical {A J : Labels} {h F : ℝ} {allowed : Labels → Prop}
    (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hV : V.sites ⊆ grid L) (hA : A ⊆ V.sites)
    (hℓ : 1320 * scale d ≤ ℓ) (h₀ : 0 ≤ h) (hh : h ≤ 6000)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3)
    (hsize : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000 * (scale d)^2)
    (p : Passes (scale d) ℓ I.card F τ) (hJ : J.card ≤ 4*I.card)
    (hR : ∀ t, R ⊆ active V I (remaining σ d t))
    (hp : ∀ t, ContourPressure.SlicePressure (active V I (remaining σ d (t+1))) (σ t)
      (scale d) I.card ℓ)
    (hper : Periods V.sites R A J (reverseLayers σ L d V I) d (outputLayers d τ)
      (inputLayers d τ) allowed (demand I.card F h)) :
    (2:ℝ)^J.card * mass d V.sites A J (backward σ L d V I) allowed ≤
      exp (scale d * (2100 - 15*h) - 5/100 * (I.card:ℝ) * ℓ) := by
  have hτ := p.admissible
  obtain ⟨ht,hq,hn,_⟩ := split_valid hd hτ
  have hz := split_physical hσ hd hτ hV (show A \ J ⊆ V.sites from
    sdiff_subset.trans hA) hℓ hwidth hsize hp
  have hs := core_sweep hσ hV hR ht (by omega)
  have hr := reverse_mass ((Nat.add_comm _ _).trans ht)
    (cyclic_clock (CycleCircuit.reverseAt_cyclic hσ d) _) hs hq
    (fun i _ => reverseLayers_internal σ L d V I i)
    (demand_nonneg _ _ h₀) hper
  rw [through_reverseLayers] at hr
  exact record_estimate hd p h₀ hh hℓ (by exact_mod_cast hJ)
    (mass_nonneg _ _ _ _ _ _) hz hr

end
end Paper.DepthProof
