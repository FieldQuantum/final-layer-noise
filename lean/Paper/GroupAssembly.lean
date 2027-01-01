import Paper.GroupAssemblyDefs
import Paper.GroupAssemblyGrid
import Paper.GroupAssemblyMask
import Paper.GroupChain
import Paper.GroupCost
import Paper.CycleCircuitHaar

/-!
# Physical retained-output estimate for arbitrary group partitions

Once a grouped pair estimate is available, all physical inputs to the band
closure hold for the same grouping and the same cyclic matching schedule.
The constants can be chosen before the schedule and the lattice size. A
fixed lower cutoff for constructing the groups can be absorbed by increasing
their common upper bound on width, without changing any groups.
-/

set_option autoImplicit false
namespace Paper.GroupAssembly
open Finset Real MeasureTheory
open Paper.Circuit Paper.GroupOrder Paper.CycleCircuit Paper.BandClosure
open Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {d L N D D' L₀ : ℕ} {C c : ℝ}

/-- The grid and its cuts may depend on the lattice size and schedule. -/
def Pairs (σ : ℕ → Fin 4) (d D L₀ : ℕ) : Prop :=
  ∀ L ≥ L₀, ∃ N, ∃ G : Partition L N D, GroupCost.PairEstimate σ G d

def widen (G : Partition L N D) (h : D ≤ D') : Partition L N D' where
  cut := G.cut
  loc := G.loc
  positive := G.positive.trans h
  start := G.start
  finish := G.finish
  width b i hi := ⟨(G.width b i hi).1, (G.width b i hi).2.trans (Nat.add_le_add_left h _)⟩
  locate := G.locate

theorem Pairs.widen (hp : Pairs σ d D L₀) (h : D ≤ D') (hL : L₀ ≤ 12*D') :
    Pairs σ d D' (12*D') := by
  intro L hbig
  obtain ⟨N,G,hG⟩ := hp L (hL.trans hbig)
  exact ⟨N,GroupAssembly.widen G h,hG⟩

/-- All four band inputs use the same grid. The hypothesis on pairs is the
only local circuit estimate required at this stage. -/
theorem physical_parameters (hD : 1 ≤ D) :
    ∃ P : Parameters, ∀ {σ : ℕ → Fin 4} {d : ℕ}, Cyclic σ → 4 ≤ d →
      Pairs σ d D (12*D) → Physical σ P d := by
  obtain ⟨P,hside,hA,hB,hl,hv,hu⟩ := parameters hD
    (by positivity : 0 ≤ 144 * exp 1 * (exp 1 + 1))
    (GroupCost.bound_nonneg D) (GroupCost.rate_pos hD) GroupCost.discount_pos.le
    GroupCost.discount_lt_one
  refine ⟨P,?_⟩
  intro σ d hσ hd hp L w γ _ hw hg hg' hbig hwin
  rw [hside] at hbig
  have hb : 12*D ≤ L := by exact_mod_cast hbig
  obtain ⟨N,G,hG⟩ := hp L hb
  have hleaf : GroupCost.Deleted σ G d P.B P.lam P.v := by
    rw [hB, hv]
    exact GroupCost.deleted_of_rate hG hl.le
  refine assemble G hside hb _ _ _ (GroupChain.decomposition σ G d w hg hg') ?_
    (fun i => block_error_trials P hσ hd hg hg' hu i hw hb hwin hleaf)
  intro i
  rw [hA]
  exact GroupCost.cost_le hG hw hb hg hg' hl.le hwin i

theorem physical_of_pair (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : Pairs σ d D L₀) :
    ∃ P : Parameters, Physical σ P d := by
  obtain ⟨P,hP⟩ := physical_parameters (D := max (max 1 D) L₀) (by omega)
  exact ⟨P,hP hσ hd (hp.widen (by omega) (by omega))⟩

/-- A single pair of constants works for all cyclic schedules having the
specified width bound and construction cutoff. -/
theorem scale_parameters (D L₀ : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4} {d : ℕ}, Cyclic σ → 4 ≤ d →
      Pairs σ d D L₀ → Scale σ d C c := by
  obtain ⟨P,hP⟩ := physical_parameters (D := max (max 1 D) L₀) (by omega)
  obtain ⟨C,c,hC,hc,H⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro σ d hσ hd hp
  have h := hP hσ hd (hp.widen (by omega) (by omega))
  refine ⟨hC,hc,?_⟩
  intro L w γ hL hw hγ hγ'
  have hw' : 4*w ≤ L := by omega
  simpa only [sites, sq] using H L w γ (retainedError σ L d w γ)
    ⟨hL, hw', hγ, hγ', unit_bound σ L d w hγ hγ', h L w γ hL hw' hγ hγ'⟩

theorem scale_of_pair (hσ : Cyclic σ) (hd : 4 ≤ d) (hp : Pairs σ d D L₀) :
    ∃ C c, Scale σ d C c := by
  obtain ⟨C,c,_,_,H⟩ := scale_parameters D L₀
  exact ⟨C,c,H hσ hd hp⟩

/-- The sharp retained bound includes a deterministic translation of every gate.
The choice of the identity gives the original product SU(4) circuit law. -/
theorem Scale.retained (h : Scale σ d C c)
    (L w : ℕ) (γ : ℝ) (hL : 1 ≤ L) (hw : w ≤ L/4) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (W : Gates σ L d) :
    let μ := productHaar (Index σ L d)
    let f := fun A => retainedTV σ L d w γ (W * embed A)
    let n : ℝ := ↑(L*L)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨hi,he⟩ := shifted_transfer σ L d w γ W
  exact ⟨hi,he.le.trans (h.short L w γ hL hw hg hg')⟩

theorem Scale.retained_ideal (h : Scale σ d C c)
    (L w : ℕ) (γ : ℝ) (hL : 1 ≤ L) (hw : w ≤ L/4) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    let μ := productHaar (Index σ L d)
    let f := fun A => retainedTV σ L d w γ (embed A)
    let n : ℝ := ↑(L*L)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  simpa only [one_mul] using h.retained L w γ hL hw hg hg' 1

end
end Paper.GroupAssembly
