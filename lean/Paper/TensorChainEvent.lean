import Paper.TensorChainBudget
import Paper.TensorCostPath
import Paper.OracleInput

/-!
# Evaluation of the two joint events on a selected integer cone

The executable entry point accepts the rows selected from one table of
dyadic Gaussian integer numerators. No operation in the evaluator refers to
a real gate entry or to a sum over full-lattice configurations.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.FinitePrecision Paper.OracleInput Paper.TensorCost Paper.Sampler

variable {L d r : ℕ}

/-- The uninstrumented integer kernel. -/
def kernel (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ → Fin (dim w d i) → Fin (dim w d i) → GaussianInt :=
  column ls (wire ls A i x s) gate w i

/-- The same kernel with full-pass scan and local evaluation charges. -/
def chargedKernel (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    ℕ → Fin (dim w d i) → Fin (dim w d i) → GaussianInt × ℕ :=
  let m := (List.ofFn ls).flatten.length
  let ω := wireCost L d m
  let β := gateCost L d
  let B := scanCost L d m
  chargedColumn ls (fun v u => (wire ls A i x s v u, ω))
    (fun t g u v => (gate t g u v, β)) B w i

theorem chargedKernel_value (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    plain (chargedKernel ls A w i x s) = kernel ls A w i x s := by
  unfold chargedKernel
  dsimp only
  rw [chargedColumn_value]
  rfl

/-- Multiply the columns, then discard the counter for this identity. -/
theorem transfer_eq_paths (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool)
    (hne : ∀ t, ∀ g ∈ ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (chargedTransfer (chargedKernel ls A w i x s) L).1 =
      ∑ h, path ls A i x s h := by
  rw [chargedTransfer_value, chargedKernel_value]
  refine transfer_column ls (wire ls A i x s) gate w i hne ?_
  intro v hv u hu
  apply wire_idle _ _ _ _ _ _ _ _ hu
  intro t g hg
  obtain ⟨h₁, h₂⟩ := hs t g hg
  exact ⟨fun e => hv (e ▸ h₁), fun e => hv (e ▸ h₂)⟩

/-- Compute one event after selection. The first component is the
nonnegative integer numerator, the second is the word-operation charge. -/
def selectedEvent (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  let z := chargedTransfer (chargedKernel tab.get A w i x s) L
  (z.1.re.natAbs, z.2 + setupCost (dim w tab.length i) L tab.length tab.flatten.length)

theorem selectedEvent_cost (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (selectedEvent tab A w i x s).2 =
      wordCharge (dim w tab.length i) L tab.length tab.flatten.length := by
  unfold selectedEvent chargedKernel
  dsimp only
  rw [chargedSweep_cost _ _ _ (ω := wireCost L tab.length (List.ofFn tab.get).flatten.length)
    (β := gateCost L tab.length) (fun _ _ => rfl) (fun _ _ _ _ => rfl), List.ofFn_get]
  rfl

/-- Convenience interface. The cost here is for the contraction of the
selected cone. A caller charging selection separately may use event_def. -/
def event (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℕ × ℕ :=
  selectedEvent (cone ls (context T w i) i) (context T w i) w i x s

theorem event_def (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    event ls T w i x s =
      selectedEvent (cone ls (context T w i) i) (context T w i) w i x s := rfl

variable {U : Gates L d} {ls : Table L}

theorem event_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (event ls T w i x s).2 ≤ queryBudget (dim w d i) L d := by
  rw [event, selectedEvent_cost, cone_length h]
  exact wordCharge_le (cone_count h _ _) _

theorem event_cost_poly {K z : ℝ} (hK : 0 ≤ K) (hz : 1 ≤ z)
    (h : Accurate U r ls) (T : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    let B := Real.exp (Real.log 4 * (d+1) * (5+2*d)) * z ^ ⌈Real.log 4 * (d+1) * (4*K)⌉₊
    ((event ls T (AdaptiveWindow.window L (K*Real.log z)) i x s).2 : ℝ) ≤
      4096 * ((L : ℝ)+d+1)^8 * (B+1)^2 :=
  (Nat.cast_le.mpr (event_cost h T _ i x s)).trans (queryBudget_polynomial hK hz d i)

end Paper.TensorChain
