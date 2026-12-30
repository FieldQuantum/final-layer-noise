import Paper.ReviewIterateCompact
import Paper.EmpiricalResources

/-!
# Adaptive 2L column visits with explicitly sized vectors

Both the online choice and the row query carry only 2^χ entries in one
environment. The storage formula below prices one such vector. The
stored suffix list and the temporary arithmetic of forming and applying
a column have separate storage costs.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Compact

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.TensorChain
open Paper.FinitePrecision (joint)
open Paper.ReviewIterate.Row (last first write)
noncomputable section

variable {σ : ℕ → Fin 4} {L d χ : ℕ}
variable {U : Gates σ L d} {ls : Exact.Physical L d} (h : Ports.Fits ls χ)
  (T : Finset (Site L)) (w : ℕ) (r : Fin L) (x : Site L → Bool)

def chosenKernel (j : ℕ) (b : Bool) : Sweep.Kernel (2^χ) ℂ :=
  (columns h T w r (write r x (fun _ => b)) j).observed

variable (choose : ℕ → (Bool → ℝ) → Bool)

def generate : (ℕ → Bool) × List (Bool → ℂ) × ℕ :=
  Sweep.online (chosenKernel h T w r x) (fun j p => choose j (Row.normalize p))
    (Sweep.one (2^χ) ℂ) (Sweep.pin (2^χ) ℂ) ((List.range L).map (columns h T w r x))

theorem generate_spec :
    (generate h T w r x choose).2 = scan h T w r (write r x (generate h T w r x choose).1) := by
  apply Sweep.online_spec
  · intro j hj
    exact test_later h T w r x _ (first r) ⟨j,hj⟩ (Nat.zero_le _) false
  · intro j hj
    funext b
    simp only [columns,dif_pos hj]
    exact test_later h T w r x _ ⟨j,hj⟩ ⟨j,hj⟩ le_rfl b
  · intro j hj
    let z := (generate h T w r x choose).1
    exact test_congr h T w r (write r x z) (write r x (fun _ => z j))
      (last r) ⟨j,hj⟩ false (fun _ _ => rfl)

theorem visits :
    (generate h T w r x choose).2.2 = 2*L := by
  rw [generate_spec]
  simp only [scan,(Sweep.count _ _ _).2,List.length_map,List.length_range]

theorem online_row (hv : Valid U w r ls) :
    let out := generate h T w r x choose
    out.2.2 = 2*L ∧ ∀ j : Fin L, out.1 j.val = choose j.val
      (condBitOn (born σ L d U) (retainedWindow T w (r,j)) (r,j) (write r x out.1)) := by
  dsimp only
  refine ⟨visits _ _ _ _ _ _,?_⟩
  intro j
  let z := (generate h T w r x choose).1
  let m := fun b => (joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) (write r x z) b : ℂ)
  have hm : (scan h T w r (write r x z)).1[j.val]? = some m :=
    scan_joint h T w r _ hv j
  have he := scan_cond h T w r (write r x z) hv j
  rw [hm] at he
  have hn : Row.normalize m =
      condBitOn (born σ L d U) (retainedWindow T w (r,j)) (r,j) (write r x z) :=
    Option.some.inj he
  rw [← hn]
  rw [← generate_spec] at hm
  have hc := Sweep.chosen (chosenKernel h T w r x) (fun k p => choose k (Row.normalize p))
    (Sweep.one _ _) 0 (Sweep.prepare (Sweep.pin _ _) ((List.range L).map
      (columns h T w r x))).2.1 j.val m hm
  rwa [Nat.zero_add] at hc

/-- Storage per environment in bytes, under the printed complex128 model. -/
theorem bytes (v : Sweep.Env (2^χ) ℂ) :
    16 * v.toArray.size = Empirical.complexBytes χ := by
  simp [Empirical.complexBytes]

/-- Preparing all suffixes materializes one additional vector per column. -/
theorem suffixes :
    (Sweep.prepare (Sweep.pin _ _) ((List.range L).map (columns h T w r x))).2.1.length = L := by
  rw [(Sweep.prepare_count _ _).1,List.length_map,List.length_range]

end
end Paper.ReviewIterate.Compact
