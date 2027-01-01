import Paper.ReviewIterateCompactOnline
import Paper.EmpiricalRoutingCommon
import Paper.EmpiricalTable

/-!
# The physical matching cone and storage of one environment

The full-width array sizes in Table S1 bound every row, including
clipped boundary rows. A central row realizes each of the printed
bulk widths when the side length is at least ten. The exact filtered
network for the four-matching schedule satisfies all local hypotheses
of the compact scan except the numerical count of ports, which is
checked separately by tracing the active rows.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Dense
open FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.Empirical Paper.Empirical.Cuts Paper.Empirical.Cuts.Routing
noncomputable section
variable {L d χ : ℕ}

theorem ready (U : Gates standard L d) (w : ℕ) (r : Fin L) :
    Compact.Valid U w r (common U w r) where
  matching := common_matching U w r
  near := fun t g hg => (common_support U w r t g hg).1
  support := fun t g hg => (common_support U w r t g hg).2
  joint_eq := fun T x => joint_common U T w r x

theorem count_le (s : Setting) (r : Fin L) : count L r.val s ≤ (table s).bulk := by
  cases s <;> simp [count,depth,window,table,firstRows,secondRows] <;> omega

theorem attained (hL : 10 ≤ L) (s : Setting) :
    ∃ r : Fin L, count L r.val s = (table s).bulk := by
  have ht := central_large hL s
  have hw : window s ≤ 3 := by cases s <;> decide
  rw [central_count (by omega),bulkCount,if_pos (by omega),if_pos (by omega)] at ht
  rcases le_total (count L (L/2-1) s) (count L (L/2) s) with h | h
  · rw [max_eq_right h] at ht
    exact ⟨⟨L/2,by omega⟩,ht⟩
  · rw [max_eq_left h] at ht
    exact ⟨⟨L/2-1,by omega⟩,ht⟩

/-- At sixteen bytes per scalar, this is the storage occupied by one
dense vector in the full-width row algorithm. -/
theorem storage
    (a : Sweep.Env (2^(table .d4w1).bulk) ℂ)
    (b : Sweep.Env (2^(table .d4w2).bulk) ℂ)
    (c : Sweep.Env (2^(table .d4w3).bulk) ℂ) :
    16*a.toArray.size = 256*1024^2 ∧ 16*b.toArray.size = 256*1024^2 ∧
    16*c.toArray.size = 64*1024^3 ∧ 32*1024^3 < 16*c.toArray.size := by
  rw [Compact.bytes a,Compact.bytes b,Compact.bytes c]
  exact ⟨Empirical.storage.1,Empirical.storage.1,Empirical.storage.2.1,
    Empirical.storage.2.2.1⟩

/-- The reverse pass retains L suffixes. Its total payload is therefore
larger than the single-vector estimate by a factor L. -/
theorem suffix_bytes {ls : Paper.TensorChain.Exact.Physical L d} (h : Ports.Fits ls χ)
    (T : Finset (Site L)) (w : ℕ) (r : Fin L) (x : Site L → Bool) :
    let vs := (Sweep.prepare (Sweep.pin _ _) ((List.range L).map
      (Compact.columns h T w r x))).2.1
    (vs.map (fun a => 16*a.2.toArray.size)).sum = L*complexBytes χ := by
  intro vs
  have he : vs.length = L := Compact.suffixes h T w r x
  simp only [Compact.bytes,List.map_const',List.sum_replicate,smul_eq_mul,he]

end
end Paper.ReviewIterate.Dense
