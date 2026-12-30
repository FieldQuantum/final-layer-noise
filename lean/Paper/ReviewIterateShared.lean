import Paper.ReviewIterateDense
import Paper.EmpiricalRoutingSlots

/-!
# SM S10, line 2789. Online physical row generation at the cut width

For all six settings in Table S1 and any square of side at least two,
the exact full-row cone has the counted interface. At every step only
a single such prefix is propagated. The suffix list is computed before
the first adaptive decision. The result counts column visits, without
assuming a constant number of arithmetic operations per visit.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Dense
open FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.Empirical Paper.Empirical.Cuts Paper.Empirical.Cuts.Routing
noncomputable section

variable {L : ℕ} (hL : 2 ≤ L) (s : Setting) (U : Gates standard L (depth s)) (r : Fin L)

include hL in
theorem width_fit : Ports.Fits (common U (window s) r) (count L r.val s) :=
  fun _ hc => slots_bound hL hc s U r

include hL in
theorem bulk_fit : Ports.Fits (common U (window s) r) (table s).bulk :=
  fun _ hc => (slots_bound hL hc s U r).trans (count_le s r)

include hL in
theorem packet_card {c : ℕ} (hc : c+1 < L) :
    Fintype.card (Ports.Packet (common U (window s) r) c) = 2 ^ count L r.val s := by
  rw [Ports.card_packet,slots_eq hL hc s U r]

variable (T : Finset (Site L)) (x : Site L → Bool)
  (choose : ℕ → (Bool → ℝ) → Bool)

/-- The cut width for the current row, allowing the clipped last row. -/
theorem online :
    let out := Compact.generate (width_fit hL s U r) T (window s) r x choose
    out.2.2 = 2*L ∧ ∀ j : Fin L, out.1 j.val = choose j.val
      (condBitOn (born standard L (depth s) U)
        (retainedWindow T (window s) (r,j)) (r,j) (Row.write r x out.1)) :=
  Compact.online_row _ T (window s) r x choose (ready U (window s) r)

/-- The same algorithm on one uniform array size for all rows. -/
theorem online_bulk :
    let out := Compact.generate (bulk_fit hL s U r) T (window s) r x choose
    out.2.2 = 2*L ∧ ∀ j : Fin L, out.1 j.val = choose j.val
      (condBitOn (born standard L (depth s) U)
        (retainedWindow T (window s) (r,j)) (r,j) (Row.write r x out.1)) :=
  Compact.online_row _ T (window s) r x choose (ready U (window s) r)

theorem saved_bulk :
    let vs := (Sweep.prepare (Sweep.pin _ _) ((List.range L).map
      (Compact.columns (bulk_fit hL s U r) T (window s) r x))).2.1
    (vs.map (fun a => 16*a.2.toArray.size)).sum = L * complexBytes (table s).bulk :=
  suffix_bytes _ T (window s) r x

/-- At width one, the full list of dense complex128 suffixes exceeds
32 GiB beginning at side length 129, even though a single running
vector needs 256 MiB. This concerns the materialized-list method. -/
theorem suffix_threshold :
    L * complexBytes (table .d4w1).bulk > 32 * 1024^3 ↔ 129 ≤ L := by
  change L * complexBytes 24 > 32 * 1024^3 ↔ 129 ≤ L
  rw [Empirical.storage.1]
  omega

end
end Paper.ReviewIterate.Dense
