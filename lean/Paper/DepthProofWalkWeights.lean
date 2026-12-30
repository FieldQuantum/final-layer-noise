import Paper.DepthProofScript
import Paper.DepthCountRotation

/-!
# Feeding the integer recurrence into the rational rounding rules

The recurrence produces one closed-walk count and four boundary counts.
The first sum is indexed by half the positive even length. Every odd
closed-walk count vanishes by parity.
-/

set_option autoImplicit false
namespace Paper.DepthProof.Precision
open Paper.DepthCount Paper.DepthCount.Walk Paper.DepthCount.Walk.Digits Finset
noncomputable section

def closedCount (c m : ℕ) := accepted c m (visit ⟨false,false⟩ 104 56 m 0 0)

def boundaryCount (c m : ℕ) :=
  max (max (accepted c m (returns ⟨false,false⟩ 104 56 m))
    (accepted c m (returns ⟨false,true⟩ 0 56 m)))
    (max (accepted c m (returnsVertical false 104 56 m))
      (accepted c m (returnsVertical true 0 56 m)))

def finiteCheck (c : ℕ) : ℚ :=
  let w := expHi ((c:ℚ)/1000)
  let r := 214/100*w
  let u := ∑ i ∈ range 104,
    2*(closedCount c (i+1):ℚ)/(i+1)*w^(i+1)
  let v := ∑ i ∈ range 56, (boundaryCount c (i+1):ℚ) * w^(i+1)
  roundHi 19 (upper 2 + 487872000^2 * (u + loopTail r) +
    4*487872000 * (v + arcTail r) + 4*turnCost r)

theorem odd_zero (c i : ℕ) (hi : i < 52) : closedCount c (2*i+1) = 0 := by
  rw [closedCount,script_loops (by omega),loopCount,card_eq_zero,eq_empty_iff_forall_not_mem]
  intro w hw
  obtain ⟨h,hx,hy,_⟩ := mem_loopSet.mp hw
  have := x_parity h
  omega

theorem close_eq (c : ℕ) (w : ℚ) :
    (∑ i ∈ range 104, 2*(closedCount c (i+1):ℚ)/(i+1)*w^(i+1)) = loops c w := by
  let f (i : ℕ) := 2*(closedCount c (i+1):ℚ)/(i+1)*w^(i+1)
  have hp (m : ℕ) :
      (∑ i ∈ range (2*m), f i) = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
      ring
  change (∑ i ∈ range (2*52), f i) = _
  rw [hp,loops]
  apply sum_congr rfl
  intro i hi
  have hl := mem_range.mp hi
  unfold f
  rw [odd_zero c i hl,show 2*i+1+1 = 2*(i+1) by omega,closedCount,script_loops (by omega)]
  push_cast
  field_simp
  ring

theorem boundary_eq (c : ℕ) (w : ℚ) :
    (∑ i ∈ range 56, (boundaryCount c (i+1):ℚ)*w^(i+1)) = arcs c w := by
  apply sum_congr rfl
  intro i hi
  rw [boundaryCount,script_arcs (mem_range.mp hi) (Nat.succ_pos _)]

theorem finiteCheck_eq (c : ℕ) : finiteCheck c = scriptPressure c := by
  unfold finiteCheck scriptPressure
  dsimp only
  rw [close_eq,boundary_eq]

end
end Paper.DepthProof.Precision
