import Paper.ReviewDepthCountSpacing

/-!
# The three successor rows and the deletion estimate on one fiber

The row index tracks a vertical step, or a horizontal one ending in a
forbidden or allowed column, respectively. Both frames and both allowed
column parities give the same matrix.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Successor
open Dir

def vertical (r : Bool) : Dir → Bool
  | east | west => r
  | north | south => !r

def allowed (P : Mode) (w : Path) :=
  decide ((if P.rotated then y w else x w) % 2 = (P.odd.toNat:ℤ))

def kind (v c : Bool) : Fin 3 := if v then 0 else if c then 2 else 1

def entry (i j : Fin 3) : ℕ :=
  if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 0)
  else if i = 1 then (if j = 2 then 1 else 0)
  else if j = 0 then 2 else if j = 1 then 1 else 0

def score (i : Fin 3) : ℚ := if i = 0 then 176/100 else if i = 1 then 1 else 214/100

theorem supersolution (i : Fin 3) :
    (∑ j : Fin 3, (entry i j : ℚ) * score j) ≤ 214/100 * score i := by
  revert i
  decide +kernel

theorem next_allowed (P : Mode) (w : Path) (d : Dir) :
    allowed P (d::w) = if vertical P.rotated d then allowed P w else !allowed P w := by
  cases hr : P.rotated <;> cases ho : P.odd <;> cases d <;>
    simp [allowed,vertical,hr,ho,x,y,Bool.toNat] <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem allowed_iff (P : Mode) (w : Path) (d : Dir) :
    available P w d = (!vertical P.rotated d || allowed P w) := by
  cases h : P.rotated <;> cases d <;>
    simp [available,permit,Mode.tangential,vertical,allowed,h]

theorem successor_count (P : Mode) (d : Dir) (w : Path) (hd : available P w d) (j : Fin 3) :
    ((choices P (d::w)).filter (fun e =>
      kind (vertical P.rotated e) (allowed P (e::d::w)) = j)).length =
    entry (kind (vertical P.rotated d) (allowed P (d::w))) j := by
  have hp : vertical P.rotated d → allowed P (d::w) := by
    intro hv
    rw [next_allowed,if_pos hv]
    simpa [allowed_iff,hv] using hd
  have aux (r c : Bool) (u : Dir) (h : vertical r u → c) (i : Fin 3) :
      ((directions.filter (fun e => (!vertical r e || c) && decide (some u ≠ some (opp e)))).filter
        (fun e => kind (vertical r e) (if vertical r e then c else !c) = i)).length =
        entry (kind (vertical r u) c) i := by
    cases r <;> cases c <;> cases u <;> revert i h <;> decide +kernel
  unfold choices
  simp only [List.head?_cons,allowed_iff,next_allowed P (d::w)]
  exact aux _ _ _ hp _

end Paper.DepthCount.Walk.Successor

namespace Paper.ContourSplit

open Finset FinalLayer

theorem fiber_cost {W Y : Finset Point} {F : Finset (Finset Point)}
    {θ θ' : ℝ} (hθ : θ ≤ θ') (a : Finset Point → ℝ) (deleted : Finset Point → ℕ)
    (hF : F ⊆ W.powerset) (ha : ∀ S ∈ W.powerset, 0 ≤ a S)
    (hcost : ∀ S ∈ F, (((S \ Y) ∪ (Y \ S)).card:ℝ) * Real.log 2 ≤ θ * deleted S)
    (hp : (∑ S ∈ W.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    (∑ S ∈ F, a S * Real.exp (-θ' * deleted S)) ≤
      (∑ S ∈ F, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ∧
      (∑ S ∈ F, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1 := by
  refine ⟨sum_le_sum fun S h =>
    mul_le_mul_of_nonneg_left (deleted_cost hθ (hcost S h)) (ha S (hF h)),?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hF fun S h _ =>
    mul_nonneg (ha S h) (by positivity)).trans hp

end Paper.ContourSplit
