import Paper.DepthGeometryFailures
import Paper.DepthProofPrice

/-!
# The parameter choice and boundary fraction at a passing record
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.DepthNumbers Paper.DepthProof Real

variable {L N K ℓ d j : ℕ} {v : Point} {X : Finset Point} {P : Partition L (N*K) ℓ}

theorem row_lower {x F : ℝ} (hx : 1 ≤ x) (hF : 10000 ≤ F) :
    ((rowAt x F).a : ℝ) ≤ F := by
  have hh : F/x^2 ≤ F := div_le_self (by linarith) (one_le_pow₀ hx)
  unfold rowAt bandAt
  split_ifs <;> norm_num [table] <;> linarith

theorem row_slope_bound (x F : ℝ) : ((rowAt x F).p : ℝ) ≤ 21/5 := by
  unfold rowAt
  generalize bandAt _ = b
  cases b <;> norm_num [table]

theorem pass_choice (hd : 550 ≤ d) (hp : Pass P d v X j) :
    ∃ τ, Passes (scale d) ℓ (record P v X j).I.card (score P v (record P v X j)) τ := by
  let ξ := record P v X j
  let F := score P v ξ
  let x := (d:ℝ)/550
  by_cases he : ξ.I = ∅
  · exact ⟨486,Or.inl ⟨by change (ξ.I.card:ℝ) = 0; rw [he,card_empty,Nat.cast_zero],rfl⟩⟩
  obtain ⟨hF,hB⟩ := hp.resolve_left he
  exact ⟨(rowAt x F).τ,Or.inr ⟨by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he),
    bandAt (F/x^2),rfl,row_lower (scale_ge hd) hF,hB⟩⟩

theorem score_le_count (P : Partition L (N*K) ℓ) (hℓ : 3 < ℓ) (v : Point) (ξ : Record) :
    score P v ξ ≤ (ξ.k:ℝ) := by
  apply (min_le_left _ _).trans
  have h := inverse_equation hℓ ξ.k
  dsimp only at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h.ge



theorem pass_incidence_ratio (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hp : Pass P d v X j) (hne : (record P v X j).I ≠ ∅) :
    250*(record P v X j).I.card ≤ (occupied P v X j).card := by
  let x := (d:ℝ)/550
  let ξ := record P v X j
  let F := score P v ξ
  obtain ⟨hx,hlo,_⟩ := scale_widths hd hℓ
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hs : √x ≤ x := by
    have hsq := sq_sqrt hx'.le
    have hsn := sqrt_nonneg x
    change 1 ≤ x at hx
    nlinarith
  obtain ⟨hF,hB⟩ := hp.resolve_left hne
  have h₁ : √x * ((rowAt x F).p:ℝ) ≤ x * (21/5) :=
    (mul_le_mul_of_nonneg_left (row_slope_bound x F) (sqrt_nonneg x)).trans
      (mul_le_mul_of_nonneg_right hs (by norm_num))
  have h₂ : (ξ.I.card:ℝ)*(1320*x) ≤ x*(21/5)*ξ.k :=
    ((mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg ξ.I.card)).trans hB).trans
      (mul_le_mul h₁ (score_le_count P (by omega) v ξ) (by linarith) (by positivity))
  have he : ξ.k = (occupied P v X j).card := if_neg hne
  rw [he] at h₂
  have hh : 250*(ξ.I.card:ℝ) ≤ (occupied P v X j).card := by
    apply le_of_mul_le_mul_left _ hx'
    linarith only [h₂,mul_nonneg hx'.le (Nat.cast_nonneg (α := ℝ) ξ.I.card)]
  exact_mod_cast hh

theorem pass_boundary_ratio (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : 0 < K) (hv : v ∈ grid N)
    (hp : Pass P d v X j) (hne : (record P v X j).I ≠ ∅) :
    250*(boundaryCells N K v j (occupied P v X j)).card ≤ (occupied P v X j).card := by
  have hl : 0 < ℓ := by omega
  exact (Nat.mul_le_mul_left _ (boundary_le_signs P hl hK hv
    (occupied_sub P hl hK hv X j))).trans (pass_incidence_ratio hd hℓ hp hne)


end

end Paper.DepthGeometry
