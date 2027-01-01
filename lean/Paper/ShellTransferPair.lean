import Paper.ShellTransferCenters
import Paper.ShellTransferWeights
import FinalLayer.LocalPair

/-!
# From the joint shell estimate to a group-grid covariance bound

This argument uses the site component for the exact determinant identity,
then the planar estimates at the shell activity. No independence between
different unread groups is required.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open Finset Real MeasureTheory
open FinalLayer hiding active
open Paper.DepthProof
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
variable {N K R : ℕ} {x : ℝ} {i j : I} {E : I → I → Prop} {cell : I → Point}
variable {ν : Measure Ω} {p : Ω → (I → Bool) → ℝ} {z : Ω → I → Bool}

theorem unit_bound (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1) :
    pairMean ν p z i j ≤ 1 := by
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (hp u y)) (by norm_num)
  apply le_trans _ hn.le
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hmi
    (Filter.Eventually.of_forall ?_)
  · intro u
    dsimp only
    apply mul_nonneg _ (abs_nonneg _)
    unfold cellEntries mass
    exact add_nonneg (add_nonneg (add_nonneg (he _ _) (he _ _)) (he _ _)) (he _ _)
  · intro u
    dsimp only [cellEntries]
    exact weighted_le (he u _) (he u _) (he u _) (he u _)

/-- A prescribed set of inactive blocks in distinct rows or distinct
columns is sufficient, even if the set depends on the measured geometry. -/
theorem pair_of_component (hx : 1 ≤ x) (hK : 12000 < K)
    (hgrid : ∀ a, cell a ∈ grid (N*K))
    (hstep : ∀ a b, E a b → touch (cell a) (cell b))
    (hr : 3 ≤ R) (hs : spanAtLeast (parent K (cell i)) (parent K (cell j)) R)
    {P : Finset Point} {b : Bool} (hd : Set.InjOn (coord b) (↑P : Set Point))
    (hu : ∀ V, P ⊆ grid N \ active N (shell K cell) V)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, ∀ A B : Finset I, (∀ a ∈ A, ∀ c ∈ B, ¬E a c) →
      signedWalsh (p u) (z u) (A ∪ B) =
        signedWalsh (p u) (z u) A * signedWalsh (p u) (z u) B)
    (J : Joint ν (fun u => signedWalsh (p u) (z u)) i j
      (grid N) (defects N (shell K cell)) (exp (-50*x))) :
    pairMean ν p z i j ≤ 16 * exp 1 *
      ((N:ℝ)^2 * exp (-beta x * R) + exp (-beta x * P.card)) := by
  let B := defects N (shell K cell)
  let G := truth (largeEvent R)
  let H := truth (holesEvent P)
  have hq := (exp_pos (-50*x)).le
  have hq1 : exp (-50*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hz := (weight_pos x).le
  have hsq := (weight_sq x).symm.le
  have hG := boolean_cost J hq hq1 hz hsq G (truth_bound _)
  have hH := boolean_cost J hq hq1 hz hsq H (truth_bound _)
  have hK' := overlap_cost J hq hq1 hz hsq G H (truth_bound _) (truth_bound _)
  have hu' : 0 ≤ partitionZ (grid N) G (weight x) :=
    sum_nonneg fun _ _ => pow_nonneg hz _
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (hp u y)) (by norm_num)
  refine pair_of_cost i j (fun u => ⟨he u _, he u _, he u _, he u _⟩)
    (fun u => four_values (p u) (z u) i j)
    (fun S => G (B S)) (fun S => H (B S)) (fun V => piece E V j) ?_
    (J.integrable _) (J.integrable _) (J.integrable _) hu' hG hH hK'
    (beta_pos hx) (large_estimate hx N R) (holes_estimate hx _ _ hd)
    (unit_bound hp hmi hn) ?_
  · intro u V h
    obtain ⟨hi,hj⟩ := cut_of_cover hK hgrid hstep hr hs (hu V) h
    exact ⟨hi, hj, site_splits (hf u) j V⟩
  · unfold pairMean cellEntries
    simp_rw [weighted_cov]

/-- Converting to the group grid costs a factor of nine, and does not
reduce the decay rate in the number of marked centers. -/
theorem group_rescale (hx : 1 ≤ x) (N m R : ℕ) (hr : 2 ≤ R) :
    16 * exp 1 * (((↑(3*N) : ℝ)^2) * exp (-beta x * (↑(3*R-2) : ℝ)) +
      exp (-beta x * m)) ≤
      144 * exp 1 * ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-beta x * m)) := by
  have hR : (R : ℝ) ≤ ((3*R-2 : ℕ) : ℝ) := by exact_mod_cast (show R ≤ 3*R-2 by omega)
  have h₁ := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (3*R-2))
    (show 1 ≤ beta x by linarith [beta_ge hx])
  have h₂ : exp (-beta x * (↑(3*R-2) : ℝ)) ≤ exp (-(R:ℝ)) := by
    rw [neg_mul, exp_le_exp]
    exact neg_le_neg (hR.trans h₁)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) le_rfl)
    (show (0:ℝ) ≤ 16 * exp 1 by positivity)).trans ?_
  push_cast
  nlinarith only [show 0 ≤ exp 1 * exp (-beta x * m) by positivity]

theorem short_group_span {N R : ℕ} (hN : 0 < N) (hr : R < 2) (x : ℝ) (m : ℕ) :
    1 ≤ 144 * exp 1 * ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-beta x * m)) := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (R:ℝ) ≤ 1 := by exact_mod_cast (show R ≤ 1 by omega)
  calc
    _ ≤ exp 1 * exp (-(R:ℝ)) := by rw [← exp_add, one_le_exp_iff]; linarith
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
      ((le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ h₁)).trans
        (le_add_of_nonneg_right (exp_pos _).le)) (exp_pos _).le (by positivity)

/-- The joint shell estimate transfers to either a row or a column family
of unread groups. The distance term uses the number of groups per axis. -/
theorem group_pair (hx : 1 ≤ x) (hK : 12000 < K)
    (hgrid : ∀ a, cell a ∈ grid (3*N*K))
    (hstep : ∀ a b, E a b → touch (cell a) (cell b))
    (hs : spanAtLeast (parent 3 (parent K (cell i))) (parent 3 (parent K (cell j))) R)
    {P : Finset Point} {b : Bool} (hP : P ⊆ grid N)
    (hd : Set.InjOn (coord b) (↑P : Set Point))
    (hu : ∀ a, parent 3 (parent K (cell a)) ∉ P)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, ∀ A B : Finset I, (∀ a ∈ A, ∀ c ∈ B, ¬E a c) →
      signedWalsh (p u) (z u) (A ∪ B) =
        signedWalsh (p u) (z u) A * signedWalsh (p u) (z u) B)
    (J : Joint ν (fun u => signedWalsh (p u) (z u)) i j
      (grid (3*N)) (defects (3*N) (shell K cell)) (exp (-50*x))) :
    pairMean ν p z i j ≤ 144 * exp 1 *
      ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-beta x * P.card)) := by
  rcases lt_or_ge R 2 with hr | hr
  · have hN : 0 < N := by
      have h := (grid_mem.mp (hgrid i)).1
      by_contra! he
      rw [show N = 0 by omega, Nat.mul_zero, Nat.zero_mul] at h
      omega
    exact (unit_bound hp hmi hn).trans (short_group_span hN hr x _)
  have h := pair_of_component hx hK hgrid hstep (by omega : 3 ≤ 3*R-2)
    (group_span hs) (centers_injOn hd) (centers_unread hK hP hu) hp hmi hn hf J
  rw [card_image_of_injective _ center_injective] at h
  exact h.trans (group_rescale hx N P.card R hr)

/-- A family of groups that avoids all measured sites and is injective
on the indicated coordinate. Both endpoints are in the measured domain. -/
structure Unread (N K : ℕ) (cell : I → Point) (b : Bool) (P : Finset Point) : Prop where
  inside : P ⊆ grid N
  separate : Set.InjOn (coord b) (↑P : Set Point)
  avoids : ∀ a, parent 3 (parent K (cell a)) ∉ P

/-- Select the larger family, allowing overlap between the two witnesses. -/
theorem larger_pair (hx : 1 ≤ x) (hK : 12000 < K)
    (hgrid : ∀ a, cell a ∈ grid (3*N*K))
    (hstep : ∀ a b, E a b → touch (cell a) (cell b))
    (hs : spanAtLeast (parent 3 (parent K (cell i))) (parent 3 (parent K (cell j))) R)
    {P Q : Finset Point} (hP : Unread N K cell true P) (hQ : Unread N K cell false Q)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, ∀ A B : Finset I, (∀ a ∈ A, ∀ c ∈ B, ¬E a c) →
      signedWalsh (p u) (z u) (A ∪ B) =
        signedWalsh (p u) (z u) A * signedWalsh (p u) (z u) B)
    (J : Joint ν (fun u => signedWalsh (p u) (z u)) i j
      (grid (3*N)) (defects (3*N) (shell K cell)) (exp (-50*x))) :
    pairMean ν p z i j ≤ 144 * exp 1 *
      ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-beta x * ↑(max P.card Q.card))) := by
  rcases le_total P.card Q.card with h | h
  · rw [max_eq_right h]
    exact group_pair hx hK hgrid hstep hs hQ.inside hQ.separate hQ.avoids hp hmi hn hf J
  · rw [max_eq_left h]
    exact group_pair hx hK hgrid hstep hs hP.inside hP.separate hP.avoids hp hmi hn hf J

end
end Paper.ShellTransfer
