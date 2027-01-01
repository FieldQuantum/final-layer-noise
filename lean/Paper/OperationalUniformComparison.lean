import Paper.OperationalUniform
import Paper.RouteQuantifiersUniform
import Paper.SquareFar

/-! # Two geometries at the same sizes and readout rates

The square depth is fixed. The complete graph uses independent uniform
perfect matchings and a U(4) Haar gate tape. The common side lengths may
form any sequence tending to infinity through eventually even integers.
The comparison uses the same physical rate at every index. Both
expectations are of TV evaluated before averaging.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Filter Topology Real Paper.AllToAll
open Paper.SquareFar.Scheduled (meanTV far_uniform_finite meanTV_upper)
noncomputable section

variable {ι : Type*} {l : Filter ι} {L D : ι → ℕ}
  {r : ι → Set.Icc (0:ℝ) 1} {b c C : ℝ}

/-- Error of the fair-bit sampler on the complete graph. -/
def completeError (n d : ℕ) (γ : Set.Icc (0:ℝ) 1) : ℝ :=
  haarMean d (noisyError (V := Fin n) γ.property.1 γ.property.2)

theorem completeError_eq (n d : ℕ) (γ : Set.Icc (0:ℝ) 1) :
    completeError n d γ = expectation d (noisyError (V := Fin n) γ.property.1 γ.property.2) :=
  noisy_mean_eq _ _ _

/-- The schedule on the square lattice may even vary with the index.
A lower logarithmic flag budget and vanishing rate suffice. -/
theorem common_sizes (σ : ι → ℕ → Fin 4) (k : ℕ) (hb : 100 < b) (hc : 0 < c)
    (hL : Tendsto L l atTop) (he : ∀ᶠ i in l, Even (L i))
    (hd : ∀ᶠ i in l, b * log (↑(L i ^ 2):ℝ) ≤ (D i : ℝ))
    (hγ : Tendsto (fun i => (r i : ℝ)) l (𝓝 0))
    (hr : ∀ᶠ i in l, c * log (↑(L i ^ 2):ℝ) ≤ (↑(L i ^ 2):ℝ) * (r i : ℝ)) :
    let a := min ((b-100)/100) (c/4)
    0 < a ∧
    (∀ᶠ i in l,
      1 - exp (-SquareFar.decay k * (L i:ℝ)^2) ≤ meanTV (σ i) (L i) k (r i) ∧
      completeError (L i ^ 2) (D i) (r i) ≤ (↑(L i ^ 2):ℝ)^(-a)) ∧
    Tendsto (fun i => meanTV (σ i) (L i) k (r i)) l (𝓝 1) ∧
    Tendsto (fun i => completeError (L i ^ 2) (D i) (r i)) l (𝓝 0) := by
  intro a
  have hn : Tendsto (fun i => L i ^ 2) l atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL
  have hen : ∀ᶠ i in l, Even (L i ^ 2) :=
    he.mono fun _ h => by rw [sq]; exact h.mul_right _
  obtain ⟨ha,hub⟩ := RouteQuantifiers.uniform_any_coefficient hb hc
    (fun i => (r i).property.1) (fun i => (r i).property.2) hn hen hd hr
  have upper : ∀ᶠ i in l, completeError (L i ^ 2) (D i) (r i) ≤ (↑(L i ^ 2):ℝ)^(-a) :=
    hub.mono fun _ h => by rw [completeError_eq]; exact h
  have lower : ∀ᶠ i in l,
      1 - exp (-SquareFar.decay k * (L i:ℝ)^2) ≤ meanTV (σ i) (L i) k (r i) :=
    (hγ.eventually_le_const (show (0:ℝ) < 1/3 by norm_num)).mono fun i h =>
      far_uniform_finite _ _ _ (r i).property.1 h
  refine ⟨ha,lower.and upper,?_,?_⟩
  · have ht : Tendsto (fun i => (L i:ℝ)^2) l atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hL)
    have hz := tendsto_exp_atBot.comp
      (ht.const_mul_atTop_of_neg (neg_neg_of_pos (SquareFar.decay_pos k)))
    have hlim : Tendsto (fun i => 1 - exp (-SquareFar.decay k * (L i:ℝ)^2)) l (𝓝 1) := by
      simpa only [sub_zero] using hz.const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds lower
      (Eventually.of_forall fun i => meanTV_upper _ _ _ (r i).property.1 (r i).property.2)
  · have ht : Tendsto (fun i => (↑(L i ^ 2):ℝ)^(-a)) l (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hn)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ upper
    filter_upwards [hen] with i h
    rw [completeError_eq]
    exact mean_noisy_nonneg h _ _ _

/-- An integer depth within one layer of the requested logarithmic depth. -/
def logDepth (b : ℝ) (n : ℕ) : ℕ := ⌈b * log n⌉₊

theorem logDepth_bounds (hb : 0 ≤ b) (n : ℕ) :
    b * log n ≤ logDepth b n ∧ (logDepth b n : ℝ) < b * log n + 1 :=
  ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (mul_nonneg hb (log_natCast_nonneg n))⟩

/-- The opening comparison in S8. Two-sided constants in the rate
assumption need only hold eventually. The complete-graph depth is an
explicit integer and both limiting statements refer to n = L². -/
theorem logarithmic_comparison (σ : ι → ℕ → Fin 4) (k : ℕ) (hb : 100 < b) (hc : 0 < c)
    (hL : Tendsto L l atTop) (he : ∀ᶠ i in l, Even (L i))
    (hr : ∀ᶠ i in l,
      c * (log (↑(L i ^ 2):ℝ) / ↑(L i ^ 2)) ≤ (r i:ℝ) ∧
      (r i:ℝ) ≤ C * (log (↑(L i ^ 2):ℝ) / ↑(L i ^ 2))) :
    Tendsto (fun i => meanTV (σ i) (L i) k (r i)) l (𝓝 1) ∧
    Tendsto (fun i => completeError (L i ^ 2) (logDepth b (L i ^ 2)) (r i)) l (𝓝 0) := by
  have hn : Tendsto (fun i => L i ^ 2) l atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL
  have hu : Tendsto (fun i => C * (log (↑(L i ^ 2):ℝ) / ↑(L i ^ 2))) l (𝓝 0) := by
    simpa only [mul_zero] using (SquareFar.log_over_n.comp hn).const_mul C
  have hz : Tendsto (fun i => (r i:ℝ)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun i => (r i).property.1) (hr.mono fun _ h => h.2)
  have hl : ∀ᶠ i in l, c * log (↑(L i ^ 2):ℝ) ≤ (↑(L i ^ 2):ℝ) * (r i : ℝ) := by
    filter_upwards [hr,tendsto_atTop.mp hn 1] with i h hi
    have hp : (0:ℝ) < ↑(L i ^ 2) := Nat.cast_pos.mpr hi
    rw [mul_comm (↑(L i ^ 2):ℝ),← div_le_iff₀ hp,mul_div_assoc]
    exact h.1
  exact (common_sizes σ k hb hc hL he (D := fun i => logDepth b (L i ^ 2))
    (Eventually.of_forall fun _ => (logDepth_bounds (by linarith : 0 ≤ b) _).1) hz hl).2.2

end
end Paper.OperationalUniform
