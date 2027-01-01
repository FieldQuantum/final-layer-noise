import Paper.DepthProofConnector
import Paper.ShellCutFresh

/-!
# The actual one-layer potential inequality in both time directions

The matching is updated on W and monitored on V ⊆ W. In the forward
direction V is the full new region. In the reverse direction V is fixed.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthGeometry Paper.DepthCount Paper.DepthNumbers Paper.SwapScheduleConcrete
open FinalLayer Finset Real
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {i : ℕ} {V W S : Labels} {es : List Edge}

def A (σ : ℕ → Fin 4) (i : ℕ) (V S T : Labels) : ℝ :=
  count V T (σ i) - count V S (σ i)
def C (σ : ℕ → Fin 4) (i : ℕ) (V S T : Labels) : ℝ :=
  count V S (σ (i+2)) - count V T (σ (i+2))
def E (σ : ℕ → Fin 4) (i : ℕ) (V S T : Labels) : ℝ :=
  count V T (σ (i+3)) - count V S (σ (i+3))

private theorem perpendicular_pair (hσ : Cyclic σ) (g : IsLayer W (σ (i+1)) es)
    (hv : V ⊆ W) (S : Labels) :
    let T := fun k => run es (coinAt es k) S
    Perpendicular (coinWeight es)
      (fun k => (kind σ i).X (A σ i V S (T k)) (C σ i V S (T k))) (charge es S) ∧
    Perpendicular (coinWeight es)
      (fun k => (kind σ i).Y (A σ i V S (T k)) (E σ i V S (T k))) (charge es S) := by
  have ho := (Step.cyclic _ _ _ _ (cycleDistinct hσ i)).2
  cases ht : kind σ i with
  | alternating =>
    obtain ⟨ha,hc,_⟩ := ho.1 ht
    exact ⟨Tile.perpendicular hc g hv (fair es) S false, Tile.perpendicular ha g hv (fair es) S true⟩
  | first =>
    have ha := (ho.2.1 ht).1
    exact ⟨Tile.perpendicular ha g hv (fair es) S true, Tile.perpendicular ha g hv (fair es) S true⟩
  | second =>
    obtain ⟨_,hc,he⟩ := ho.2.2 ht
    exact ⟨Tile.perpendicular hc g hv (fair es) S false, Tile.perpendicular he g hv (fair es) S true⟩


def three (σ : ℕ → Fin 4) (i : ℕ) (V S : Labels) :=
  count V S (σ (i+1)) + count V S (σ (i+2)) + count V S (σ (i+3))

def upper (σ : ℕ → Fin 4) (i : ℕ) (V S : Labels) :=
  potential σ i V S - three σ i V S + (kind σ i).b₀ * count V S (σ i)

theorem potential_after (hσ : Cyclic σ) (i : ℕ) (V S T : Labels) :
    potential σ (i+1) V T =
      (kind σ i).shift.phi
        (count V S (σ (i+2)) - C σ i V S T)
        (count V S (σ (i+3)) + E σ i V S T)
        (count V S (σ i) + A σ i V S T) := by
  unfold potential C E A
  rw [kind_succ hσ, show i+1+3 = i+4 by omega, CycleCircuit.period_four hσ, sub_sub_cancel]
  congr 1 <;> ring

theorem charge_ge (g : IsLayer W (σ (i+1)) es) (hv : V ⊆ W) (S : Labels) :
    count V S (σ (i+1)) ≤ charge es S := by
  rw [g.charge_eq]
  exact count_mono hv (fun _ _ => Iff.rfl)


theorem layer_tilt (hσ : Cyclic σ) (g : IsLayer W (σ (i+1)) es)
    (hv : V ⊆ W) (S : Labels) :
    evalList es (fun T => exp ((κ:ℝ) * potential σ (i+1) V T)) S ≤
      exp ((κ:ℝ) * upper σ i V S) := by
  obtain ⟨hx,hy⟩ := perpendicular_pair hσ g hv S
  rw [(fair es).eval g.serial]
  apply DepthCount.tilt (fair es).nonneg hx hy
  intro k
  have ha : A σ i V S (run es (coinAt es k) S) ≤ charge es S := by
    unfold A
    linarith only [g.serial.change_bound (coinAt es k) S V (σ i)]
  rw [potential_after hσ i V S]
  exact (kind σ i).step (u₀ := count V S (σ i))
    (u₂ := count V S (σ (i+2))) (u₃ := count V S (σ (i+3)))
    (C := C σ i V S _) (E := E σ i V S _) (charge_ge g hv S) ha

theorem aligned_tilt (hσ : Cyclic σ) (g : IsLayer W (σ (i+1)) es)
    (hv : V ⊆ W) (hs : Aligned V S (σ i)) :
    evalList es (fun T => exp ((κ:ℝ) * potential σ (i+1) V T)) S ≤
      exp ((κ:ℝ) * (potential σ i V S - disagreements V S)) := by
  simpa only [upper,three,cycle_current hσ hs,count_aligned hs,mul_zero,add_zero] using
    layer_tilt hσ g hv S


theorem grow_average (U : Labels) (h : Disjoint U S) (f : TestFn) :
    grow U.toList f S = (4/3:ℝ)^U.card *
      ∑ Y : ↥U.powerset, (1/2:ℝ)^U.card * f (S ∪ Y.val) := by
  have h₁ : U.toList.toFinset = U := by ext x; simp
  rw [grow_nodup_eq_sum U.toList U.nodup_toList _ _ (by rwa [h₁]), h₁, length_toList,
    ← mul_sum, sum_coe_sort U.powerset (fun Y => f (S ∪ Y)), ← mul_assoc, ← mul_pow]
  norm_num

def addition (W V S : Labels) (m : Fin 4) (Y : ↥(V \ W).powerset) : ℝ :=
  count V (S ∪ Y.val) m - count W S m

theorem addition_nonneg (hw : W ⊆ V) (S : Labels) (m : Fin 4)
    (Y : ↥(V \ W).powerset) : 0 ≤ addition W V S m Y := by
  rw [addition,ShellCut.Fresh.fresh_diff hw]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem upper_fresh (hσ : Cyclic σ) (hw : W ⊆ V) (ha : Aligned W S (σ i))
    (Y : ↥(V \ W).powerset) :
    upper σ i V (S ∪ Y.val) ≤
      potential σ i W S - disagreements W S + addition W V S (σ i) Y +
        (kind σ i).extra (addition W V S (σ i) Y) (addition W V S (σ (i+3)) Y) := by
  let u m := count W S m
  let δ m := addition W V S m Y
  have he (m : Fin 4) : count V (S ∪ Y.val) m = u m + δ m := by
    unfold u δ addition
    ring
  have hprev : count V (S ∪ Y.val) (σ i) = δ (σ i) := by
    unfold δ addition
    rw [count_aligned ha,sub_zero]
  rw [upper,potential,three,hprev, he (σ (i+1)), he (σ (i+2)), he (σ (i+3)),
    ← cycle_current hσ ha]
  exact (kind σ i).introduction (addition_nonneg hw S _ Y) (addition_nonneg hw S _ Y)


private theorem extra_fresh {Ω : Type*} [Fintype Ω] {w U Z : Ω → ℝ} {g : ℕ}
    (hn : ∑ k, w k = 1) (hU : BitSum w U g) (hZ : BitSum w Z g) (t : Step) :
    BitSum w (fun k => t.extra (U k) (Z k)) g := by
  cases t
  · exact bitSum_zero hn g
  · exact hU
  · exact hZ

private theorem fresh_exp {Ω : Type*} [Fintype Ω] {w X Y f : Ω → ℝ} {g : ℕ} {b : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hX : BitSum w X g) (hY : BitSum w Y g)
    (hf : ∀ k, f k ≤ exp ((κ:ℝ) * (b + X k + Y k))) :
    (4/3:ℝ)^g * (∑ k, w k * f k) ≤ exp ((κ:ℝ) * b + 364/1000*g) := by
  have he : ∑ k, w k * f k ≤ exp ((κ:ℝ) * b) *
      ∑ k, w k * exp ((κ:ℝ)*X k + (κ:ℝ)*Y k) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [mul_left_comm, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (hw k)
    exact (hf k).trans (le_of_eq (by congr 1; ring))
  apply (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (fresh_moment hw hX hY) (exp_pos _).le))
    (by positivity : (0:ℝ) ≤ (4/3:ℝ)^g)).trans
  rw [mul_left_comm,exp_add,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_comm (364/1000:ℝ),exp_nat_mul]
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (fairMoment_pos _).le)
  rw [← log_le_iff_le_exp (mul_pos (by norm_num) (fairMoment_pos _)),
    log_mul (by norm_num) (fairMoment_pos _).ne']
  exact fresh_cost.le


/-- Forward layer including every fresh wire and every current Haar gate. -/
theorem growing_tilt (hσ : Cyclic σ) (g : IsLayer V (σ (i+1)) es)
    (hw : W ⊆ V) (hs : S ⊆ W) (ha : Aligned W S (σ i)) :
    grow (V \ W).toList (evalList es (fun T => exp ((κ:ℝ) * potential σ (i+1) V T))) S ≤
      exp ((κ:ℝ) * (potential σ i W S - disagreements W S) + 364/1000 * (V \ W).card) := by
  have hdis : Disjoint (V \ W) S := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs h')
  rw [grow_average _ hdis]
  have h₁ := ShellCut.fresh_bitSum W V S (σ i) hw hs
  have h₃ := ShellCut.fresh_bitSum W V S (σ (i+3)) hw hs
  have h₂ := extra_fresh (ShellCut.Fresh.normal _) h₁ h₃ (kind σ i)
  apply fresh_exp (fun _ => by positivity) h₁ h₂
  intro Y
  exact (layer_tilt hσ g (Subset.refl V) _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (upper_fresh hσ hw ha Y) Paper.DepthProof.kappa_pos.le))

theorem loss_le {k : ℕ} {x : ℝ} (hx : x ≤ 2 * k) :
    loss k * exp ((κ:ℝ)*x) ≤ 1 := by
  rw [loss, ← exp_add, exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left hx Paper.DepthProof.kappa_pos.le,
    mul_le_mul_of_nonneg_right twice_kappa_lt.le (Nat.cast_nonneg k)]

/-- For the terminal layer only the bare mass is required. -/
theorem last_tilt {T : Labels} (g : IsLayer V (σ (i+1)) es) (hw : W ⊆ V)
    (hag : ∀ p ∈ W, p ∈ S ↔ p ∈ T) :
    evalList es (fun _ => 1) T ≤ exp ((κ:ℝ) * potential σ i W S) := by
  rw [g.mass, loss, exp_le_exp]
  have hc : count W S (σ (i+1)) ≤ charge es T := by
    rw [g.charge_eq]; exact count_mono hw hag
  have hk := Paper.DepthProof.kappa_pos.le
  have hlog : (κ:ℝ) ≤ log (5/4) := by linarith only [twice_kappa_lt,hk]
  linarith only [mul_le_mul_of_nonneg_left (potential_lower σ i W S) hk,
    mul_le_mul_of_nonneg_left hc hk,
    mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (charge es T))]


theorem growing_last (g : IsLayer V (σ (i+1)) es) (hw : W ⊆ V) (hs : S ⊆ W) :
    grow (V \ W).toList (evalList es (fun _ => 1)) S ≤
      exp ((κ:ℝ) * potential σ i W S) * exp (364/1000 * (V \ W).card) := by
  have hdis : Disjoint (V \ W) S := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs h')
  rw [grow_average _ hdis]
  have hY (Y : ↥(V \ W).powerset) : evalList es (fun _ => 1) (S ∪ Y.val) ≤
      exp ((κ:ℝ)*potential σ i W S) := by
    apply last_tilt g hw
    intro p hp
    simp only [mem_union]
    exact (or_iff_left (fun hy => (mem_sdiff.mp (mem_powerset.mp Y.property hy)).2 hp)).symm
  have hsum := sum_le_sum (s := univ) (fun Y _ =>
    mul_le_mul_of_nonneg_left (hY Y) (show (0:ℝ) ≤ (1/2:ℝ)^(V \ W).card by positivity))
  rw [← sum_mul, ShellCut.Fresh.normal, one_mul] at hsum
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ (4/3:ℝ)^(V \ W).card)).trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_comm,exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 4/3)).mp (by linarith [log_four_three_upper])

end
end Paper.DepthProof
