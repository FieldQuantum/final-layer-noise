import Paper.ReleaseRowsPhysical
import Paper.NewBandSmall
import Paper.NewMethodsSweep
import Paper.NewDepth

/-!
# Conditional and unconditional physical-target bounds (SM S4)

We retain the observed physical window through the estimate. Afterwards
we sum only over retained targets, so the unconditional bound keeps the
factor 1-γ. The final statement uses the S3 whole-block theorem and
selects the iteration parameters internally. The same comparison also
works directly from S9's aligned-group estimate for d ≥ 550.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows
open Finset Real FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.GroupOrder
open Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L N D w d : ℕ} {G : Partition L N D} {i : Site L} {B : Finset (Site L)}
  {σ : ℕ → Fin 4} {W : Site L → Gate Qubit} {γ H lam q β M : ℝ}

/-- The retained windows partition exactly the event that the target
survives. There is no duplication of the target in the physical window. -/
theorem joint_sum (γ : ℝ) (w : ℕ) (i : Site L) (f : Finset (Site L) → ℝ) :
    (∑ B ∈ (windowOf w i).powerset, joint γ w i B f) =
      ∑ S : Finset (Site L), if i ∉ S then maskWeight γ S * f S else 0 := by
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∉ S
  · have hmem : retainedWindow (univ \ S) w i ∈ (windowOf w i).powerset :=
      mem_powerset.mpr inter_subset_right
    simp only [h,not_false_eq_true,true_and,if_true,sum_ite_eq,hmem]
  · simp [h]

theorem retention_mass (γ : ℝ) (w : ℕ) (i : Site L) :
    (∑ B ∈ (windowOf w i).powerset, joint γ w i B (fun _ => 1)) = 1-γ := by
  rw [joint_sum]
  have h := BandFlags.maskWeight_flags γ (fun _ : Unit => i)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => false)
  simpa [BandFlags.flags,funext_iff] using h

theorem mean_eq_sum (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit)
    (γ : ℝ) (i : Site L) :
    NewBand.mean σ d w W γ i =
      ∑ B ∈ (windowOf w i).powerset, joint γ w i B (NewBand.shift σ d w W i) := by
  rw [joint_sum,NewBand.mean]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∉ S
  · rw [if_pos h]
  · have hi : i ∉ univ \ S := fun hm => h (mem_sdiff.mp hm).2
    simp only [if_neg h,NewBand.shift,deltaSite,if_neg hi,integral_zero,mul_zero]

private theorem joint_le (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {f : Finset (Site L) → ℝ} (hf : ∀ S, f S ≤ M) :
    joint γ w i B f ≤ joint γ w i B (fun _ => 1) * M := by
  unfold joint
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  split
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hf S)
      (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))
  · rw [zero_mul]

private theorem shift_two (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit)
    (i : Site L) (S : Finset (Site L)) : NewBand.shift σ d w W i S ≤ 2 := by
  have hb (U : Index σ L d → SU4) :=
    NewBand.bounded (bornProb_nonneg _) (NewBand.normalized σ d W U) (univ \ S) w i
  refine le_trans (b := ∫ _U, (2:ℝ) ∂productHaar (Index σ L d)) ?_ (by simp)
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun U => (hb U).1)
    (integrable_const _) (Filter.Eventually.of_forall fun U => (hb U).2)

/-- Recover the unconditional shift with its exact survival factor.
This includes γ = 1 and all individual null observations. -/
theorem average (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (h : ∀ B ⊆ windowOf w i, 0 < joint γ w i B (fun _ => 1) →
      joint γ w i B (NewBand.shift σ d w W i) / joint γ w i B (fun _ => 1) ≤ M) :
    NewBand.mean σ d w W γ i ≤ (1-γ)*M := by
  rw [mean_eq_sum,← retention_mass γ w i,sum_mul]
  refine sum_le_sum fun B hb => ?_
  have hB := mem_powerset.mp hb
  rcases lt_or_ge 0 (joint γ w i B (fun _ => 1)) with hm | hm
  · exact ((div_le_iff₀ hm).mp (h B hB hm)).trans_eq (mul_comm _ _)
  · have hz : joint γ w i B (fun _ => 1) = 0 := by
      refine le_antisymm hm ?_
      rw [observation_mass hB]
      exact mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)
    exact (joint_le h₀ h₁ (shift_two σ d w W i)).trans_eq (by rw [hz,zero_mul,zero_mul])

/-- Early targets use future rows at every mask, so conditioning on
any compatible window preserves the whole-block estimate. -/
theorem early_error (h : NewBand.Whole G σ d w W i H lam q) (hl : 16*D ≤ L)
    (ht : 2*(i.1.val+1) ≤ L) (hm : 0 < joint γ w i B (fun _ => 1))
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    let R := Ico ((blockOf G i).1 + 1) N
    joint γ w i B (NewBand.shift σ d w W i) / joint γ w i B (fun _ => 1) ≤
      H*(exp (-lam*w)+q^R.card) := by
  intro R
  rw [div_le_iff₀ hm,mul_comm]
  exact joint_le h₀ h₁ fun S => (NewBand.at_mask σ d w W i S).trans
    (NewBand.early_bound h hl ht (B := retainedWindow (univ \ S) w i) inter_subset_right _).2

/-- A single rate works for both physical halves and every observation.
The late count is for the whole physical window, before any capping. -/
theorem uniform (hD : 1 ≤ D) (hl : 0 < lam) (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {L N d w : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D} {H γ : ℝ}
    {W : Site L → Gate Qubit} {i : Site L} {B : Finset (Site L)},
    NewBand.Whole G σ d w W i H lam (exp (-β)) → Cyclic σ → 4 ≤ d → 16*D ≤ L →
    4*w ≤ L → 0 ≤ H → 0 ≤ γ → γ ≤ 1 → B ⊆ windowOf w i →
    0 < joint γ w i B (fun _ => 1) →
    joint γ w i B (NewBand.shift σ d w W i) / joint γ w i B (fun _ => 1) ≤
      H*(3*exp (-c*w) + exp (-c*((L:ℝ)^2*γ))) := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨r,η,hr,_,hη,hη',hu,hpay,ha,ha'⟩ := NewBand.parameters (M := D^2)
    (by positivity) (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)) hl
  obtain ⟨c,hc,hs⟩ := NewMethods.sweep hD' hl hb ((exp_pos _).le.trans ha) ha'
  refine ⟨c,hc,?_⟩
  intro L N d w σ G H γ W i B h hσ hd hbig hw hH h₀ h₁ hB hm
  obtain ⟨he,ht⟩ := hs (L := L) (w := w) (by omega) h₀ h₁
  rcases le_or_gt (2*(i.1.val+1)) L with ht' | ht'
  · have hk := (NewBand.early G i hbig ht').1
    have hbnd := early_error h hbig ht' hm h₀ h₁
    have hs' := he _ (by exact_mod_cast hk)
    dsimp only at hbnd
    rw [← exp_nat_mul,mul_comm _ (-β)] at hbnd
    refine hbnd.trans (mul_le_mul_of_nonneg_left (hs'.trans ?_) hH)
    linarith only [exp_pos (-c*w),exp_pos (-c*((L:ℝ)^2*γ))]
  · have hk := late_count G i hbig ht' hw
    have hbnd := window_error h hσ (by omega) hd hB hm h₀ h₁ hu
      ((exp_pos _).trans hr) hη.le hη'.le hH hl hpay
    have hs' := ht (count G w i) N (by exact_mod_cast (grid_bounds G).2) (by exact_mod_cast hk)
    exact hbnd.trans (mul_le_mul_of_nonneg_left hs' hH)

/-- Bounds for a retained target and its physical window. The constants
precede the choice of lattice size, cyclic schedule, loss rate, readout
bases, target and observed retained sites. The first bound is conditional
on an observation of positive mass. The second is unconditional. -/
def PhysicalSweep (d : ℕ) : Prop :=
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {L w : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}, Cyclic σ → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
    ∀ (W : Site L → Gate Qubit) (i : Site L),
      let n := (↑(L*L):ℝ)
      let M := C*n^2*(exp (-c*w) + exp (-c*(n*γ)))
      (∀ B ⊆ windowOf w i, 0 < joint γ w i B (fun _ => 1) →
        joint γ w i B (NewBand.shift σ d w W i) / joint γ w i B (fun _ => 1) ≤ M) ∧
      NewBand.mean σ d w W γ i ≤ (1-γ)*M

/-- The large-grid construction may depend on the schedule, but not
on the measured basis, target, window, or mask. Small sizes are handled
by the bound of two on the spin shift. -/
theorem of_tilings {L₀ : ℕ} {K : ℝ} (hd : 4 ≤ d) (hD : 1 ≤ D) (hsize : 16*D ≤ L₀)
    (hK : 1 ≤ K) (hl : 0 < lam) (hb : 0 < β)
    (hgrid : ∀ {L : ℕ} {σ : ℕ → Fin 4}, Cyclic σ → L₀ ≤ L →
      ∃ N, ∃ G : Partition L N D, ∀ (W : Site L → Gate Qubit) (i : Site L) (w : ℕ),
        NewBand.Whole G σ d w W i (K*(↑(L*L):ℝ)^2) lam (exp (-β))) :
    PhysicalSweep d := by
  have hK' := zero_lt_one.trans_le hK
  obtain ⟨c,hc,hu⟩ := uniform hD hl hb
  let C := max (3*K) (2*exp (c*L₀))
  have hC : 3*K ≤ C := le_max_left _ _
  refine ⟨C,c,by linarith only [hC,hK],hc,?_⟩
  intro L w σ γ hσ hw h₀ h₁ W i n M
  suffices h : ∀ B ⊆ windowOf w i, 0 < joint γ w i B (fun _ => 1) →
      joint γ w i B (NewBand.shift σ d w W i) / joint γ w i B (fun _ => 1) ≤ M from
    ⟨h,average h₀ h₁ h⟩
  intro B hB hm
  have hL : 1 ≤ L := by have := i.1.isLt; omega
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ L*L from Nat.mul_pos hL hL)
  have hn' : 1 ≤ n^2 := one_le_pow₀ hn
  have hw' : 4*w ≤ L := by omega
  unfold M
  by_cases hbig : L₀ ≤ L
  · obtain ⟨N,G,hG⟩ := hgrid hσ hbig
    have he := hu (hG W i w) hσ hd (hsize.trans hbig) hw' (by positivity) h₀ h₁ hB hm
    have hnL : (L:ℝ)^2 = n := by simp [n,pow_two]
    rw [hnL] at he
    refine he.trans (le_trans (b := (3*K)*n^2*(exp (-c*w)+exp (-c*(n*γ)))) ?_ ?_)
    · change K*n^2*(3*exp (-c*w)+exp (-c*(n*γ))) ≤ _
      linarith only [mul_pos (mul_pos hK' (zero_lt_one.trans_le hn')) (exp_pos (-c*(n*γ)))]
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hn')) (by positivity)
  · have hwD : (w:ℝ) ≤ L₀ := by exact_mod_cast (show w ≤ L₀ by omega)
    have he : 1 ≤ exp (c*L₀)*exp (-c*w) := by
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hwD hc.le]
    have htwo := joint_le (w := w) (i := i) (B := B) h₀ h₁ (shift_two σ d w W i)
    refine le_trans ((div_le_iff₀ hm).mpr (htwo.trans_eq (mul_comm _ _))) ?_
    calc
      (2:ℝ) ≤ 2*exp (c*L₀)*1*exp (-c*w) := by linarith only [he]
      _ ≤ C*n^2*(exp (-c*w)+exp (-c*(n*γ))) := by
        exact mul_le_mul (mul_le_mul (le_max_right _ _) hn' zero_le_one
          (by unfold C; positivity)) (le_add_of_nonneg_right (exp_pos _).le)
          (exp_pos _).le (by unfold C; positivity)

/-- S3: the fourth-root tiling with the asymptotic depth threshold. -/
theorem sweep (hd : Local.threshold ≤ d) : PhysicalSweep d := by
  let D := 40*d*CoarseGrid.K_of_d d
  have hd' := Local.depth_large hd
  have hK := CoarseGrid.K_of_d_pos (show 1 ≤ d by omega)
  have hD : 1 ≤ D := by unfold D; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb : 0 < NewSingle.beta d := by linarith only [NewSingle.beta_ge_two hd]
  refine of_tilings (K := 64) (by omega) hD le_rfl (by norm_num) (NewSingle.decay_pos hd) hb ?_
  intro L σ hσ hL
  exact ⟨_,_,fun W i w => NewBand.whole hσ (by omega) hd W i w⟩

/-- S9: transfer the full grouped pair exponent to the physical prefix.
Every intermediate reveal sees the same unread row labels. -/
theorem whole_of_sharp (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hp : GroupCost.SharpPairEstimate σ G d β) (W : Site L → Gate Qubit)
    (i : Site L) (w : ℕ) :
    NewBand.Whole G σ d w W i (144*exp 1*exp 1*(↑(L*L):ℝ)^2) (1 / D) (exp (-β)) := by
  intro B E P hB hP hdis hrow
  rw [← exp_nat_mul,mul_comm (P.card:ℝ)]
  refine NewSingle.whole_grid (E := E) (R := RouteReveal.separation G i)
    (K := 144*exp 1) (s := P.card) (b := β) (c := 1)
    hσ hL hd W hB G.positive (grid_bounds G).1 (by positivity) zero_le_one ?_ ?_
  · intro j hj
    refine le_trans ?_ (RouteReveal.radius_le G i j)
    have hg := oldOf_row_gap hj
    unfold WholeCost.radius CoarseGrid.natDist
    omega
  · intro j hj A hA hij hi hjA
    rw [(specialCov_transfer hσ hL hd W hjA i).2,
      GroupCost.meanResidual_singleton_eq_pairMean hij hi hjA,neg_one_mul]
    let S := insert i (insert j A)
    let u : ↥S := ⟨i,mem_insert_self _ _⟩
    let v : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    refine hp S u v _ (RouteReveal.span G i j) P hP ?_ Prod.fst (Or.inl rfl) hrow
    intro x hx hxP
    apply disjoint_left.mp (hdis _ hxP) (show x ∈ blockSites G (blockOf G x) from
      mem_filter.mpr ⟨mem_univ _,rfl⟩)
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_right _ hj
    · exact hA hx

/-- Explicit depth route, including d = 550. Use the aligned S9 tiling
before averaging the masks. An already averaged estimate would not by
itself justify conditioning on an individual physical window. -/
theorem sweep_550 (hd : 550 ≤ d) : PhysicalSweep d := by
  have hD := NewDepth.side_positive hd
  have hβ : 0 < ShellTransfer.beta (DepthProof.scale d) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (ShellTransfer.beta_ge (DepthProof.scale_ge hd))
  have hK : 1 ≤ 144*exp 1*exp 1 := by
    have he := one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) he) he
  refine of_tilings (by omega) hD (NewDepth.covers_bands hd) hK
    (show 0 < 1 / (ShellTransfer.groupSide d:ℝ) by positivity) hβ ?_
  intro L σ hσ hL
  obtain ⟨hbig,T,_,_,_,_,hp⟩ := NewDepth.geometry hσ hd hL
  exact ⟨_,ShellTransfer.asPartition hd T,whole_of_sharp hσ (by omega) (by omega) hp⟩

end
end Paper.ReleaseRows
