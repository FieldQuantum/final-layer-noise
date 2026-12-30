import Paper.DepthProofGenerated
import Paper.DepthCountPrecision
import Paper.ContourPressure

/-!
# The logarithmic forward identities with the unrounded contour pressure

The positive input mass and the positive transition law justify logarithms
at each stage. Here the baseline pressure is the analytic count formula,
before its certified upper rational rounding for schedule iteration.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real Paper.SwapScheduleConcrete
open Paper.DepthNumbers Paper.DepthCount Paper.DepthCount.Walk
open Paper.DepthGeometry (Cyclic Aligned disagreements)
open Paper.ContourShape (Chart)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {W : ℕ → Labels} {L : Layers} {n i c : ℕ}

theorem forward_positive (f : TestFn) (h : ∀ S, 0 < f S) (W : ℕ → Labels) (L : Layers)
    (i : ℕ) : 0 < forwardLaw W L i f := by
  have he (es : List Edge) (S : Labels) : 0 < evalList es f S := by
    induction es generalizing S with
    | nil => exact h _
    | cons e es ih =>
      rw [evalList,gateStep]
      split
      · exact ih _
      exact mul_pos (by norm_num) (add_pos (ih _) (ih _))
  have hg (p : List Point) (S : Labels) :
      0 < grow p (evalList (through L (i+1)) f) S := by
    induction p generalizing S with
    | nil => exact he _ _
    | cons x p ih =>
      rw [grow,newSite]
      exact mul_pos (by norm_num) (add_pos (ih _) (ih _))
  exact hg _ _

theorem weighted_pos (σ : ℕ → Fin 4) (W : ℕ → Labels) (L : Layers) (i : ℕ) :
    0 < weighted σ W L i := forward_positive _ (fun _ => exp_pos _) _ _ _

theorem interpolation_identity (t : Step) {θ : ℝ} (hθ : 0 < θ) (Φ u : ℝ) :
    (1 - eta t θ) * (κ:ℝ) * Φ - eta t θ * θ * u - (κ:ℝ) * (Φ-u) =
      eta t θ * (κ:ℝ) * (t.b * u - Φ) := by
  have hk := Paper.DepthProof.kappa_pos
  have he : eta t θ * (θ + (t.b:ℝ)*(κ:ℝ)) = (κ:ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [congrArg (fun z => z*u) he]

/-- The final pairing equals the unrestricted backward mass. At sites
where the output observable is the identity the overlap is retained. -/
theorem Front.split_identity (h : Front σ W L n) (U : Labels) :
    let V := W (n+1)
    ∑ S ∈ V.powerset, flowList V (through L (n+2)).reverse (seedPts V U) S =
      forwardLaw W L (n+1) (fun S => ∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S) := by
  intro V
  have he := h.proper le_rfl
  rw [forwardLaw,grow_toList_eq_sum,
    ← flowList_adjoint _ (fun e he' => ⟨(he e he').1,(he e he').2.1⟩),
    flowList_duality _ he]
  simp only [sum_seed_overlap_eq_one,mul_one]

  rfl

theorem Front.log_pressure (h : Front σ W L n) (hi : i ≤ n+1) {x B ℓ : ℝ} {A P J : ℕ}
    (hc : Scheduled c) (hx : 1 ≤ x) (hB : 0 ≤ B) (hl : 1320 ≤ ℓ)
    (hA : (A:ℝ) ≤ 487872000^2*x^4)
    (hP : (P:ℝ) ≤ 4*487872000*x^2 + B*ℓ) (hJ : (J:ℝ) ≤ 4+4*B)
    (chart : Chart (W i) A P J) (hw : island side (W i)) :
    log (forwardLaw W L i (fun S => exp (-(theta c + shift x) * disagreements (W i) S))) ≤
      pressureCost c + 35/100 * B * ℓ := by
  have hθ : 0 ≤ theta c := by unfold theta; positivity
  have hd : theta c ≤ theta c + shift x := le_add_of_nonneg_right (shift_nonneg hx)
  obtain ⟨a,ha,hf,hal,hpur⟩ := h.coefficients hi
  apply (log_le_iff_le_exp (forward_positive _ (fun _ => exp_pos _) _ _ _)).mpr
  rw [hf]
  apply (ContourSplit.pressure_exp hw hθ hd ha hal hpur).trans
  apply exp_le_exp.mpr
  have hl' : 0 ≤ ℓ := by linarith
  have hP' : (P:ℝ) ≤ (4*487872000 + B*ℓ)*x^2 := by
    rw [add_mul]
    exact hP.trans (add_le_add le_rfl (le_mul_of_one_le_right
      (mul_nonneg hB hl') (one_le_pow₀ hx)))
  have counts := ContourWalk.counts (m := σ i) chart (code_ge hc)
  have hs := counts.weighted hc hx hA hP' hJ (by norm_num) (by positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_left
    (ContourPressure.boundary_cost hc hl (pressure_bounds c hc).1) hB
  unfold pressureCost
  unfold theta at hs ⊢
  linarith only [hs,ht]


/-- The aligned logarithmic update before inserting any rounded value
of the pressure. The moment argument is restricted to the positive
coefficient support; zero coefficients have no probabilistic effect. -/
theorem Front.log_step (h : Front σ W L n) (hσ : Cyclic σ) (hi : i ≤ n) {θ Q : ℝ}
    (hθ : 0 < θ)
    (hp : log (forwardLaw W L i (fun S => exp (-θ * disagreements (W i) S))) ≤ Q) :
    log (weighted σ W L (i+1)) ≤ mix (kind σ i) θ (log (weighted σ W L i)) Q +
      364/1000 * (W (i+1) \ W i).card := by
  obtain ⟨a,ha,hf,hal,_⟩ := h.coefficients (by omega : i ≤ n+1)
  let t := (W i).powerset.filter fun S => 0 < a S
  have law (f : TestFn) : (∑ S ∈ t, a S * f S) = forwardLaw W L i f := by
    rw [hf]
    refine sum_subset (filter_subset _ _) ?_
    intro S hS hn
    have hle : a S ≤ 0 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hS,h⟩)
    rw [le_antisymm hle (ha S hS), zero_mul]
  have align : ∀ S ∈ t, Aligned (W i) S (σ i) :=
    fun S hS => hal S (mem_filter.mp hS).1 (mem_filter.mp hS).2
  have hnonneg : ∀ S ∈ t, 0 ≤ a S := fun _ hS => (mem_filter.mp hS).2.le
  have hpot := weighted_pos σ W L i
  have hpres := (log_le_iff_le_exp (forward_positive _ (fun _ => exp_pos _) _ _ _)).mp hp
  apply (log_le_iff_le_exp (weighted_pos _ _ _ _)).mpr
  refine forward_step (kind σ i) hθ hnonneg
    (Φ := potential σ i (W i)) (u := fun S => disagreements (W i) S)
    (fun S hS => potential_aligned hσ (align S hS)) ?_ ?_ ?_
  · rw [exp_log hpot]
    exact (law _).le
  · exact (law _).trans_le hpres
  · rw [weighted,h.law_step hi,← law]
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hnonneg S hS)
    exact growing_tilt hσ (h.layer _ (by omega)) (h.mono _ _ (by omega) (by omega))
      (mem_powerset.mp (mem_filter.mp hS).1) (align S hS)


theorem Front.log_first (h : Front σ W L n) :
    log (weighted σ W L 0) ≤ (log (4/3) + (κ:ℝ)) * (W 0).card := by
  apply (log_le_iff_le_exp (weighted_pos _ _ _ _)).mpr
  have g := h.layer 0 (by omega)
  have one (S : Labels) :
      evalList (L 0) (fun T => exp ((κ:ℝ)*potential σ 0 (W 0) T)) S ≤
        exp ((κ:ℝ)*(W 0).card) := by
    rw [(fair _).eval g.serial]
    have hs := (fair (L 0)).normal
    apply le_trans _ (mul_le_of_le_one_left (exp_pos _).le hs.le)
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((fair _).nonneg k)
    rw [loss,← exp_add,exp_le_exp]
    exact (add_le_of_nonpos_left (neg_nonpos.mpr
      (mul_nonneg (log_nonneg (by norm_num)) (Nat.cast_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left (potential_upper _ _ _ _) Paper.DepthProof.kappa_pos.le)
  rw [weighted,forwardLaw,through_succ,show through L 0 = [] from rfl,List.nil_append,
    grow_toList_eq_sum]
  apply (sum_le_sum (s := (W 0).powerset) (fun S _ => mul_le_mul_of_nonneg_left (one S)
    (show (0:ℝ) ≤ (2/3:ℝ)^(W 0).card by positivity))).trans
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
    ← mul_pow,add_mul,exp_add,mul_comm (log _),exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 4/3)]
  norm_num


theorem Front.log_last (h : Front σ W L n) :
    log (forwardLaw W L (n+1) (fun _ => 1)) ≤
      log (weighted σ W L n) + (W (n+1) \ W n).card * log (4/3) := by
  obtain ⟨a,ha,hf⟩ := generated_rep (h.generated (by omega : n ≤ n+1))
  apply (log_le_iff_le_exp (forward_positive _ (fun _ => zero_lt_one) _ _ _)).mpr
  rw [exp_add,exp_log (weighted_pos _ _ _ _),exp_nat_mul,exp_log (by norm_num : (0:ℝ)<4/3)]
  rw [h.law_step le_rfl,weighted,hf,hf,sum_mul]
  apply sum_le_sum
  intro S hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ha _ hs)
  have hw := h.mono n (n+1) (by omega) le_rfl
  let U := W (n+1) \ W n
  have hdis : Disjoint U S := disjoint_left.mpr fun _ hu hS =>
    (mem_sdiff.mp hu).2 (mem_powerset.mp hs hS)
  rw [grow_average _ hdis,mul_comm _ ((4/3:ℝ)^_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hY (Y : ↥U.powerset) : evalList (L (n+1)) (fun _ => 1) (S ∪ Y.val) ≤
      exp ((κ:ℝ)*potential σ n (W n) S) := by
    apply last_tilt (h.layer _ le_rfl) hw
    intro p hp
    simp only [mem_union]
    exact (or_iff_left (fun hy => (mem_sdiff.mp (mem_powerset.mp Y.property hy)).2 hp)).symm
  have hsum := sum_le_sum (s := univ) (fun Y _ =>
    mul_le_mul_of_nonneg_left (hY Y) (show (0:ℝ) ≤ (1/2:ℝ)^U.card by positivity))
  rwa [← sum_mul,ShellCut.Fresh.normal,one_mul] at hsum

end
end Paper.DepthProof
