import Paper.DepthProofTilt
import Paper.DepthProofPrice

/-!
# Reverse summation with the initial three layers and the terminal layer

The cost before layer two is zero. The second step pays for the change
since the first matching, and the third pays the remaining potential.
All subsequent interior steps use the actual cyclic matching estimate.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthGeometry Paper.DepthCount Paper.DepthNumbers Paper.SwapScheduleConcrete
open FinalLayer Finset Real
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {m : Fin 4} {i q : ℕ} {V W R S T : Labels} {es : List Edge}

theorem IsLayer.aligned_of_positive (g : IsLayer W m es) (hw : W ⊆ V)
    (hs : S ∈ V.powerset) (ht : T ∈ V.powerset) (hp : 0 < kernel V es S T) :
    Aligned W T m := by
  by_contra ha
  have hn (k : Coins es) : run es (coinAt es k) S ≠ T :=
    fun h => ha (h ▸ g.run_aligned (coinAt es k) S)
  rw [kernel_value (g.internal hw) hs ht, (fair es).eval g.serial] at hp
  simp [hn] at hp

theorem aligned_subset (hw : R ⊆ W) (ha : Aligned W T m) : Aligned R T m :=
  fun p hp hq => ha p (hw hp) (hw hq)

private theorem step_pay (g : IsLayer W m es) (S : Labels) (F : Labels → ℝ) (b : ℝ)
    (h : ∀ c, F (run es c S) ≤ b + 2 * charge es S) :
    evalList es (fun T => exp ((κ:ℝ) * F T)) S ≤ exp ((κ:ℝ) * b) := by
  rw [(fair es).eval g.serial]
  have hsum : exp ((κ:ℝ)*b) = ∑ k, coinWeight es k * exp ((κ:ℝ)*b) := by
    rw [← sum_mul, (fair es).normal, one_mul]
  rw [hsum]
  apply sum_le_sum
  intro k _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((fair es).nonneg k)
  rw [loss, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (h (coinAt es k)) Paper.DepthProof.kappa_pos.le,
    mul_le_mul_of_nonneg_right twice_kappa_lt.le (Nat.cast_nonneg (charge es S))]


private theorem initial_two (g : IsLayer W m es) (ha : Aligned R S (σ i)) :
    evalList es (fun T => exp ((κ:ℝ) * count R T (σ i))) S ≤ exp ((κ:ℝ)*0) := by
  apply step_pay g S (fun T => count R T (σ i)) 0
  intro c
  have h := g.serial.change_bound c S R (σ i)
  rw [count_aligned ha] at h
  linarith only [h, Nat.cast_nonneg (α := ℝ) (charge es S)]

private theorem phi_cost (t : Step) {a b c M N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hb : b ≤ N + M) (hc : c ≤ M) : t.phi a b c ≤ N + 2*M := by
  cases t <;> simp only [Step.phi] <;> linarith

private theorem initial_three (hσ : Cyclic σ) (g : IsLayer W m es)
    (ha : Aligned R S (σ i)) :
    evalList es (fun T => exp ((κ:ℝ) * potential σ (i+1) R T)) S ≤
      exp ((κ:ℝ)*count R S (σ (i+3))) := by
  apply step_pay g S (potential σ (i+1) R) _
  intro c
  unfold potential
  rw [show i+1+3 = i+4 by omega, CycleCircuit.period_four hσ]
  have h := g.serial.change_bound c S R (σ i)
  rw [count_aligned ha, zero_add] at h
  exact phi_cost _ (count_nonneg _ _ _) (count_nonneg _ _ _)
    (Nat.cast_nonneg _) (g.serial.change_bound c S R (σ (i+3))) h

def reversePotential (σ : ℕ → Fin 4) (R : Labels) (q i : ℕ) (S : Labels) : ℝ :=
  if i < 2 then 0 else if i = 2 then (κ:ℝ)*count R S (σ (i+3)) else
    if i < q then (κ:ℝ)*potential σ i R S else 0

def reverseCharge (R : Labels) (q i : ℕ) (S : Labels) : ℝ :=
  periodCharge q i (disagreements R S)

/-- The layer currently applied may include sites outside the monitored
core. Only the internal matching of the core is counted. -/
def CoreSweep (V R : Labels) (σ : ℕ → Fin 4) (es : Layers) (q : ℕ) : Prop :=
  ∀ i < q, ∃ W, R ⊆ W ∧ W ⊆ V ∧ IsLayer W (σ (i+1)) (es i)


namespace CoreSweep
variable {L : Layers}

theorem internal (h : CoreSweep V R σ L q) : ∀ i < q, Internal V (L i) := by
  intro i hi
  obtain ⟨_,_,hw,g⟩ := h i hi
  exact g.internal hw

theorem previous (h : CoreSweep V R σ L q) {i : ℕ} (hi : i < q) {P : ℕ → Labels}
    (hs : History V L i P) (hp : 0 < i) : Aligned R (P i) (σ i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨_,hr,hw,g⟩ := h j (by omega)
  exact aligned_subset hr (g.aligned_of_positive hw (hs.inside j (by omega))
    (hs.inside _ le_rfl) (hs.move j (by omega)))

theorem step (h : CoreSweep V R σ L q) (hσ : Cyclic σ) (hq : 7 < q)
    {i : ℕ} (hi : i < q) {P : ℕ → Labels} (hs : History V L i P) :
    evalList (L i) (fun T => exp (reversePotential σ R q (i+1) T)) (P i) ≤
      exp (reversePotential σ R q i (P i) - reverseCharge R q i (P i)) := by
  obtain ⟨W,hr,_,g⟩ := h i hi
  by_cases hz : i = 0
  · subst i
    norm_num [reversePotential,reverseCharge,periodCharge]
    exact evalList_le_one _ (fun _ => le_rfl) _
  have ha := h.previous hi hs (by omega)
  by_cases ho : i = 1
  · subst i
    have he := initial_two g ha
    rw [← CycleCircuit.period_four hσ 1] at he
    norm_num [reversePotential,reverseCharge,periodCharge] at he ⊢
    exact he
  by_cases ht : i = 2
  · subst i
    have h₃ : 3 < q := by omega
    norm_num [reversePotential,reverseCharge,periodCharge,h₃]
    exact initial_three hσ g ha
  have h₃ : 3 ≤ i := by omega
  by_cases hj : i+1 < q
  · simp only [reversePotential,reverseCharge,periodCharge, if_pos hi, if_pos hj,
      if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ i+1 < 2), if_neg ht,
      if_neg (by omega : i+1 ≠ 2), if_pos (And.intro h₃ hj), ← mul_sub]
    exact aligned_tilt hσ g hr ha
  · simp only [reversePotential,reverseCharge,periodCharge, if_pos hi, if_neg hj,
      if_neg (by omega : ¬ i < 2), if_neg (by omega : ¬ i+1 < 2), if_neg ht,
      if_neg (by omega : i+1 ≠ 2), if_neg (by omega : ¬(3 ≤ i ∧ i+1 < q)),
      sub_zero,exp_zero]
    exact last_tilt g hr (fun _ _ => Iff.rfl)


theorem path_tilt (h : CoreSweep V R σ L q) (hσ : Cyclic σ) (hq : 7 < q)
    {U : ℝ} (hu : 0 ≤ U) {a : Labels → ℝ} {good : Labels → Prop}
    (hf : ∀ P, History V L q P → 0 < a (P 0) → good (P q) →
      ∀ t, 3 ≤ t → t+4 < q → 4*U ≤
        ∑ j ∈ range 4, (disagreements R (P (t+j)):ℝ)) :
    PathTilt V L q a good (reversePotential σ R q) (reverseCharge R q)
      ((κ:ℝ)*((q:ℝ)-7)*U) := by
  refine ⟨h.internal, fun _ => rfl, ?_, fun _ hi _ hs _ => h.step hσ hq hi hs, ?_⟩
  · intro T
    simp [reversePotential, show ¬q < 2 by omega, show q ≠ 2 by omega]
  · intro P hp ha hg
    exact period_sum (u := fun i => disagreements R (P i)) hu hq (hf P hp ha hg)

end CoreSweep

def splitZ (V U : Labels) (L : Layers) (n : ℕ) : ℝ :=
  ∑ S ∈ V.powerset, flowList V (through L n) (seedPts V U) S

/-- One trajectory supplies the same output witness to every period. -/
def Periods (V R A J : Labels) (L : Layers) (d n q : ℕ)
    (allowed : Labels → Prop) (U : ℝ) : Prop :=
  ∀ S, History V L d S → S 0 ⊆ A \ J → ShellCut.Good d J allowed (S d) →
    ∀ t, 3 ≤ t → t+4 < q → 4*U ≤
      ∑ j ∈ range 4, (disagreements R (S (n+(t+j))):ℝ)


/-- The reverse estimate for the exact restricted swap law used in the
simultaneous shell cut. -/
theorem reverse_mass {A J : Labels} {L : Layers} {d n : ℕ} (hd : n+q=d)
    (hσ : Cyclic σ) (hs : CoreSweep V R σ (offset L n) q) (hq : 7 < q)
    (hi : ∀ i < n, Internal V (L i)) {U : ℝ} (hu : 0 ≤ U)
    {allowed : Labels → Prop} (hp : Periods V R A J L d n q allowed U) :
    ShellCut.mass d V A J (through L d) allowed ≤
      splitZ V (A \ J) L n * exp (-((κ:ℝ)*((q:ℝ)-7)*U)) := by
  subst d
  let a := seedPts V (A \ J)
  have ha : ∀ S ∈ V.powerset, 0 ≤ a S := fun _ _ => seedPts_nonneg _ _ _
  rw [ShellCut.mass, through_add, flowList_append]
  apply PathTilt.bound (F := reversePotential σ R q) (G := reverseCharge R q) _
    (flowList_nonneg _ ha)
  apply hs.path_tilt hσ hq hu
  intro P hP hpos hgood
  obtain ⟨S,hS,h₀,he⟩ := History.of_flow ha hi (hP.inside 0 (Nat.zero_le _)) hpos
  obtain ⟨T,hT,ht,hpfx⟩ := hS.append hP he
  have hsub : T 0 ⊆ A \ J := by
    rw [ht]
    by_contra hh
    simp [a,seedPts,hh] at h₀
  have hend : ShellCut.Good (n+q) J allowed (T (n+q)) := by rwa [hpfx]
  simpa only [hpfx] using hp T hT hsub hend

end
end Paper.DepthProof
