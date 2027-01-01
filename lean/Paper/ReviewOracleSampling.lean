import Paper.LiteralScale
import Paper.ArticleWindow
import Paper.CyclePrecisionWitness

/-!
# Supplement S1 from one set of constants

The sharp printed loss threshold bounds the Haar means of the two
executable laws. The masked law may obtain new gate entries after the
mask is revealed. The same constants also cover the literal ceiling
window when its integer value is supplied.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
open Paper.CycleCircuit Paper.CycleColumns Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (embed productHaar)
variable {V : Type} [Fintype V] [DecidableEq V]
variable {σ : ℕ → Fin 4} {L d K M T j : ℕ} {C c γ ε : ℝ}

theorem fair_fill (S : Finset V) (q : (↥(univ \ S) → Bool) → ℝ) (x : V → Bool) :
    push q (fillKernel (1/2) S) x =
      q (Paper.Sampler.restrict (univ \ S) x) * (1/2) ^ S.card := by
  let R := univ \ S
  have hu (z : ↥R → Bool) : agreeOn R (pad R z) x ↔ z = Paper.Sampler.restrict R x := by
    rw [agreeOn_pad_iff (Subset.refl R)]
    exact ⟨fun h => funext fun v => (h v).symm, by rintro rfl v; rfl⟩
  have hb (y : Bool) : bit (1/2) y = 1/2 := by cases y <;> norm_num [bit]
  unfold R at hu
  unfold push fillKernel
  simp only [hu,hb,prod_const,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    mem_univ,if_true]

theorem depolarizing_mixture (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ψ : State V) (x : V → Bool) :
    noisyBorn (depolarizingChannel γ h0 h1) ψ x =
      ∑ S : Finset V, γ^S.card * (1-γ)^(Fintype.card V - S.card) *
        (marginalDist (bornProb ψ) (univ \ S) (Paper.Sampler.restrict (univ \ S) x) *
          (1/2)^S.card) := by
  rw [SquareFar.noisyBorn_depolarizing,SquareFar.depol_mask_mixture,push]
  exact sum_congr rfl fun S _ => by
    rw [fair_fill,maskWeight,card_sdiff (subset_univ S),card_univ]

theorem masked_service (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hr : log (4*C/ε)/c ≤ ↑(L*L)*γ)
    {o : Finset (Site L) → Ensemble σ L d → Service σ L d}
    (ho : ∀ S, Service.RegularEntries (o S))
    (hs : ∀ S X, (o S X).Entries (embed X) T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S X => (o S X).loss K M S X
    let G := fun X => ∑ S, maskWeight γ S * F S X
    (∀ S, Integrable (F S) μ) ∧ Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε := by
  simp only [fun S X => (hs S X).loss_eq K M S]
  exact keptError_average h hK hL hγ hγ' hε hM hr
    (z := fun S X => (o S X).transcript M)
    (fun S => (ho S).measurable _) (fun S X => (hs S X).available _)

theorem filled_accuracy (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hk : 0 < K) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hM : 1 ≤ ε * M) (hr : log (4*C/ε)/c ≤ ↑(L*L)*γ) :
    Accuracy σ L d K M ε hγ hγ' :=
  ⟨majorant_mean h hK hk hL hγ hγ' hε hM (Or.inr hr),
    fun _ _ _ _ hs => actualError_le hγ hγ' K hs,
    fun _ _ _ => actualError_mean h hK hk hL hγ hγ' hε hM (Or.inr hr)⟩

/-- S1 with one choice of constants for all schedules and accuracies.
One polynomial bounds both the computable integer rule and the supplied
literal cutoff. Both actual output errors are taken
before averaging over circuits and the first also before averaging masks. -/
theorem sampling (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      (∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ → GroupAssembly.Scale σ d C c) ∧
      ∀ T j : ℕ, ∃ B q : ℕ,
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      let μ := productHaar (Index σ L d)
      let n := L*L
      let M := ⌈1/ε⌉₊
      let w := ArticleWindow.cutoff L C c ε
      let A := allowance d T j n M
      w ≤ rows L K M ∧ ArticleWindow.Guarantee σ L d K w M γ ε hγ hγ' ∧
      totalBudget d K A n M ≤ B*(n+M+1)^q ∧
      (∀ (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
        (∀ (R : Finset (Site L)) (s : KeptTape R M),
          o.timeRetained K M R s ≤ B*(n+M+1)^q) ∧
        (o.Model U γ T j → ∀ s : Tape L M, o.time K M s ≤ B*(n+M+1)^q)) ∧
      (∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
        (∀ S, Service.RegularEntries (o S)) →
        (∀ S X, (o S X).Entries (embed X) T j) →
        let F := fun X => ∑ S, maskWeight γ S * (o S X).loss K M S X
        Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε) ∧
      ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
        (∀ X, (o X).Model (embed X) γ T j) →
        let F := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
          (state σ L d (embed X))) ((o X).distribution K M)
        Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := width_constant hc C
  refine ⟨C,c,K,hC,hc,hk,H,?_⟩
  intro T j
  obtain ⟨B,q,ht⟩ := service_polynomial d K T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' hγ hγ' hr μ n M w A
  have hs := H hσ
  have hm : 1 ≤ ε * M := (inverse_parameter he he').1
  have hw := ArticleWindow.cutoff_le hs hK hL he hm
  have hw' : w ≤ L/4 ∨ w = L := by
    unfold w ArticleWindow.cutoff AdaptiveWindow.window
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  refine ⟨hw,ArticleWindow.admissible hs hL he hm hγ hγ' hr le_rfl hw' hw,ht n M,
    fun _ _ hu => ⟨fun R s => (hu.timeRetained_le K M R s).trans (ht n M),
      fun hv s => (hv.time_le hγ hγ' K M s).trans (ht n M)⟩,?_,?_⟩
  · exact fun _ ho hu => (masked_service hs hK hL hγ hγ' he hm hr ho hu).2
  · exact fun _ ho hu => (filled_accuracy hs hK hk hL hγ hγ' he hm hr).service_mean ho hu

end Paper.ReviewOracle
