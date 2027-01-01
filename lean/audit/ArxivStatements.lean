import Paper

/-!
# Fixed statement types for the arXiv map

Every primary theorem is used with an explicit expected type, including
implicit parameters. Each example must elaborate with the imported proof
alone. The signatures are stored separately from the library. Changing a
hypothesis, quantifier or conclusion requires a review of this file.
For tests expanding the named predicates and testing boundary cases see
Contracts.lean. The label comments link shared results to all their uses.
-/
set_option autoImplicit false
noncomputable section

-- thm:main sm:thm:retained
namespace Paper.NewBasic
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents read first_exists)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    Z * log (↑(L*L) / ε) ≤ ↑(L*L) * γ → Actual d K T j B q σ L γ ε :=
  @Paper.NewBasic.theorem_one

end Paper.NewBasic

-- thm:main thm:main2 sm:thm:retained
namespace Paper.ArxivResults
open Real Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (C c : ℝ) (W : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < W ∧ 0 < Z ∧
      Results d C c W Z :=
  @Paper.ArxivResults.complete

end Paper.ArxivResults

-- thm:main thm:main2
namespace CoreReview
open Real MeasureTheory FinalLayer
open Paper Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ArxivFigure (order admissible)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < 1 → ∃ A : ℝ, 0 < A ∧
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → ∀ (he : 0 < ε), ε < 1 →
    (Z * log (↑(L*L)/ε) / ↑(L*L) ≤ γ ∨
     Z * log (2/ε) ≤ ↑(L*L)*γ ∨
     (ε ≤ ε₀ ∧ A * log (1/ε) ≤ ↑(L*L)*γ)) →
    ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
    ∀ o : Ensemble order L d → Service order L d, Service.Regular o →
    (∀ X, (o X).Model (embed X) γ T j) →
    let R := AccuracyInput.read b (first_exists hb he)
    let M := R.1
    let μ := productHaar (Index order L d)
    let err := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
      (state order L d (embed X))) (LabelWords.empirical (fun s : Tape L M =>
        (OperationalCost.run (o X) K M none s).1))
    Integrable err μ ∧ (∫ X, err X ∂μ) ≤ ε ∧
    ∀ X, ∀ s : Tape L M,
      (R.2:ℝ) + ((OperationalCost.run (o X) K M none s).2:ℝ) ≤
        3 * (40*(2/ε+1)^2 + B*(↑(L*L)+2/ε+1)^q) :=
  @CoreReview.main_results

end CoreReview

-- thm:main2
namespace Paper.NewSampler
open Real Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.NewBasic (Actual actual_of_binary)
open Paper.NewLogScale (coefficient)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    0 < coefficient Z ε ∧ coefficient Z ε * log (1/ε) = Z * log (2/ε) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
      coefficient Z ε * log (1/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε :=
  @Paper.NewSampler.fixed

end Paper.NewSampler

-- thm:main2
namespace Paper.NewSampler
open Real Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.NewLogScale (coefficient)
open Paper.SpecialUnitary (embed productHaar)
open Paper.AccuracyInput (Represents first_exists read)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ q : ℕ, ∀ ε : ℝ, ∀ he : 0 < ε, ε < 1 →
    ∃ A P : ℝ, 0 < A ∧ 0 < P ∧ A * log (1/ε) = Z * log (2/ε) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
    ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1), A * log (1/ε) / ↑(L*L) ≤ γ →
    ∀ (b : ℕ → Bool) (hb : Represents b ε) (o : Ensemble σ L d → Service σ L d),
    Service.Regular o → (∀ X, (o X).Model (embed X) γ T j) →
    let R := read b (first_exists hb he)
    let M := R.1
    let n := L*L
    let μ := productHaar (Index σ L d)
    let run := fun X (s : Tape L M) => OperationalCost.run (o X) K M none s
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
      (state σ L d (embed X))) (LabelWords.empirical (fun s => (run X s).1))
    request d n M ≤ digitFactor d Z * n ∧
    Fintype.card (Tape L M) = 2 ^ randomBits n M ∧
    randomBits n M ≤ 2 * digitFactor 0 Z * n^2 ∧
    (∀ s, Measurable (fun X => (run X s).1)) ∧
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧
    ∀ X s, (R.2 : ℝ) + ((run X s).2 : ℝ) ≤ P * (n : ℝ)^q :=
  @Paper.NewSampler.fixed_direct

end Paper.NewSampler

-- thm:main2
namespace Paper.NewLogScale
open Real Filter
open scoped Topology

example : ∀ {K : ℝ} {n : ℕ} (_ : 0 < K) (_ : 2 ≤ n) {E : Set ℝ}
    (_ : E ⊆ Set.Ioo (0:ℝ) 1),
    (∃ A : ℝ, 0 < A ∧ ∀ ε ∈ E, ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      A * log (1/ε) / n ≤ γ → CyclePrecision.Sufficient K n γ ε) ↔
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ ε ∈ E, ε ≤ a :=
  @Paper.NewLogScale.uniform_sufficient_iff

end Paper.NewLogScale

-- thm:main2
namespace Paper.UniformAccuracy
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (WidthConstant randomBits)
open Paper.AccuracyInput (Represents read first_exists)
open Paper.DepthGeometry (Cyclic)
open Paper.LabelWords (empirical empirical_fst empirical_equiv)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧
    ∀ T j : ℕ, Guarantee d K A k T j R ∧ ∃ B q D r : ℕ, Time d K A k T j B q D r :=
  @Paper.UniformAccuracy.theorem_two

end Paper.UniformAccuracy

-- thm:main2
namespace Paper.ReleaseUniform
open Real MeasureTheory
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents first_exists read)
open Paper.SpecialUnitary (productHaar)
open Paper.RouteCostModel (Call call_count)
open Paper.UniformAccuracy (FullTape)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧ Guarantee d K A k R :=
  @Paper.ReleaseUniform.theorem_two

end Paper.ReleaseUniform

-- cor:fixed
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ K : ℕ, ∃ D : ℝ, 0 < K ∧ 0 < D ∧ Sampling d K D ∧
      ∀ a b : ℝ, 0 < a → 0 < b → Confidence d K D a b :=
  @Paper.NewFixed.confidence

end Paper.NewFixed

-- cor:readout
namespace Paper.NewChannel
open Filter Topology Asymptotics Real
open Paper.ReviewBlockorder
open Paper.RouteNonunital (effective)
open Paper.DepthGeometry (Cyclic)
open Paper.OracleInput (randomBits)
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (embed productHaar)
open Paper.EffectSampler (SiteReply Tape)
open Paper.OracleInput (rows)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    (∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ), 1 ≤ L → ∀ (Φ : QMap) (h : CPTP Φ) (e : ℝ), 0 < e → e ≤ 1 →
      Z*log (2/e) / (↑(L*L):ℝ) ≤ effective h →
      AtRequest Φ σ L d K T j B q ⌈1/e⌉₊ e) ∧
    ∀ (T j : ℕ) (a : ℝ), 0 < a → ∃ b p : ℕ,
    ∀ (Φ : QMap) (h : CPTP Φ), Φ 1 ≠ 1 → ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let e := (n:ℝ)^(-a)
      let m := ⌈1/e⌉₊
      let w := rows L K (512*m)
      0 < e ∧ e ≤ 1 ∧ Z*log (2/e) / (n:ℝ) ≤ effective h ∧
      randomBits n (512*m) ≤ b*n^p ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (z : Ensemble σ L d → Entries σ L d) (r : ℕ → SiteReply),
        (∀ k x y u s, Measurable (fun S => (z S k x y u s).data)) →
        (∀ S, Known Φ (embed S) T j (z S) r) →
        let μ := productHaar (Index σ L d)
        let F := fun S => tv (measured Φ (state σ L d (embed S)))
          (output (inputs (z S) r) K m w)
        Integrable F μ ∧ (∫ S, F S ∂μ) ≤ e ∧
        ∀ S (s : Tape L m), (run (inputs (z S) r) K m w s).2 ≤ b*n^p :=
  @Paper.NewChannel.corollary

end Paper.NewChannel

-- cor:diagonal sm:obsprop
namespace Paper.NewObservable
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble)
open Paper.SpecialUnitary (productHaar embed)
open Paper.EffectSampler (Service Effects common)
open Paper.BasisTrace (rotated)
open Paper.EffectTableDepolarizing (Access)
open Paper.ArticleEvaluator (Evaluation Model)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ObservableCost (repetitions)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ Sampling d K Z ∧
      ∀ R ≥ 3*Z, Article.BinaryGuarantee d K R ∧ Estimating d K R :=
  @Paper.NewObservable.joint

end Paper.NewObservable

-- sm:thm:retained sm:depth-prop
namespace Paper.NewBounds
open Real MeasureTheory FinalLayer Finset Paper.Sampler
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.GroupAssembly
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Bounds σ d C c :=
  @Paper.NewBounds.joint

end Paper.NewBounds

-- sm:thm:retained
namespace Paper.NewBounds
open Real MeasureTheory FinalLayer Finset Paper.Sampler
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.GroupAssembly
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧
      OracleInput.WidthConstant C c K ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) ∧
      Article.ConstantExperiment d K Z ∧ Article.BinaryGuarantee d K Z ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Bounds σ d C c :=
  @Paper.NewBounds.shared

end Paper.NewBounds

-- sm:thm:retained
namespace Paper.NewSampler
open Real Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.NewBasic (Actual actual_of_binary)
open Paper.NewLogScale (coefficient)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      Z * log (2/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε :=
  @Paper.NewSampler.uniform

end Paper.NewSampler

-- sm:thm:retained
namespace CoreReview
open Real MeasureTheory FinalLayer
open Paper Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ArxivFigure (order admissible)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
    ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → 1 ≤ w → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
    let μ := productHaar (Index σ L d)
    let f := fun X => retainedTV σ L d w γ (embed X)
    let g := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed X))) (GroupAssembly.fillLaw w γ (1/2) (born σ L d (embed X)))
    let n : ℝ := ↑(L*L)
    let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
    let coarse := C * n^3 * (exp (-c*w) + exp (-c*(n*γ)))
    Integrable f μ ∧ Integrable g μ ∧
      ((∫ X, f X ∂μ) ≤ sharp ∧ (∫ X, g X ∂μ) ≤ sharp) ∧
      ((∫ X, f X ∂μ) ≤ coarse ∧ (∫ X, g X ∂μ) ≤ coarse) :=
  @CoreReview.both_bounds

end CoreReview

-- sm:exchange
namespace Paper.ArxivLocalInterface
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CircuitDisintegration (unifBool integral_unifBool)
open Paper.CycleCircuit.Reveal (joint determinant scaled)
open Paper.CycleCircuit.WalshCost (D exterior unionWeight lawMean)
open Paper.Sampler (marginalDist marginalOn condBitOn)
open Paper.RouteRectangles (Lcost Lcost_eq location)
open scoped Classical

example : ∀ {σ : ℕ → Fin 4} {L d K : ℕ} {F M : Finset (Site L)} {i j : ↥M}
    (_ : DepthGeometry.Cyclic σ) (_ : 4 ≤ d)
    (_ : 1 ≤ K) (R : Site L → Gate Qubit) (S : Index σ L d → SU4)
    (_ : M = insert i.val (insert j.val F)) (_ : i ≠ j)
    (_ : i.val ∉ F) (_ : j.val ∉ F) (z : ↥F → Bool)
    (g : Finset ↥M → ℝ)
    (_ : let block := fun x : ↥M => location L d K x.val
          ∀ A, block i ∈ A.image block → block j ∈ A.image block →
            linked touch (A.image block) (block i) (block j) → g A = 1),
    let p := measurement σ L d R S
    D (exterior (walsh (marginalDist p M)) (Sampler.restrict M (Sampler.pad F z)) i j)
      i j (unionWeight g) = determinant (scaled p F i.val j.val z) :=
  @Paper.ArxivLocalInterface.measurement_exchange

end Paper.ArxivLocalInterface

-- sm:local
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
open Paper.SpecialUnitary

example : ∀ {σ : ℕ → Fin 4} {L d r : ℕ} (_ : DepthGeometry.Cyclic σ) (_ : threshold ≤ d)
    (_ : 1 ≤ N_of_Ld L d) (B : Fin r → Box L d (K_of_d d))
    (_ : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit),
    Integrable (fun S => familyL1 B M (measurement σ L d W S))
      (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      ∏ i, (B i).scheduledAmplitude σ ∧
    (∏ i, (B i).scheduledAmplitude σ) ≤ ∏ i, boxCost (B i) :=
  @Paper.ReviewS8squareCyclic.fourth_root_family

end Paper.ReviewS8squareCyclic

-- aux:local-cut
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit Paper.ShellCut
open scoped Classical

example : ∀ {L d r : ℕ} (σ : ℕ → Fin 4)
    (M_sites : Finset (Site L))
    (V_rect A_star : Fin r → Finset (Site L))
    (hA_sub : ∀ i, A_star i ⊆ V_rect i)
    (hsep : ∀ i j : Fin r, i ≠ j → ∀ x ∈ V_rect i, ∀ y ∈ V_rect j, 2 * d < gridDist x y)
    (keep : Finset {x : Site L // x ∈ (univ.biUnion A_star) ∩ M_sites} → Prop),
    let V_union : Finset (Site L) := univ.biUnion V_rect
    let A_kept : Finset (Site L) := (univ.biUnion A_star) ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all : Finset (Fin (edges σ L d).length) :=
      univ.filter fun k => ∃ i : Fin r,
        inTerminalG (V_rect i) (Pstar (V_rect i) (A_star i) d) d
          (layerOf σ L d k) ((edges σ L d).get k)
    let gList_all : List (Fin (edges σ L d).length) :=
      (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (edges σ L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    let m_in : ((Fin (edges σ L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff (table σ L d M_sites) fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ₀ : Measure Ξ) (_ : IsProbabilityMeasure μ₀)
      (ψ_cond : Ξ → State (Site L)),
      (∀ ξ, normSqState (ψ_cond ξ) = 1) ∧
      (∀ x, Measurable (fun ξ => ψ_cond ξ x)) ∧
      let μ : Measure (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) :=
        μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
      let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
          Finset {x : Site L // x ∈ A_kept} → ℝ :=
        fun u S =>
          if keep S then
            (innerState (applyG u.2.1 (ψ_cond u.1))
              (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
          else 0
      FlipLaw μ b ∧
      avgNorm (flipMeasure σ L d M_sites) m_in = avgNorm μ b ∧
      (∑ S : Finset {x : Site L // x ∈ A_kept}, ∫ u, (b u S) ^ 2 ∂μ) =
        ∑ S ∈ univ.filter keep,
          ∫ ξ, (∫ U_G,
            ((innerState (applyG U_G (ψ_cond ξ))
              (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
            ∂circuitHaar ↥G_all) ∂μ₀ :=
  @Paper.ReviewSlideCyclic.terminal_disintegration

end Paper.ReviewSlideCyclic

-- aux:local-pauli
namespace Paper.ReviewSlideCyclic.Setup
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
open Paper.ShellCut
open scoped ComplexOrder
open Paper.ReviewSlide.Paths in

example : ∀ {σ : ℕ → Fin 4} {L d K r : ℕ} (S : Setup σ L d K r)
    (M : Finset (Site L)) (h : Nonempty S.cut.Wire)
    (a : S.cut.Pattern M) (q : Word S.cut.Wire),
    0 ≤ S.coeff M h a q ∧
    S.coeff M h a q ≤ ∑ H ∈ S.admissible h, S.weights h H * swapCoeff H q ∧
    (∑ H ∈ S.admissible h, S.weights h H * swapCoeff H q) ≤
      ∑ H, S.weights h H * swapCoeff H q :=
  @Paper.ReviewSlideCyclic.Setup.restricted_comparison

end Paper.ReviewSlideCyclic.Setup

-- aux:local-mass
namespace Paper.ReviewSlideCyclic.Setup
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
open Paper.ReviewSlide.Cut (weight weight_nonneg weight_sum)
open Projector (branch before Table)
open Paper.SpecialUnitary
open scoped ComplexOrder

example : ∀ {σ : ℕ → Fin 4} {L d K r : ℕ} (S : Setup σ L d K r) (_ : threshold ≤ d) (i : Fin r),
    let B := S.plan.box i
    log (B.scheduledMidpoint σ (B.scheduledSupport σ)) ≤
      (B.sites.card:ℝ) * exp (-(areaExponent d)) + 250000*(1+B.b*d*log (d:ℝ)) ∧
    (B.sites.card:ℝ) * exp (-(areaExponent d)) + 250000*(1+B.b*d*log (d:ℝ)) ≤
      280000*(1+B.b*d*log (d:ℝ)) :=
  @Paper.ReviewSlideCyclic.Setup.midpoint

end Paper.ReviewSlideCyclic.Setup

-- aux:local-cost
namespace Paper.ArxivLocalInterface
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.LocalGeometry
open Paper.CoarseGrid Paper.SwapScheduleConcrete Paper.FixedInterfaces
open Paper.ReviewSlide Paper.ReviewS8squareCyclic
open scoped Classical

example : ∀ {σ : ℕ → Fin 4} {L d K : ℕ} (B : Box L d K) (_ : DepthGeometry.Cyclic σ)
    (_ : Regime L d K) (U : Labels) (_ : U ⊆ B.allowed.image siteToPoint)
    {c : ℝ} (_ : c = 1/2304 ∨ c = 1/1152),
    B.scheduledRestricted σ U ≤ B.scheduledMidpoint σ U * (4/5:ℝ)^(c*d*B.k) :=
  @Paper.ArxivLocalInterface.constrained_mass

end Paper.ArxivLocalInterface

-- sm:defect
namespace Paper.ArxivDefect
open Finset MeasureTheory Real Filter FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.ReviewWhole.Variable (Width width)
open Paper.RouteRectangles (Lcost bitSum bit_normalization location)
open Paper.ArxivJoint (q prescribed fourth_entropy enlarged_width)
open scoped Classical

example : ∀ {L d : ℕ} {σ : ℕ → Fin 4} {M : Finset (Site L)}
    (_ : DepthGeometry.Cyclic σ) (_ : threshold ≤ d)
    (_ : 1 ≤ N_of_Ld L d) (R : Site L → Gate Qubit) {i j : ↥M} (_ : i ≠ j) (W : Labels),
    let g := fun p : SupportPair ↥M => ∏ v ∈ W,
      ShellJoint.flag (v ∈ ArxivPlanar.marks d (K_of_d d) (occupied p))
    let B := bitSum σ d R M i j g
    let C := Lcost σ d R M i j g
    let E := ∫ S, B S ∂productHaar (Index σ L d)
    Integrable B (productHaar (Index σ L d)) ∧ E = C / 4 ∧
      C ≤ 8 * exp (-(1/4608000:ℝ)*d*W.card) ∧ E ≤ 2 * exp (-(1/4608000:ℝ)*d*W.card) :=
  @Paper.ArxivDefect.fourth_root_joint

end Paper.ArxivDefect

-- aux:defect-rectangle
namespace Paper.ArxivBox
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.HaarMeasure Paper.CoarseGrid Paper.SpecialUnitary
open Paper.CycleCircuit.Local (threshold)
open Paper.ReviewSlide (Box boxL1 boxL1_eq)
open Filter

example : ∀ (ε : ℝ) (_ : 0 < ε),
    ∀ᶠ d : ℕ in atTop, ∀ L K : ℕ, d ≤ K^4 → 9*K^2 ≤ d → 1 ≤ ReviewSlide.count L d K →
      ∀ (S₁ S₂ : Labels) (v : Point),
        v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K S₁ S₂ →
        ∃ (copy : Bool) (B : Box L d K),
          B.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
          B.occupied = (if copy then S₂ else S₁) ∩ B.cells ∧
          ArxivRectangle.Branch (ReviewSlide.count L d K) K S₁ S₂ v copy B.cells B.k B.b ∧
          (B.b:ℝ)*log d / B.k ≤ ε ∧
          ∀ σ, DepthGeometry.Cyclic σ → ∀ (M : Finset (Site L)) (W : Site L → Gate Qubit),
            Integrable (fun S => boxL1 B M (measurement σ L d W S)) (productHaar (Index σ L d)) ∧
            (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
              exp (-(1/46080:ℝ)*d) :=
  @Paper.ArxivBox.auxiliary

end Paper.ArxivBox

-- aux:defect-pattern
namespace Paper.ArxivPattern
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.RouteRectangles
open Paper.CycleCircuit.WalshCost (productWeight)
open scoped Classical

example : ∀ {σ : ℕ → Fin 4} {L d : ℕ} {M : Finset (Site L)}
    (_ : DepthGeometry.Cyclic σ) (_ : 2 ≤ L) (_ : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (_ : i ≠ j) (K : ℕ) (U A B : Labels),
    Lcost σ d R M i j (fun p =>
      if (cells d K U p.1, cells d K U p.2) = (A, B) then 1 else 0) ≤
      8 * Real.sqrt (L1 σ d R M (indicator d K U A) * L1 σ d R M (indicator d K U B)) :=
  @Paper.ArxivPattern.joint_pattern

end Paper.ArxivPattern

-- sm:planar
namespace Paper.ArxivPlanar
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.CycleCircuit (blockGap blockGap_span)
open Paper.ReviewSlide (block)
open Paper.RouteBond (cut)
open Paper.RouteBond.Curve (center)
open Paper.RouteDual (Drawn Face)
open scoped Classical

example : ∀ {L d K : ℕ} {M : Finset (Site L)} {P : Labels}
    (_ : 1 ≤ d) (_ : 1 ≤ K) (_ : 1 ≤ ReviewSlide.count L d K)
    (_ : P ⊆ grid (ReviewSlide.count L d K)) (_ : ∀ x : ↥M, block L d K x.val ∉ P)
    (s : SupportPair ↥M) (i j : ↥M) (l : List Point),
    let n := ReviewSlide.count L d K
    let A := ArxivBoundaryMark.occupied n K (cells d K s.1) (cells d K s.2)
    let D := ArxivBoundaryMark.defects n K (cells d K s.1) (cells d K s.2)
    let u := block L d K i.val
    let v := block L d K j.val
    (∀ x ∈ u :: l, x ∈ A) → (u :: l).Chain' touch → (u :: l).getLast? = some v →
    largeEvent (blockGap u v) D ∨ ReviewWhole.allNear P D :=
  @Paper.ArxivPlanar.planar_pair

end Paper.ArxivPlanar

-- aux:path-boundary
namespace Paper.ArxivPlanar
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.CycleCircuit (blockGap blockGap_span)
open Paper.ReviewSlide (block)
open Paper.RouteBond (cut)
open Paper.RouteBond.Curve (center)
open Paper.RouteDual (Drawn Face)
open scoped Classical

example : ∀ {L d K : ℕ} {M : Finset (Site L)} {a b p : Point}
    (_ : 1 ≤ d) (_ : 1 ≤ K) (_ : 1 ≤ ReviewSlide.count L d K)
    (S : Finset ↥M) (_ : a ∈ blocks d K S) (_ : b ∈ blocks d K S)
    (_ : linked touch (blocks d K S) a b) (_ : p ∈ grid (ReviewSlide.count L d K))
    (_ : ∀ x : ↥M, block L d K x.val ≠ p),
    let n := ReviewSlide.count L d K
    let A := blocks d K S
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    let W := V.filter fun x => ∃ y ∈ U, side x y
    W ⊆ A ∩ marks d K S ∧ island touch W ∧
    ∃ (l : List RouteDual.Edge) (start : Face) (γ : Path (center start) (center start))
      (τ : RouteDual.Edge → unitInterval),
      Drawn n V γ l τ ∧ l.Nodup ∧ l.toFinset = cut n V ∧
      (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = W :=
  @Paper.ArxivPlanar.path_boundary

end Paper.ArxivPlanar

-- sm:one-loss
namespace Paper.RoutePrior
open Finset Real MeasureTheory
open FinalLayer hiding side
open Paper.Circuit Paper.BlockIteration Paper.CycleCircuit Paper.Sampler Paper.SpecialUnitary
open Paper.BandClosure
open Paper.DepthGeometry (Cyclic)

example : ∀ {M : ℕ} {r : ℝ} (_ : 0 < M) (_ : 0 < r) (_ : r < 1),
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {σ : ℕ → Fin 4} {L d : ℕ},
    Cyclic σ → 2 ≤ L → 4 ≤ d → ∀ (W : Site L → Gate Qubit)
      (B Y V E : Finset (Site L)) (i : Site L), Disjoint B Y → i ∉ Y →
    V ⊆ Y → E ⊆ Y \ V → 0 < V.card → V.card ≤ M →
    let ν := productHaar (Index σ L d)
    let g := fun U A => residualNorm (sumOut A (residualTable (measurement σ L d W U) B Y i))
    let one := fun U => (∑ v ∈ V, g U (insert v E)) / (V.card:ℝ)
    Integrable one ν ∧
      (∫ U, one U ∂ν) ≤ (1-η)*(∫ U, g U E ∂ν) + η/r*(∫ U, g U (E ∪ V) ∂ν) :=
  @Paper.RoutePrior.uniform_product_loss

end Paper.RoutePrior

-- sm:one-loss
namespace CoreReview
open Real MeasureTheory FinalLayer
open Paper Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ArxivFigure (order admissible)
open Paper.Sampler Finset

example : ∀ {M : ℕ} (_ : 0 < M) {r : ℝ} (_ : 0 < r) (_ : r < 1),
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
      (B Y E V : Finset (Site L)) (i : Site L),
    DepthGeometry.Cyclic σ → 2 ≤ L → 4 ≤ d → Disjoint Y B → i ∉ Y →
    V ⊆ Y → E ⊆ Y \ V → 0 < V.card → V.card ≤ M →
    let μ := productHaar (Index σ L d)
    let loss := fun D => ∫ X, after_loss σ d W B Y i D X ∂μ
    (∑ v ∈ V, loss (insert v E)) / (V.card : ℝ) ≤
      (1-η) * loss E + η/r * loss (E ∪ V) :=
  @CoreReview.single_qubit

end CoreReview

-- sm:thm:channel
namespace Paper.NewChannel
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.RouteNonunital (effective)
open Paper.OracleInput (WidthConstant)
open Paper.AccuracyInput (Represents read first_exists)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ),
      1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧ Guarantees d C c K Z :=
  @Paper.NewChannel.readout

end Paper.NewChannel

-- sm:cor:fixed
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents first_exists budget)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ K : ℕ, ∃ D : ℝ, 0 < K ∧ 0 < D ∧ Sampling d K D :=
  @Paper.NewFixed.sampling

end Paper.NewFixed

-- sm:obsprop
namespace Paper.NewObservable
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.ReviewBlockorder
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.EffectSampler (Service Tape)
open Paper.ArticleEvaluator (Evaluation Model execute Word)
open Paper.ObservableCost (repetitions)
open Paper.AccuracyInput (Represents first_exists)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ Physical d K Z ∧
      ∀ R ≥ 3*Z, Article.BinaryGuarantee d K R ∧ Estimating d K R :=
  @Paper.NewObservable.physical

end Paper.NewObservable

-- sm:uniformprop
namespace Paper.NewUniform
open Filter Topology Real Paper.AllToAll Paper.Circuit
open Paper.OperationalUniform (haarMean fixed_transfer noisy_transfer noisy_mean_eq)

example :
    ∃ C : ℝ, C = 100 ∧ 0 < C ∧
    ∀ (n d : ℕ) (ε : ℝ), Even n → 2 ≤ n → 0 < ε → ε < 1/2 → C * log ((n:ℝ)/ε) ≤ d →
    (∀ S : Finset (Fin n),
      let E₂ := haarMean d (fun ψ => fixedError S ψ ^ 2)
      4 * E₂ ≤ (1/2:ℝ)^S.card + ε^2 ∧
      (2 * (log (1/ε) / log 2) ≤ (S.card:ℝ) →
        haarMean d (fixedError S) ≤ √E₂ ∧ √E₂ ≤ ε / √2 ∧ ε / √2 ≤ ε)) ∧
    (∀ (γ : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
      let E₂ := haarMean d (fun ψ : State (Fin n) => noisyError h₀ h₁ ψ ^ 2)
      4 * E₂ ≤ (1-γ/2)^n + ε^2 ∧
      (4 * log (1/ε) ≤ n * γ →
        haarMean d (noisyError (V := Fin n) h₀ h₁) ≤ √E₂ ∧
        √E₂ ≤ ε / √2 ∧ ε / √2 ≤ ε)) :=
  @Paper.NewUniform.proposition

end Paper.NewUniform

-- sm:depth-prop
namespace Paper.LiteralScale
open Real
open Paper.BandClosure Paper.GroupCost
open Paper.DepthGeometry (Cyclic)
open Paper.GroupAssembly (Scale)
open Paper.ShellTransfer (Tiling NoSplit asPartition beta beta_eq beta_ge weight_eq
  cells cells_lower blocks enough_blocks partition_exists groups ell groupSide)
open Paper.ReviewMaskavg (kappa)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c :=
  @Paper.LiteralScale.uniform_scale

end Paper.LiteralScale

-- sm:depth-prop
namespace Paper.NewDepth
open Real Finset FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ShellTransfer
open Paper.DepthGeometry (Cyclic)
open Paper.GroupOrder (blockSites blockSites_card_bounds grid_bounds)

example : ∀ {d : ℕ}, 550 ≤ d →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (perm : Equiv.Perm (Fin 4)) (e : Fin 4),
      GroupAssembly.Scale (ending perm e d) d C c ∧
      ∀ L : ℕ, ((List.range d).map fun t => matchingEdges L (ending perm e d t)) =
        ((List.range (d-1)).map fun t => matchingEdges L (ending perm e d t)) ++
          [matchingEdges L (perm e)] :=
  @Paper.NewDepth.ending_scale

end Paper.NewDepth

end
