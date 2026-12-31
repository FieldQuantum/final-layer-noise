import Paper
import Unconditional

/-! Type regression tests. Keep these statements separate from the proofs. A new
premise or weakened conclusion at a public entry point should fail this file. -/
set_option autoImplicit false
namespace Audit
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.MainTheorems
open Paper.AdaptiveWindow Paper.FixedCount Paper.FinitePrecision Paper.IntegerQuery Paper.Consequences

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
        let n := L * L
        let retainedErr :=
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S *
            tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
               (rowSampler (circuitBorn L d U) (univ \ S) w))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        let depolOutErr :=
          ∫ U, tv
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        depolOutErr ≤ retainedErr ∧
        retainedErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * γ →
          retainedErr ≤ ε / 2) :=
  concrete_theorem1_retained

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
        let n := L * L
        let channelErr :=
          ∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
          ∂circuitHaar (Fin (circuitEdges L d).length)
        (applyChannel N 1 ≠ 1 → 0 < gammaEff N) ∧
        channelErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * gammaEff N))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * gammaEff N →
          channelErr ≤ ε / 2) :=
  concrete_theorem2_channel

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / ε)⌉₊
          let b := coinBits (L * L) ε
          1 ≤ w ∧ w ≤ L / 4 ∧
            (∫ U, tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
              ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε :=
  eventual_nonunital

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L * L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let δ := ε / (↑n + 1)
        let z := K * log (↑n * (↑n + 1) / ε)
        let f := maskTV L d (window L z) (coinBits n δ)
        let μ := circuitHaar (Fin (circuitEdges L d).length)
        z ≤ k →
        uniformMean k (fun S => ∫ U, f S U ∂μ) ≤ ε ∧
          ∀ t : ℝ, 0 < t → uniformMean k (fun S => μ.real {U | t ≤ f S U}) ≤ ε / t :=
  concrete_fixed_count

/-- Check the finite experiment directly, without going through a probability alias. -/
example {L d : ℕ} (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => output U T w m b seed = z).card : ℝ) /
      Fintype.card (↥T → Fin (2 ^ b)) = (Paper.GatePrecision.rule U m b).law T w z :=
  output_law U T w m b z

example (u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
    Paper.FinitePrecision.normalize u v = 1 / 2 := by
  simp [Paper.FinitePrecision.normalize, max_eq_left hu, max_eq_left hv]

example {L : ℕ} (q : WindowRule L) (w : ℕ) (z : ↥(∅ : Finset (Site L)) → Bool) :
    q.law ∅ w z = 1 := by simp [WindowRule.law]

example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * countMass n 0 0 :=
  mode_mass (by norm_num) (by norm_num) (Nat.zero_le _) (by simp)

example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * countMass n 1 n :=
  mode_mass (by norm_num) le_rfl le_rfl (by simp)

example : tickets 5 0 0 = 16 ∧ tickets 5 1 2 = 10 ∧ tickets 5 1 0 = 32 := by decide

-- The historical failure and repaired witness at the very same parameters.
example : ¬ Nonempty (MarkedSweep 2 1) :=
  Paper.VacuityAudit.markedSweep_false le_rfl le_rfl

example : Nonempty (Paper.FixedInterfaces.StrictMarkedSweep 2 1) :=
  Paper.FixedInterfaces.strictMarkedSweep_inhabited (by decide) (by decide)

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / (ε / 2))⌉₊
          let b := coinBits (L * L) (ε / 2)
          let μ := circuitHaar (Fin (circuitEdges L d).length)
          1 ≤ w ∧ w ≤ L / 4 ∧ Integrable ((fun U : Gates L d => tv (noisyBorn N (circuitState L d U))
              (fill (down b (gammaEff N)) (down b (fillBias N))
                (seedLaw (Paper.FinitePrecision.rotated N U) w (L * L + b) b)))) μ ∧
            (∫ U, (fun U : Gates L d => tv (noisyBorn N (circuitState L d U))
              (fill (down b (gammaEff N)) (down b (fillBias N))
                (seedLaw (Paper.FinitePrecision.rotated N U) w (L * L + b) b))) U ∂μ) ≤ ε :=
  Paper.Readout.finite_nonunital

section
open Paper.SpecialUnitary

example (U : SU4) : U.val.val.det = 1 := det_one U
example : Nonempty SU4 := ⟨1⟩
example (L d : ℕ) : IsProbabilityMeasure
    (Measure.pi fun _ : Fin (circuitEdges L d).length => haarSU4) := by
  change IsProbabilityMeasure (productHaar (CircuitIndex L d))
  infer_instance

example (L b : ℕ) :
    Fintype.card ((Site L → Fin (2^b)) × (Site L → Fin (2^b))) = 2^(2*(L*L)*b) :=
  Paper.ReadoutSeeds.seed_card L b

example {L d b : ℕ} (U : Gates L d) (m w : ℕ) {g u : ℕ} (hg : g ≤ 2^b) (hu : u ≤ 2^b)
    (x : Site L → Bool) :
    ((univ.filter fun r : Paper.ReadoutSeeds.Seed L b =>
      Paper.ReadoutSeeds.simulate (Paper.ReadoutSeeds.table U m) w g u r = x).card : ℝ) /
      Fintype.card (Paper.ReadoutSeeds.Seed L b) =
        fill (g / (2:ℝ)^b) (u / (2:ℝ)^b) (seedLaw U w m b) x :=
  Paper.ReadoutSeeds.simulate_law U m w hg hu x

-- The actual finite experiment and the product distribution are expanded.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let z := K * log (↑n / (ε/2))
        let w := if ⌈z⌉₊ ≤ L/4 then ⌈z⌉₊ else L
        let b := ⌈log (4 * n / (ε/2)) / log 2⌉₊
        let μ := Measure.pi fun _ : Fin (circuitEdges L d).length => haarSU4
        let f := fun A : SpecialGates L d =>
          tv (noisyBorn N (circuitState L d (embed A))) (fun x =>
            ((univ.filter fun r => Paper.ReadoutSeeds.sample N w b (embed A) r = x).card : ℝ) /
              Fintype.card (Paper.ReadoutSeeds.Seed L b))
        z ≤ ↑n * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 3*ε/4 :=
  Paper.ReadoutSeeds.channel_bound

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ N : QubitChannel, applyChannel N 1 ≠ 1 → ∀ a : ℝ, 0 < a →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let n : ℝ := ↑(L * L)
          let ε := n ^ (-a)
          let z := K * log (n / (ε / 2))
          let w := window L z
          let b := coinBits (L * L) (ε / 2)
          let μ := productHaar (CircuitIndex L d)
          let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
            (Paper.ReadoutSeeds.law N w b (embed A))
          2 ≤ L ∧ w = ⌈z⌉₊ ∧ 1 ≤ w ∧ w ≤ L / 4 ∧ z ≤ n * gammaEff N ∧
            Integrable f μ ∧ (∫ A, f A ∂μ) ≤ n ^ (-a) :=
  Paper.InverseAccuracy.eventual_nonunital

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ a b : ℝ, 0 < a → 0 < b →
      ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ L k : ℕ, 2 ≤ L * L → k ≤ L * L →
        let n : ℝ := ↑(L * L)
        let δ := n ^ (-(a+b)) / min (n + 1) (2 * ↑k + 1)
        let w := window L (K * log (n / δ))
        let μ := productHaar (CircuitIndex L d)
        C * log n ≤ k →
        uniformMean k (fun S => μ.real {A | n ^ (-a) ≤
          maskTV L d w (coinBits (L*L) δ) S (embed A)}) ≤ n ^ (-b) :=
  Paper.LossCount.high_probability

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ),
        2 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        let z := K * log (↑(L*L) / (ε/2))
        let w := window L z
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv
          (fill γ (1/2) (Paper.Sampler.marginalDist
            (bornProb (applyAllSingles V (circuitState L d (embed A))))))
          (Paper.ProductBasis.law γ w b (Paper.ProductBasis.rotate V (embed A)))
        z ≤ ↑(L*L) * γ → Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 5*ε/8 :=
  Paper.ProductBasis.channel_bound

example (N : QubitChannel) {d : ℕ} (U : Gates 1 d) (b : ℕ) (a : ℤ) :
    tv (noisyBorn N (circuitState 1 d U)) (Paper.SingleQubit.law b a) =
      |(effect0 N 0 0).re - (min a.toNat (2^b) : ℕ) / (2 : ℝ)^b| :=
  Paper.SingleQubit.tv_eq N U b a

example : tickets 0 0 0 = 0 ∧ tickets 0 1 0 = 1 ∧ tickets 0 0 1 = 0 := by decide

example (n : ℕ) : 1 ≤ (2 * (↑(0:ℕ) : ℝ) + 1) * countMass n 0 0 :=
  Paper.LossCount.mode_lower (by norm_num) (by norm_num) (Nat.zero_le _) (by simp)

example (n : ℕ) : 1 ≤ (2 * (↑n : ℝ) + 1) * countMass n 1 n :=
  Paper.LossCount.mode_lower (by norm_num) le_rfl le_rfl (by simp)
end

section
open Paper.BandClosure
example (P : Parameters) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (L w : ℕ) (γ error : ℝ),
      Applicable P L w γ error →
      error ≤ C * (↑(L^2 : ℕ) * exp (-c*w) + exp (-c*(↑(L^2 : ℕ)*γ))) :=
  strong_S1 P

example {L d : ℕ} (hn : 0 < L * L) (w : ℕ) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Site L)) (U : Gates L d) :
    maskTV L d w (coinBits (L*L) ε) S U ≤
      tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
        (rowSampler (circuitBorn L d U) (univ \ S) w) + ε/2 :=
  Paper.RoundingBridge.maskTV_le hn w hε S U

example {R : Type*} [Semiring R] {D : ℕ → ℕ} (v : Fin (D 0) → R)
    (M : ∀ j, Fin (D j) → Fin (D (j+1)) → R) (n : ℕ) (u : Fin (D n) → R) :
    (Paper.Contraction.contract v M n u).2 =
      2 * ((∑ j ∈ range n, D j * D (j+1)) + D n) :=
  Paper.Contraction.contract_cost v M n u

example : (15/16 - Real.log 2) * 6000 - 5 * 2200 / 8 -
      Real.log 15 - 4 * Real.log 6000 > 5361/100 :=
  Paper.DepthNumbers.joint_exponent
end

section
open Paper.SpecialUnitary Paper.ObservableMean

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ) (f h : (Site L → Bool) → ℝ),
        2 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        (∀ x, |f x| ≤ 1) → (∀ x, |h x - f x| ≤ ε/2) →
        let z := K * log (↑(L*L) / (ε/2))
        let w := window L z
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A => roundedMAE
          (fill γ (1/2) (Paper.Sampler.marginalDist
            (bornProb (applyAllSingles V (circuitState L d (embed A))))))
          (Paper.ProductBasis.law γ w b (Paper.ProductBasis.rotate V (embed A))) f h ⌈4/ε^2⌉₊
        z ≤ ↑(L*L) * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ 3*ε :=
  Paper.ReadoutApplications.basis_mean

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (M : Site L → QubitChannel) (g ε : ℝ),
        2 ≤ L → g ∈ Set.Icc (0 : ℝ) 1 → (∀ i, g ≤ gammaEff (M i)) → 0 < ε → ε ≤ 1 →
        let n := L*L
        let z := K * log (↑n / ε)
        let w := window L z
        let b := coinBits n ε
        let μ := productHaar (CircuitIndex L d)
        let err := fun A => tv (hybridNoisyBorn M (circuitState L d (embed A)))
          (Paper.Heterogeneous.maskedLaw g (fun i => gammaEff (M i)) (fun i => fillBias (M i))
            (seedLaw (Paper.ProductBasis.rotate (fun i => eigenUnitary (M i)) (embed A)) w (n+b) b))
        z ≤ ↑n * g → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε :=
  Paper.ReadoutApplications.heterogeneous

-- The additive bridge itself needs no band data, even for zero width.
example {L d : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (N : QubitChannel) (w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let b := coinBits (L*L) (ε/2)
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
      (Paper.ReadoutSeeds.law N w b (embed A))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError L d w (gammaEff N) + ε/2 :=
  Paper.BandConsequences.channel_additive hd hL N w hε

open Paper.BandClosure
example {P : Parameters} {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → 4*w ≤ L → 0 ≤ γ → γ ≤ 1 →
      12 * (P.D : ℝ) ≤ L → sites L * exp (-P.lam/2*w) ≤ 1 →
      Nonempty (Inputs P L w γ (retainedError L d w γ))) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
        let n : ℝ := ↑(L*L)
        let w := window L (log (4*C*n/ε)/c)
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (Paper.ReadoutSeeds.law N w b (embed A))
        log (4*C/ε)/c ≤ n * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε :=
  Paper.BandConsequences.channel hd (P := P) h
end

section
open Paper.CoarseGrid Paper.CircuitDisintegration

example : ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀,
    let L := 32 * (20 * d * K_of_d d)
    let M := univ.filter fun x : Site L => (blockOf L d x).1 ≠ 0
    ∃ i j : ↥M, blockOf L d i.1 = (1,0) ∧ blockOf L d j.1 = (31,0) ∧
      pairMean (circuitFlipMeasure L d M)
        (fun u => Paper.CircuitDisintegration.marginalDist L d M u.1) Prod.snd i j < 1 :=
  Paper.ColumnPair.same_row_witness
end

section
open Paper.SpecialUnitary Paper.ObservableMean

-- Main text tolerances, with no extra log factors in the erasure thresholds.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (γ ε : ℝ), 2 ≤ L → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1), 0 < ε → ε ≤ 1 →
        let n := L * L
        let N := depolarizingChannel γ hγ hγ'
        let w := window L ((K/3) * log (↑n / (ε/2)))
        let b := coinBits n (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (Paper.ReadoutSeeds.law N w b (embed A))
        K * log (↑n / ε) ≤ ↑n * γ →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε :=
  Paper.Manuscript.depolarizing

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ) (f h : (Site L → Bool) → ℝ),
        2 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        (∀ x, |f x| ≤ 1) → (∀ x, |h x - f x| ≤ ε/6) →
        let n := L*L
        let w := window L ((K/3) * log (↑n / (ε/6)))
        let b := coinBits n (ε/6)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A => roundedMAE
          (fill γ (1/2) (Paper.Sampler.marginalDist
            (bornProb (applyAllSingles V (circuitState L d (embed A))))))
          (Paper.ProductBasis.law γ w b (Paper.ProductBasis.rotate V (embed A))) f h ⌈36/ε^2⌉₊
        K * log (↑n / ε) ≤ ↑n * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε :=
  Paper.Manuscript.observable
end

end Audit

/- The high-level checks below expose the order of quantifiers, actual
   Haar integrals, finite-bit service time and accuracy. -/
namespace AuditArticle
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (productHaar embed)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Sufficient)
open Paper.GroupAssembly (fillLaw)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
        let μ := productHaar (Index σ L d)
        let f := fun A => retainedTV σ L d w γ (embed A)
        let g := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ')
          (state σ L d (embed A))) (fillLaw w γ (1/2) (born σ L d (embed A)))
        let n : ℝ := ↑(L*L)
        let B := C * (n * exp (-c*w) + exp (-c*(n*γ)))
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ B ∧ Integrable g μ ∧ (∫ A, g A ∂μ) ≤ B :=
  Paper.DepthProof.retained hd

example {n : ℕ} {Z γ ε : ℝ} :
    Sufficient Z n γ ε ↔ Z*log (2/ε) ≤ (n:ℝ)*γ ∨ Z*log (n/ε)/n ≤ γ := Iff.rfl

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L : ℕ) (γ ε : ℝ),
      1 ≤ L → 0 < ε → ε ≤ 1 → Sufficient Z (L*L) γ ε →
      ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
      let M := ⌈1/ε⌉₊
      let μ := productHaar (Index σ L d)
      ∀ o : Ensemble σ L d → Paper.CyclePrecision.Service σ L d,
        Paper.CyclePrecision.Service.Regular o →
        (∀ X, (o X).Model (embed X) γ T j) →
        let err := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
          (state σ L d (embed X))) ((o X).distribution K M)
        Integrable err μ ∧ (∫ X, err X ∂μ) ≤ ε ∧
        ∀ X s, ((o X).time K M s : ℝ) ≤ B*(↑(L*L)+2/ε+1)^q := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.Article.main hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro σ hσ T j
  obtain ⟨B,q,h⟩ := H hσ T j
  refine ⟨B,q,?_⟩
  intro L γ ε hL he he' hr h₀ h₁ M μ o ho hm err
  obtain ⟨_,_,_,ht,hf⟩ := h L γ ε hL he he' hr h₀ h₁
  exact ⟨(hf o ho hm).1,(hf o ho hm).2,fun X => (ht X _ (hm X)).2⟩

example (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (K : ℕ) (Z a : ℝ), 0 < K ∧ 0 < Z ∧ 0 < a ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → Paper.CyclePrecision.OracleGuarantee σ 550 K Z) ∧
      ∀ n : ℕ, a ≤ n → 0 < a/n ∧ a/n ≤ 1 ∧ (n:ℝ)*(a/n) = a ∧ Sufficient Z n (a/n) ε :=
  Paper.Article.fixed_accuracy le_rfl he he'

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L k : ℕ), 1 ≤ L*L → k ≤ L*L →
      Z*(a+b+1) * log ↑(L*L) ≤ k →
      let n := L*L
      let J := ⌈a+b⌉₊
      let μ := productHaar (Index σ L d)
      ∀ o : Finset (Site L) → Ensemble σ L d → Paper.CyclePrecision.Service σ L d,
        (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
        Paper.FixedCount.uniformMean k (fun S => μ.real {X | (n:ℝ)^(-a) ≤
          (o S X).fixedTV K k 1 J S X}) ≤ (n:ℝ)^(-b) ∧
        ∀ S, S.card = k → ∀ X s, (o S X).timeFixed K k 1 J S s ≤ B*(n+1)^q := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.CyclePrecision.fixed_threshold hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro σ hσ a b ha hb T j
  obtain ⟨B,q,h⟩ := (H hσ).2 a b ha hb T j
  refine ⟨B,q,?_⟩
  intro L k hn hk hr n J μ o ho
  obtain ⟨_,_,_,ht,hf⟩ := h L k hn hk hr
  exact ⟨hf o ho,fun S hs X => (ht S X _ (ho S hs X)).2⟩



section
open Paper.EffectSampler (Service common Effects)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L : ℕ) [Nonempty (Site L)]
      (N : Site L → QubitChannel) (ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      Sufficient Z (L*L) (common N) ε →
      let m := ⌈1/ε⌉₊
      let μ := productHaar (Index σ L d)
      ∀ (a : Effects L) (o : Ensemble σ L d → Service σ L d), Service.Regular o →
        (∀ S, (o S).effects m = a) → (∀ S, (o S).Model (embed S) N T j) →
        let F := fun S => tv (Paper.EffectSampler.target N S) ((o S).distribution K m)
        Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
        ∀ S s, ((o S).time K m s : ℝ) ≤ B*(↑(L*L)+2/ε+1)^q := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.Article.readout hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro σ hσ T j
  obtain ⟨B,q,h⟩ := (H hσ).2.1 T j
  refine ⟨B,q,?_⟩
  intro L _ N ε hL he he' hr m μ a o ho ha hm F
  obtain ⟨_,_,_,ht,hf⟩ := h L N ε hL he he' hr a
  exact ⟨(hf o ho ha hm).1,(hf o ho ha hm).2,fun S => (ht S _ (hm S) (ha S)).2⟩
end

section
open Paper.EffectTableDepolarizing (Access)
open Paper.ArticleEvaluator (Evaluation Model execute error)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j P k : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ), 1 ≤ L → ∀ (γ ε : ℝ) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1), 0 < ε → ε ≤ 1 →
      Sufficient Z (L*L) γ ε →
      ∀ (V : Site L → Gate Qubit) (o : Ensemble σ L d → Access σ L d)
        (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
      Access.Regular o → (∀ S, (o S).Model (embed S) γ V T j) →
      (∀ x, |f x| ≤ 1) → Model g (L*L) P k f →
      let m := ⌈1/ε⌉₊
      let μ := productHaar (Index σ L d)
      let F := fun S => error (fun _ => depolarizingChannel γ h₀ h₁)
        V (state σ L d (embed S)) ((o S).run K (3*m)) f g (L*L) (3*m)
      Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
      ∀ S s, let y := execute (L*L) (3*m) ((o S).run K (3*m)) g s
             0 < y.1.2 ∧ y.2 ≤ B*(L*L+m+1)^q := by
  obtain ⟨K,Z,hK,hZ,H,_⟩ := Paper.Article.product_basis hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j P k
  obtain ⟨B,q,h⟩ := H T j P k
  refine ⟨B,q,?_⟩
  intro σ hσ L hL γ ε h₀ h₁ he he' hr V o f g ho hs hf hg m μ F
  obtain ⟨hw,hi,hm⟩ := h hσ L hL γ ε h₀ h₁ he he' hr V o f g ho hs hf hg
  exact ⟨hi,hm,fun S s => ⟨(hw S s).1,(hw S s).2.2.2.2⟩⟩
end

-- SM 124–138 and 2805–2807. The width is a literal ceiling with the full-history fallback.
section
open Paper.ArticleWindow (before after)
open Paper.CyclePrecision (Service)
open Paper.OracleInput (allowance)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → Paper.GroupAssembly.Scale σ d C c) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      ∀ {T j : ℕ} {o : Ensemble σ L d → Service σ L d}, Service.Regular o →
      (∀ X, (o X).Model (embed X) γ T j) →
      let M := ⌈1/ε⌉₊
      let w₀ := ⌈log (4*C*↑(L*L)/ε)/c⌉₊
      let w := if w₀ ≤ L/4 then w₀ else L
      let A := allowance d T j (L*L) M
      let μ := productHaar (Index σ L d)
      let F := fun X => ∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (born σ L d (embed X)) (univ \ S))
          (before A M w ((o X).transcript M) (univ \ S))
      let G := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
        (state σ L d (embed X))) (after A M w ((o X).transcript M) ((o X).scalar M))
      Paper.ArticleWindow.Guarantee σ L d K w M γ ε hγ hγ' ∧
        Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧ Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε :=
  Paper.ArticleWindow.literal_mean hd
end

-- SM 1982–1989. Fix a linear CPTP map before drawing the Haar circuit.
section
open Paper.ReviewBlockorder (QMap CPTP action outputEffect ideal measured Accurate)
open Paper.ArticleWindow (cutoff)
open Paper.ReviewBlockorder (amplify Entries Known inputs output run)
open Paper.EffectSampler (SiteReply)
open scoped ComplexOrder

example (Φ : QMap) :
    CPTP Φ ↔ (∀ X, (Φ X).trace = X.trace) ∧
      ∀ n X, X.PosSemidef → (amplify Φ n X).PosSemidef := Iff.rfl

example (Φ : QMap) (σ : ℕ → Fin 4) (L d K T j B q w : ℕ) (ε : ℝ) :
    Accurate Φ σ L d K T j B q w ε ↔
      let m := ⌈1/ε⌉₊
      ∀ (z : Ensemble σ L d → Entries σ L d) (a : ℕ → SiteReply),
        (∀ k x y u p, Measurable (fun S => (z S k x y u p).data)) →
        (∀ S, Known Φ (embed S) T j (z S) a) →
        let μ := productHaar (Index σ L d)
        let F := fun S => tv (measured Φ (state σ L d (embed S))) (output (inputs (z S) a) K m w)
        Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧ ∀ S s,
          ((run (inputs (z S) a) K m w s).2 : ℝ) ≤ (B:ℝ)*(↑(L*L)+2/ε+1)^q := Iff.rfl

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
    ∀ T j, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ {L : ℕ}, 1 ≤ L → ∀ Φ : QMap, CPTP Φ →
    ∃ N : QubitChannel, action N = Φ ∧ effect0 N = outputEffect Φ ∧
      let γ := 1 - (lamHi N - lamLo N)
      (Φ 1 ≠ 1 → 0 < γ) ∧
      (∀ w : ℕ, 1 ≤ w → w ≤ L/4 →
        (∫ S, tv (measured Φ (state σ L d (embed S))) (ideal N w S)
          ∂productHaar (Index σ L d)) ≤
          C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ)))) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → (L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*γ) →
      Accurate Φ σ L d K T j B q (cutoff L C c ε) ε ∧
      Accurate Φ σ L d K T j B q (Paper.OracleInput.rows L K (512*⌈1/ε⌉₊)) ε :=
  Paper.ReviewBlockorder.channel hd
end

-- SM 2019–2025. The fixed-count mean has no dependence on log n in its threshold.
section
open Paper.CyclePrecision (Service)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ (L k : ℕ) (ε : ℝ),
      1 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 → Z * log (2/ε) ≤ k →
      let M := ⌈1/ε⌉₊
      let μ := productHaar (Index σ L d)
      ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
        (∀ S, S.card = k → Service.RegularEntries (o S)) →
        (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
        let F := fun S X => tv (Paper.Sampler.marginalDist (born σ L d (embed X)) (univ \ S))
          ((o S X).fixedLaw K k M 0 S)
        (∀ S, S.card = k → Integrable (F S) μ) ∧
        (∑ S ∈ powersetCard k (univ : Finset (Site L)), ∫ X, F S X ∂μ) /
          (Fintype.card (Site L)).choose k ≤ ε ∧
        ∀ S, S.card = k → ∀ X s,
          ((o S X).timeFixed K k M 0 S s : ℝ) ≤ B*(↑(L*L)+2/ε+1)^q := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.CyclePrecision.fixed_threshold hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro σ hσ T j
  obtain ⟨B,q,h⟩ := (H hσ).1 T j
  refine ⟨B,q,?_⟩
  intro L k ε hL hk he he' hr M μ o ho hs F
  obtain ⟨_,_,_,ht,hf⟩ := h L k ε hL hk he he' hr
  exact ⟨(hf o ho hs).1,(hf o ho hs).2,fun S hS X => (ht S X _ (hs S hS X)).2⟩
end

-- SM 2098–2107. The same replies give TV at most ε and absolute estimation error at most 3ε.
section
open Paper.EffectSampler (Service Effects)
open Paper.BasisTrace (rotated)
open Paper.ArticleEvaluator (Evaluation Model execute error)
open Paper.Article (drawService)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j P k : ℕ, ∃ C q B b : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ L : ℕ, 1 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ [Nonempty (Site L)] (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
    Z * log (2/ε) ≤ ↑(L*L) *
      univ.inf' univ_nonempty (fun i => gammaEff (rotated N V i)) →
    ∀ (a : Effects L) (o : Ensemble σ L d → Service σ L d)
      (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    let m := ⌈1/ε⌉₊
    Service.Regular o → (∀ S, (o S).effects m = a) →
    (∀ S, (o S).Model (embed S) (rotated N V) T j) →
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    let F := fun S => tv (Paper.BasisTrace.law N V (ψ S)) ((o S).distribution K m)
    (∀ S s, (o S).time K m s ≤ C*(L*L+m+1)^q) ∧
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
    ((∀ x, |f x| ≤ 1) → Model g (L*L) P k f →
      let G := fun S => error N V (ψ S) (drawService (o S) K m) f g (L*L) m
      Integrable G μ ∧ (∫ S, G S ∂μ) ≤ 3*ε ∧
        ∀ S s, let y := execute (L*L) m (drawService (o S) K m) g s
               0 < y.1.2 ∧ y.2 ≤ B*(L*L+m+1)^b) := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.Article.observable_proposition hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j P k
  obtain ⟨C,q,B,b,h⟩ := H T j P k
  refine ⟨C,q,B,b,?_⟩
  intro σ hσ L hL ε he he' _ N V hr a o f g m ho ha hs μ ψ F
  obtain ⟨ht,hi,hf,hg⟩ := h hσ L hL ε he he' N V hr a o f g ho ha hs
  refine ⟨ht,hi,hf,?_⟩
  intro hu hv G
  obtain ⟨hw,hj,hm⟩ := hg hu hv
  exact ⟨hj,hm,fun S s => ⟨(hw S s).1,(hw S s).2.2.2.2⟩⟩
end

-- SM 2264–2279. Include both second moments as well as the two mean thresholds.
section
open Paper.AllToAll

example {n d : ℕ} {ε : ℝ} (heven : Even n) (hn : 2 ≤ n)
    (he : 0 < ε) (he' : ε < 1/2) (hd : 100 * log ((n:ℝ)/ε) ≤ d) :
    (∀ S : Finset (Fin n),
      4 * expectation d (fun ψ => fixedError S ψ ^ 2) ≤ (1/2 : ℝ)^S.card + ε^2 ∧
      (2 * (log (1/ε) / log 2) ≤ (S.card : ℝ) → expectation d (fixedError S) ≤ ε)) ∧
    (∀ (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1),
      4 * expectation d (fun ψ : State (Fin n) => noisyError h0 h1 ψ ^ 2) ≤
        (1-γ/2)^n + ε^2 ∧
      (4 * log (1/ε) ≤ n * γ → expectation d (noisyError (V := Fin n) h0 h1) ≤ ε)) :=
  uniform_sampling_log heven hn he he' hd
end

end AuditArticle

/- SM 124–138 and 2019–2025. Both estimates use the counting laws of
the binary programs, with the distance taken before Haar averaging. -/
namespace Audit32.oracle
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.Sampler Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.ArticleWindow (inputCost filled)
open Paper.OracleInput (adapt allowance bits)
open Paper.LabelWords (empirical)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
      (∀ X, (o X).Model (embed X) γ T j) →
      let n := L*L
      let M := ⌈1/ε⌉₊
      let w₀ := ⌈log (4*C*↑n/ε)/c⌉₊
      let w := if w₀ ≤ L/4 then w₀ else L
      let A := allowance d T j n M
      let μ := productHaar (Index σ L d)
      let z := fun X => (o X).transcript M
      let a := fun X => (o X).scalar M
      let keep := fun X R s => Paper.ArticleWindow.retained A M w (z X) R s
      let draw := fun X s => filled A M w (z X) (a X) s
      let F := fun X => ∑ S : Finset (Site L), γ^S.card * (1-γ)^(univ \ S).card *
        tv (marginalDist (born σ L d (embed X)) (univ \ S))
          (empirical (fun s => (keep X (univ \ S) s).1))
      let G := fun X => tv (noisyBorn (depolarizingChannel γ h0 h1)
        (state σ L d (embed X))) (empirical (fun s => (draw X s).1))
      Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧
      Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε ∧ (M:ℝ) ≤ 2/ε ∧
      (∀ X R s, inputCost A K M (z X) + (keep X R s).2 ≤ B*(n+M+1)^q) ∧
      ∀ X s, inputCost A K M (z X) + (A + (adapt A (bits n M) (a X)).2) +
        (draw X s).2 ≤ B*(n+M+1)^q := by
  obtain ⟨C,c,K,hC,hc,hK,_,H⟩ := Paper.ReviewOracle.sampling hd
  refine ⟨C,c,K,hC,hc,hK,?_⟩
  intro T j
  obtain ⟨B,q,h⟩ := H T j
  refine ⟨B,q,?_⟩
  intro σ hσ L γ ε hL he he' h0 h1 hr o ho hu n M w₀ w A μ z a keep draw F G
  obtain ⟨_,hw,ht,_⟩ := h hσ hL he he' h0 h1 hr
  obtain ⟨hi,hf,hj,hg⟩ := hw.service_mean ho hu
  exact ⟨hi,hf,hj,hg,(inverse_parameter he he').2,
    fun X R s => (((hw.2.2 X A (z X)).1 ((hu X).entries.available M)).2 R s).trans ht,
    fun X s => (((hw.2.2 X A (z X)).2 (a X) ((hu X).supplied M)).2 s).trans ht⟩

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L k : ℕ) (ε : ℝ), 1 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 →
      Z * log (2/ε) ≤ k →
      ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
      (∀ S, S.card = k → Service.RegularEntries (o S)) →
      (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
      let n := L*L
      let M := ⌈1/ε⌉₊
      let μ := productHaar (Index σ L d)
      let F := fun S X => tv (marginalDist (born σ L d (embed X)) (univ \ S))
        (empirical ((o S X).drawFixed K k M 0 S))
      (∀ S, S.card = k → Integrable (F S) μ) ∧
      (∑ S ∈ powersetCard k univ, ∫ X, F S X ∂μ) / n.choose k ≤ ε ∧
      ∀ S : Finset (Site L), S.card = k →
        Fintype.card (Service.FixedTape k M 0 S) =
          2^((n-k)*bits n (M*min (n+1) (2*k+1))) ∧
        ∀ X s, (o S X).timeFixed K k M 0 S s ≤ B*(n+M+1)^q := by
  obtain ⟨K,Z,hK,hZ,H⟩ := fixed_threshold hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j
  obtain ⟨B,q,ht⟩ := Service.polynomial_fixed d K T j 0
  refine ⟨B,q,?_⟩
  intro σ hσ L k ε hL hk he he' hr o ho hu n M μ F
  obtain ⟨_,_,h⟩ := (H hσ).1 T j
  obtain ⟨_,_,hs,_,hm⟩ := h L k ε hL hk he he' hr
  obtain ⟨hi,hf⟩ := hm o ho hu
  refine ⟨hi,?_,fun S hS => ⟨hs S hS,fun X => ht σ L k M _ _ hk (hu S hS X) S⟩⟩
  unfold Paper.FixedCount.uniformMean at hf
  rw [show Fintype.card (Site L) = n by simp [Site,n]] at hf
  exact hf

end Audit32.oracle

/- SM 544–546, 1323–1328 and 1350–1352. Physical component exchange,
   separation for two support sets, and the path-side boundary on the open grid. -/
namespace Audit32.depthgeom
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CycleCircuit.Reveal Paper.CycleCircuit.WalshCost
open Paper.RouteDual Paper.RouteBond.Curve unitInterval
open scoped Classical

-- The multiplier can be supplied on ordered pairs. Its only invariance
-- hypothesis concerns their union, with no positivity restriction.
example {L d : ℕ} (hd : 4 ≤ d) (W : Site L → Gate Qubit)
    (U : Index standard L d → SU4) (F M : Finset (Site L)) (i j : ↥M)
    (hM : M = insert i.val (insert j.val F)) (hij : i ≠ j)
    (hi : i.val ∉ F) (hj : j.val ∉ F) (z : ↥F → Bool)
    (g : SupportPair ↥M → ℝ)
    (hu : ∀ A B, A.1 ∪ A.2 = B.1 ∪ B.2 → g A = g B)
    (hg : let β := fun x : ↥M => coarseBlock L d x.val
          ∀ A, let Q := (A.1 ∪ A.2).image β
               β i ∈ Q → β j ∈ Q → linked touch Q (β i) (β j) → g A = 1) :
    let p := measurement standard L d W U
    let m := walsh (Paper.Sampler.marginalDist p M)
    let x := Paper.Sampler.restrict M (Paper.Sampler.pad F z)
    (∑ A : SupportPair ↥M, g A * m A.1 * m A.2 *
      character x (((A.1 ∪ A.2) \ (A.1 ∩ A.2)) ∩ (univ \ {i,j})) *
      walshSign i A.2 * (walshSign j A.2 - walshSign j A.1)) =
      determinant (scaled p F i.val j.val z) := by
  intro p m x
  let f := fun S : Finset ↥M => g (S,∅)
  have h : g = unionWeight f := funext fun A => hu A (A.1 ∪ A.2,∅) (by simp)
  rw [← WalshCost.expansion,h]
  apply Paper.ReviewBandchain.measurement_exchange hd W U hM hij hi hj z f
  intro β A
  simpa only [union_empty] using hg (A,∅)

-- The path can revisit a block. No row-separation premise on P is needed.
example {L n : ℕ} (A B : Finset (Site L)) (β : Site L → Point)
    (hβ : ∀ x ∈ A ∪ B, β x ∈ grid n) (a b : Point) (π : List Point)
    (ha : a ∈ π) (hb : b ∈ π) (hc : π.Chain' touch)
    (ho : ∀ x ∈ π, x ∈ (A ∪ B).image β)
    (P : Finset Point) (hp : P ⊆ grid n \ (A ∪ B).image β) :
    let Q := (A ∪ B).image β
    let D := Q.filter fun x => ∃ y ∈ grid n, side x y ∧ y ∉ Q
    let gap := fun x y : Point => max (Nat.dist x.1 y.1) (Nat.dist x.2 y.2)
    (∃ W ⊆ D, island touch W ∧ gap a b ≤ W.card) ∨
      ∀ p ∈ P, ∃ W ⊆ D, island touch W ∧ ∃ x ∈ W, gap p x ≤ W.card := by
  intro Q D gap
  have hs : Q ⊆ grid n := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hβ _ hu
  have hi := chain_island (List.ne_nil_of_mem ha) hc
  have hl := hi.2 a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb)
  have hm : markedBoundary (grid n) Q D := fun _ hx y hy hxy =>
    mem_filter.mpr ⟨hx,y,(mem_sdiff.mp hy).1,hxy,(mem_sdiff.mp hy).2⟩
  exact Paper.RouteDual.planar (ho _ ha) (ho _ hb) hs
    (linked_mono hl (fun _ h => ho _ (List.mem_toFinset.mp h))) (blockGap_span a b) hp hm

-- The two searches select W. Every pair of W vertices is joined by
-- an eight-path, and the inside endpoints of the dual traversal exhaust W.
example {n : ℕ} (Q : Finset Point) (hQ : Q ⊆ grid n) (a b p : Point)
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : linked touch Q a b) (hp : p ∈ grid n \ Q) :
    let U := piece side (grid n \ Q) p
    let V := piece touch (grid n \ U) a
    let W := V.filter fun x => ∃ y ∈ U, side x y
    W.Nonempty ∧ (∀ x ∈ W, x ∈ Q ∧ ∃ y ∈ grid n, side x y ∧ y ∉ Q) ∧
      (∀ x ∈ W, ∀ y ∈ W, ∃ t, Paper.RouteBond.SimplePath touch W x y t) ∧
      ∃ (q : Face) (l : List Paper.RouteDual.Edge) (γ : Path (center q) (center q)) (τ : Paper.RouteDual.Edge → I),
        l.Nodup ∧ l.toFinset = Paper.RouteBond.cut n V ∧ Drawn n V γ l τ ∧
        (l.map Prod.fst).Chain' touch ∧ (l.map Prod.fst).toFinset = W := by
  intro U V W
  let D := Q.filter fun x => ∃ y ∈ grid n, side x y ∧ y ∉ Q
  have hm : markedBoundary (grid n) Q D := fun _ hx y hy hxy =>
    mem_filter.mpr ⟨hx,y,(mem_sdiff.mp hy).1,hxy,(mem_sdiff.mp hy).2⟩
  obtain ⟨hd,hi,q,l,_,γ,τ,_,_,hn,hl,_,_,_,_,hg,ht,he⟩ :=
    path_boundary_curve ha hb hQ hab hp hm
  exact ⟨hi.1,fun _ hx => mem_filter.mp (hd hx),
    fun _ hx _ hy => Paper.RouteBond.simple_path touch_symm (hi.2 _ hx _ hy) hy,
    q,l,γ,τ,hn,hl,hg,ht,he⟩

end Audit32.depthgeom

/- SM 1684–1693, 1710, 1791–1826. Fix the size cap and ratio before
choosing either the circuit and its history or the response function. -/
namespace Audit32.Depthcount
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.SpecialUnitary Paper.CycleCircuit
open Paper.ReviewMaskavg.Surface (Sphere)

/-- Absolute values come after summing out all prior losses. The uniform
site average is independent of the special-unitary Haar gates. -/
example (M : ℕ) (r : ℝ) (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ (σ : ℕ → Fin 4) (L d : ℕ) (R : Site L → Gate Qubit)
        (B Y E V : Finset (Site L)) (i : Site L),
        Paper.DepthGeometry.Cyclic σ → 2 ≤ L → 4 ≤ d → Disjoint B Y → i ∉ Y →
        V ⊆ Y \ E → 0 < V.card → V.card ≤ M →
        let μ := Measure.pi (fun _ : Index σ L d => haarSU4)
        let F := fun (D : Finset (Site L)) (U : Index σ L d → SU4) =>
          let p := bornProb (applyAllSingles R (state σ L d (embed U)))
          ∑ b, ∑ y, |sumOut D (residualTable p B Y i) b y|
        (∀ D, Integrable (F D) μ) ∧
          (∑ v ∈ V, ∫ U, F (insert v E) U ∂μ) / (V.card : ℝ) ≤
            (1-η) * (∫ U, F E U ∂μ) + η/r * (∫ U, F (E ∪ V) U ∂μ) := by
  obtain ⟨η,hη,hη',h⟩ := Paper.CycleCircuit.uniform_special_prior_loss hM hr hr'
  refine ⟨η,hη,hη',?_⟩
  intro σ L d R B Y E V i hσ hL hd hBY hi hV hv hM' μ F
  have he (D : Finset (Site L)) : F D = fun U =>
      spinCost B (Y \ D) i (bornProb (applyAllSingles R (state σ L d (embed U)))) :=
    funext fun _ => Paper.BlockDeletion.sumOut_eq_spin (bornProb_nonneg _) hBY D i
  simp only [he]
  exact ⟨fun _ => (Paper.CycleCircuit.specialSpin_transfer hσ hL hd R
      (hBY.mono_right sdiff_subset) i).1, h σ L d R B Y E V i hσ hL hd hBY.symm hi hV hv hM'⟩

/-- A common gap for all separately affine real responses on the product
of Euclidean unit spheres with normalized surface area, including f = 0. -/
example (M : ℕ) (r : ℝ) (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    let ν : Measure Sphere := (ENNReal.ofReal (4 * Real.pi))⁻¹ •
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ M →
      ∀ f : (Fin ℓ → Sphere) → ℝ,
        (∀ (j : Fin ℓ) (x : Fin ℓ → Sphere), ∃ (a : ℝ) (b : Fin 3 → ℝ),
          ∀ u : Sphere, f (Function.update x j u) = a + ∑ t, b t * u.val t) →
        let μ := Measure.pi (fun _ : Fin ℓ => ν)
        let A := ∫ x, |f x| ∂μ
        let B := (∑ j : Fin ℓ, ∫ x, |∫ u, f (Function.update x j u) ∂ν| ∂μ) / (ℓ : ℝ)
        let D := |∫ x, f x ∂μ|
        (D ≤ r*A → B ≤ (1-η)*A) ∧ B ≤ (1-η)*A + η/r*D :=
  Paper.ReviewMaskavg.Surface.uniform_sphere hM hr hr'

end Audit32.Depthcount

/- SM 641–648 and 800–802. The record is common to all boxes. The input
state in the coefficient estimate may be entangled across every box. -/
namespace Audit32.slide
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary Paper.CycleCircuit
open Paper.ReviewSlide Paper.ReviewSlideCyclic Paper.SwapScheduleConcrete
open Paper.ReviewSlide.Cut (weight joint conditional Represents pull)
open Paper.ReviewSlideCyclic.Projector
open Paper.ShellCut (Register jointPauli)
open scoped Classical ComplexOrder

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

-- The norm identity holds for each physical gate table, even before Haar averaging.
example (P : Plan L d K r) (M : Finset (Site L)) (W : Site L → Gate Qubit)
    (G : Index σ L d → SU4) :
    let ψ := applyAllSingles W (state σ L d (embed G))
    let E := M \ P.region
    let R := P.allowed ∩ M
    familyL1 P.box M (measurement σ L d W G) =
      ∑ e, weight E e ψ * Slice.mean (univ.filter (P.keep M))
        (fun z => joint E e R z ψ / weight E e ψ) := by
  intro ψ E R
  rw [← P.projectionL1_eq]
  exact Record.born_weights P M ψ

-- The exterior and terminal draws have product law. The same exterior
-- weight and conditional state work for every fresh terminal table.
example (S : Setup σ L d K r) (M : Finset (Site L)) :
    let E := M \ S.plan.region
    let R := S.plan.allowed ∩ M
    let μ := circuitHaar (Index σ L d)
    MeasurePreserving (fun t : Draw σ L d => (external S.cut t, completed S.cut t))
      (circuitHaar (Index σ L d ⊕ Index σ L d)) (μ.prod μ) ∧
    (∀ t : Draw σ L d, ∀ e : ↥E → Bool,
      weight E e (state σ L d (original t)) = weight E e (before S.cut E (external S.cut t)) ∧
      ∀ z, joint E e R z (state σ L d (original t)) =
        joint E e R z (after S.cut E (external S.cut t) (completed S.cut t))) ∧
    ∀ U : Table σ L d, ∀ e : ↥E → Bool, 0 < weight E e (before S.cut E U) →
      let ρ := conditional S.plan.region E e (before S.cut E U)
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ G : Table σ L d,
        ∃ A : (↥R → Bool) → Mat (Config ↥S.plan.region),
          (∀ z, Represents S.plan.region (pull (gates S.cut.indices G) R z) (A z)) ∧
          ∀ z, ((joint E e R z (after S.cut E U G) / weight E e (before S.cut E U) : ℝ) : ℂ)
            = (ρ * A z).trace := by
  intro E R μ
  have he : Disjoint E S.cut.region := disjoint_sdiff_self_left
  have hr : R ⊆ S.cut.allowed := inter_subset_left
  refine ⟨independent S.cut, fun t e => ⟨record S.cut t he e, replacement S.cut t he e hr⟩, ?_⟩
  intro U e hp ρ
  have h := Paper.ReviewSlide.Cut.conditional_state S.plan.region E e (before S.cut E U) hp
  exact ⟨h.1,h.2,fun G => (branch_trace S.cut E R he hr e U G hp).2.2⟩

-- Every coefficient is bounded with the actual distance-d test imposed on
-- each interior occupied cell. The word and the idle pattern are arbitrary.
example (S : Setup σ L d K r) (hr : 0 < r) (M : Finset (Site L)) :
    let admissible := univ.filter fun H : Finset S.cut.Wire =>
      ∀ i, (S.plan.box i).reaches ((sectionOf S.tag H i).val.image S.cut.point)
    ∃ h : Nonempty S.cut.Wire, ∀ (a : S.cut.Pattern M) (q : Word S.cut.Wire),
      0 ≤ S.coeff M h a q ∧ S.coeff M h a q ≤
        ∑ H ∈ admissible, S.weights h H *
          (if wordSupport q ⊆ H then (1/2:ℝ)^H.card else 0) := by
  intro admissible
  have h := S.wire_nonempty ⟨0,hr⟩
  refine ⟨h,fun a q => ?_⟩
  obtain ⟨hn,hb,_⟩ := S.restricted_comparison M h a q
  simp_rw [Paper.ShellCut.coeff_indicator] at hb
  refine ⟨hn,hb.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)⟩
  · intro H hH
    unfold Setup.admissible at hH
    have hm : sectionOf S.tag H ∈ goodChoices (S.allowedPieces h) := (mem_filter.mp hH).2
    have extract {F : Fin r → Type} [∀ i, Fintype (F i)]
        (A : ∀ i, Finset (F i)) (f : ∀ i, F i) (hf : f ∈ goodChoices A) :
        ∀ i, f i ∈ A i := by
      rw [goodChoices, mem_filter] at hf
      exact hf.2
    have ha := extract (S.allowedPieces h) (sectionOf S.tag H) hm
    refine mem_filter.mpr ⟨mem_univ H, fun i => ?_⟩
    exact S.permitted_reach h i (sectionOf S.tag H i) (ha i)
  · intro H _ _
    exact mul_nonneg (Paper.ShellCut.flow_nonneg S.cut.relaxedSites (S.cut.edge h)
      S.cut.activeList.length H) (by split_ifs <;> positivity)

-- The idle cost uses occupied sites only. A single trace on the joint
-- register appears inside the square, with no product-state premise.
example (S : Setup σ L d K r) (hr : 0 < r) (M : Finset (Site L)) :
    let J := fun i => (S.plan.box i).allowed ∩ (S.plan.box i).scheduledIdle σ
    let mass := fun i =>
      let B := S.plan.box i
      ∑ H ∈ B.points.powerset.filter B.reaches,
        flowList B.points (B.scheduledSequence σ) (seedPts B.points (B.scheduledSupport σ)) H
    (∀ i, (J i).card ≤ 1060 * (S.plan.box i).b * d) ∧
    ∃ h : Nonempty S.cut.Wire, ∀ ρ : Mat (Register S.cut.Wire S.cut.Aux),
      ρ.PosSemidef → ρ.trace = 1 →
        (∑ a : S.cut.Pattern M, ∑ q, S.coeff M h a q *
          (ρ * jointPauli q (S.cut.sign M a)).trace.re ^ 2) ≤
          ∏ i, (2:ℝ)^(J i).card * mass i := by
  intro J mass
  have h := S.wire_nonempty ⟨0,hr⟩
  exact ⟨fun i => (S.plan.box i).scheduledJ_le S.cyclic S.plan.regime,
    h,fun _ hρ ht => S.mixed_input M h hρ ht⟩

end Audit32.slide

/-! SM 227–308. Binary columns, normalization, the retained sweep and full access charges. -/
namespace Audit32.tensorlocal
open Finset FinalLayer Paper Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.CycleColumns Paper.CyclePrecision Paper.TensorCost
open Paper.OracleInput (bits gateBits cone rows)
open Paper.ReadoutSeeds (context)

variable {σ : ℕ → Fin 4} {L d A M w : ℕ} {ε : ℝ} {U : Gates σ L d} {z : Raw σ L d}

/-- Every column is computed from the supplied dyadics. The same code and width
give a joint probability and a bit bound for every prefix and either bit. -/
example (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (ha : ∀ k, OracleInput.ValidCode (gateBits L d M+2) (U k) (z k))
    (hs : ∀ k, OracleInput.EncodedCode A (z k)) (T : Finset (Site L)) (hw : w ≤ L)
    (i : Site L) (x : Site L → Bool) (s : Bool) :
    let r := gateBits L d M
    let b := bits (L*L) M
    let W := digitsIn L d r b
    let ls := (stage (wire A M z)).1
    let B := context T w i
    let tab := cone ls B i
    let y := bitEvent W ls T w i x s
    tab.length = d ∧ EventFits tab.get B w i x s r b ∧
    (∀ j < L, ∀ a c,
      let P := digitsIn L tab.length r b
      let q := bitKernel tab.get B w i x s P j a c
      q.1 = TensorChain.kernel tab.get B w i x s j a c ∧
      q.2 ≤ (TensorChain.chargedKernel tab.get B w i x s j a c).2 * (16384*(P+1)^2)) ∧
    ‖(FinitePrecision.joint (born σ L d U) (retainedWindow T w i) i x s : ℂ) -
      (y.1 : ℂ) / 2^TensorChain.eventExponent ls r T w i‖ ≤ ε / (8 * ↑(L*L) * 2^(L*L)) ∧
    y.2 ≤ 2^28*(L+d+1)^8*(4^((d+1)*min L (w+2*d+1))+1)^2*(width L d r b+1)^2 := by
  intro r b W ls B tab y
  have hz : Available U A M z := ⟨ha,hs⟩
  obtain ⟨hd,_,_,he,hc⟩ := ReviewTensor.raw_event hL hε hM hz T hw i x s
  rw [(exactEvent_spec U T w i x s).1] at he
  have hf := CycleColumns.physical_event_fits (stage_accurate hz.answers) T w i x s b hw
  refine ⟨hd,hf,?_,he,hc⟩
  intro j hj a c P q
  have ht := bitKernel_refines tab.get B w i x s j a c hf.reader (hf.columns j hj)
  refine ⟨ht.1.trans ?_,ht.2⟩
  exact congrFun (congrFun (congrFun (TensorChain.chargedKernel_value tab.get B w i x s) j) a) c

/-- Both numerators, the zero-total branch, and the indexed RAM price of the
whole draw, including selection of the common cone. -/
example (hz : Available U A M z) (T : Finset (Site L)) (hw : w ≤ L)
    (i : Site L) (x : Site L → Bool) (b : ℕ) (word : Fin (2^b)) :
    let r := gateBits L d M
    let W := digitsIn L d r b
    let ls := (stage (wire A M z)).1
    let u := (bitEvent W ls T w i x false).1
    let v := (bitEvent W ls T w i x true).1
    let y := bitTarget W ls T w i x word
    y.1 = decide ((if u+v = 0 then 2^b/2 else u*2^b/(u+v)) ≤ word.val) ∧
    y.2 ≤ (OracleInput.selectionBudget L d + 2 * OracleInput.eventBudget L d w +
      12) * (16384*(width L d r b+1)^2) := by
  intro r W ls u v y
  have h := stage_accurate hz.answers
  have ht := binary_draw h T hw i x word
  refine ⟨ht.1.trans ?_,ht.2⟩
  unfold u v
  rw [(binary_query h T hw i x false b).1,(binary_query h T hw i x true b).1]
  rfl

/-- Cache assembly plus a sweep over any retained set, including full history. -/
example (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hz : Available U A M z) (T : Finset (Site L)) (hw : w ≤ L) :
    let r := gateBits L d M
    let b := bits (L*L) M
    let W := digitsIn L d r b
    let p := stage (wire A M z)
    let run := bitRetain W p.1 T w b
    cells (stripDim L d w) L d + 64 * wordBudget L d w < 2^W ∧
    2*W+5 < width L d r b ∧ Fintype.card (↥T → Fin (2^b)) = 2^(T.card*b) ∧
    (∀ seed, p.2 * (16384*(W+1)^2) + (run seed).2 ≤
      2^40*(L+d+1)^16*(4^((d+1)*min L (w+2*d+1))+1)^2*(128*(d+1)*(L+1)^2*(r+b+1)+1)^2) ∧
    tv (marginalDist (born σ L d U) T)
      (fun x => ((univ.filter fun seed => (run seed).1 = x).card : ℝ) /
        Fintype.card (↥T → Fin (2^b))) ≤
      tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w) + ε/4 + ε/8 :=
  ⟨cells_bits _ _ _ _ _,digits_margin _ _ _ _,kept_seed T M,
    stage_and_retain hz.answers T hw,ReviewTensor.raw_retained hL hε hM hz T hw⟩

/-- One uniform polynomial covers the configuration, gate and scalar replies,
random tape, cache, arithmetic and output for every circuit and every seed. -/
example (d K H j : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (γ : ℝ) (o : Service σ L d) (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      (∀ k a c p, (o.entry k a c false p).Certified p (H*(L*L+p+1)^j) ((U k).val a c).re) →
      (∀ k a c p, (o.entry k a c true p).Certified p (H*(L*L+p+1)^j) ((U k).val a c).im) →
      (∀ p, (o.rate p).Certified p (H*(L*L+p+1)^j) γ) →
      let n := L*L
      let b := bits n M
      let ctl := o.control K M
      (∀ seed : Tape L M,
        ctl.2.2.1 + 2*n*b + o.gateTime ctl.1.r ctl.1.gateRequest + ctl.2.2.2 +
          (o.invoke K M seed).2 ≤ B*(n+M+1)^q) ∧
      tv (ChannelsConcrete.noisyBorn (ChannelsConcrete.depolarizingChannel γ hg hg') (state σ L d U))
        (fun x => ((univ.filter fun seed : Tape L M => o.draw K M seed = x).card : ℝ) /
          Fintype.card (Tape L M)) ≤
        retainedTV σ L d (rows L K M) γ U + ↑n * (3 / (2:ℝ)^b) := by
  obtain ⟨B,q,h⟩ := Service.polynomial d K H j
  refine ⟨B,q,?_⟩
  intro σ L M U γ o hg hg' hr hi hs n b ctl
  have ho : o.Model U γ H j := ⟨hr,hi,hs⟩
  refine ⟨h σ L M U γ o hg hg' ho,?_⟩
  have ht := programLaw_tv (ho.supplied M) K hg hg'
  rw [← ho.distribution_eq hg hg' K M] at ht
  exact ht

end Audit32.tensorlocal

/- SM 2815–2871, 3156–3161, 3181–3190, 3239–3267. Test the actual cut,
   unrounded pressures, positive margin, record sums and both shell products. -/
namespace Audit32.HolderRoute
open Finset Real MeasureTheory FinalLayer Paper.Circuit
open Paper.DepthProof Paper.DepthGeometry Paper.ShellCut Paper.ShellJoint Paper.ShellTransfer
open Paper.DepthCount.Walk (c0 c1 c2)
open scoped Classical

variable {L d : ℕ} {σ : ℕ → Fin 4}

-- No abstract chart, contour bound or interpolation estimate is assumed.
example (hd : 550 ≤ d) (hσ : Cyclic σ) (P : Tiling L d)
    {v : Point} (hv : v ∈ grid (blocks L d)) {A : Finset ℕ} {Z : Labels} {ξ : Record}
    (hξ : ξ ∈ records P d v A Z) {q n i c : ℕ} (hs : q+(n+2) = d) (hi : i < n)
    (hc : c ∈ ([867,954,1040,1127,1214,1300] : List ℕ)) :
    let V := region P v ξ.j
    let W := slice σ d V ξ.I q
    let E := offset (layers σ L d V ξ.I) q
    let θ := (c:ℝ)/1000 + 1/5 * log ((d:ℝ)/550)
    let κ := (Paper.DepthNumbers.κ:ℝ)
    let η := κ / (θ + (kind (clock σ q) i).b * κ)
    let Q := log 2 + (487872000:ℝ)^2*c0 c + 4*487872000*c1 c + 4*c2 c
    let C := Q + 35/100 * (ξ.I.card:ℝ) * ell d
    let y := fun t => log (weighted (clock σ q) W E t)
    log (forwardLaw W E i (fun S => exp (-θ * disagreements (W i) S))) ≤ C ∧
      y (i+1) ≤ (1-η)*y i + η*C + 364/1000 * ((W (i+1) \ W i).card:ℝ) := by
  have hl := ell_lower hd
  have hk := cells_lower hd
  obtain ⟨_,hu,hI⟩ := record_facts (by omega) (by omega) hv hξ
  have cut := contour_slice hσ hd (ell_bounds d).1 (by omega) hv hI (q+i+1)
  have size := region_upper P hd rfl rfl hv hu
  have hf := slice_front (region_sub_grid P (by omega) (by omega) hv ξ.j) hs σ ξ.I
  have hl' : (1320:ℝ) ≤ ell d := by exact_mod_cast hl
  exact ⟨hf.log_pressure (by omega : i ≤ n+1) hc (scale_ge hd) (Nat.cast_nonneg ξ.I.card)
      hl' (Paper.ContourPressure.box_area size) (Paper.ContourPressure.perimeter size)
      (by push_cast; exact le_rfl) cut.chart cut.island,
    hf.holder_recurrence_log (cyclic_clock hσ q) hi hc (scale_ge hd) (Nat.cast_nonneg ξ.I.card)
      hl' (Paper.ContourPressure.box_area size) (Paper.ContourPressure.perimeter size)
      (by push_cast; exact le_rfl) cut.chart cut.island⟩

-- All ten nonempty-boundary rows use the positive part of the analytic iterate.
example (b : Paper.DepthNumbers.Band) :
    let r := Paper.DepthNumbers.table b
    let Y := ExactSchedule.value 1 r.τ
    let decay := (363/5000:ℝ) * (550-(r.τ:ℝ)-9)
    90064/1000000 < 996/1000 * decay - (Paper.DepthNumbers.wire r.τ:ℝ)*r.p -
      min (15/(379/100)) (15*6000/(r.a:ℝ)) - max (Y-2100) 0 / r.a := by
  have h := ExactSchedule.analytic_margin b
  unfold Paper.DepthNumbers.rate Paper.DepthNumbers.κ at h
  push_cast at h
  exact h

-- The full boundary reserve survives until the square root, then the actual
-- finite record sum changes 2100 to 2200. Empty assigned hit sets are allowed.
example (hd : 550 ≤ d) (hσ : Cyclic σ) (hN : 3 ≤ blocks L d) (P : Tiling L d)
    (hp : NoSplit P (σ (d-1))) {v : Point} (hv : v ∈ grid (blocks L d))
    {A : Finset ℕ} (ha : A ⊆ Icc 1 6000) {Z : Labels} (hz : prescribed P v Z) :
    let x := (d:ℝ)/550
    let R := records P d v A Z
    let M := fun ξ : Record =>
      let V := region P v ξ.j
      let U := eligible P v Z ξ
      let J := idle σ L d V ξ.I U
      (2:ℝ)^J.card * Paper.ShellCut.mass d V.sites U J (backward σ L d V ξ.I)
        (allowed P d v A Z ξ)
    (∀ ξ ∈ R, M ξ ≤ exp (x*(2100-15*(A.card:ℝ)) - 5/100 * (ξ.I.card:ℝ) * ell d)) ∧
      ∑ ξ ∈ R, √(M ξ) ≤ exp (x/2*(2200-15*(A.card:ℝ))) := by
  intro x R M
  have hm (ξ : Record) (hξ : ξ ∈ R) :
      M ξ ≤ exp (x*(2100-15*(A.card:ℝ)) - 5/100 * (ξ.I.card:ℝ) * ell d) :=
    price_of_periods hσ hd rfl rfl hp hv ha hξ
      (fun _ _ h => record_periods P hd rfl rfl hN hσ hv ha hz hξ h)
  obtain ⟨hx,hl,hu⟩ := scale_widths hd (rfl : ell d = (12*d+4)/5)
  have hk : (cells d:ℝ) ≤ 140*1321*x := by
    unfold cells
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  refine ⟨hm, le_trans (sum_le_sum ?_) (records_sum P d
    (by have := ell_lower hd; omega) (by have := cells_lower hd; omega) hv hx hk hl A Z)⟩
  intro ξ hξ
  exact (sqrt_le_iff.mpr ⟨recordWeight_nonneg _ _ _ _, (hm ξ hξ).trans_eq
    (recordWeight_sq x (ell d) A.card ξ).symm⟩)

-- A single aligned tiling precedes every measured subsystem and either shell test.
example (hd : 550 ≤ d) (hσ : Cyclic σ) (hN : 3*(ell d+1) ≤ blocks L d) :
    ∃ P : Tiling L d, NoSplit P (σ (d-1)) ∧ ∀ S : Finset (Site L),
      let ν := flipMeasure σ L d S
      let m := table σ L d S
      let Q := fun (v : Point) (a : ℕ) =>
        univ.filter fun t : ↥S => blockDist (cells d) v (measuredCell P S t) = 2*a
      let x := (d:ℝ)/550
      (∀ V ⊆ grid (blocks L d), (∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w) →
        ∀ A : Point → Finset ℕ, (∀ v ∈ V, A v ⊆ Icc 1 6000) →
        ∀ Z : Point → Finset ↥S,
        (∀ v ∈ V, ∃ w ∈ grid (blocks L d), (w = v ∨ side v w) ∧
          ∃ a ∈ Icc 1 6000, Z v = Q w a) →
        (∫ u, |∑ X, m u X * ∏ v ∈ V, Walsh.P Q A Z v X| ∂ν) ≤
          ∏ v ∈ V, exp (x/2*(2200-15*((A v).card:ℝ)))) ∧
      (∀ i j : ↥S, ∀ W ⊆ grid (blocks L d),
        let f := fun u => √|∑ p : SupportPair ↥S, (∏ v ∈ W, Walsh.defect (blocks L d) Q v p) *
          FinalLayer.kernel (m u) i j p|
        Integrable f ν ∧ (∫ u, f u ∂ν) ≤ 8 * exp (-(5361/100:ℝ)*x*W.card) ∧
          (∫ u, f u ∂ν) ≤ 8 * exp (-50*x*W.card)) := by
  obtain ⟨P,hp⟩ := partition_exists hd hN (σ (d-1))
  refine ⟨P,hp,fun S => ?_⟩
  have hn : 3 ≤ blocks L d := by omega
  have hone := one_copy hσ hd hn P hp S
  refine ⟨Walsh.single_bound hone, ?_⟩
  intro i j W hW f
  have h := joint_strong (scale_ge hd) (table_flipLaw σ L d S) hone i j
  refine ⟨?_, ?_, Walsh.joint_bound (joint_shells hσ hd hn P hp S i j) W hW⟩
  · simp_rw [f, Walsh.defect_product hW]
    exact h.integrable (fun X => mark W (defects (blocks L d) (measuredShell P S) X))
  · simp_rw [f, Walsh.defect_product hW]
    rw [mul_comm (-(5361/100:ℝ)*_), exp_nat_mul]
    exact h.estimate W hW

end Audit32.HolderRoute

/-! SM 1174–1180, 1191–1196, 1239–1245. Joint defects, separated sides and
products of Walsh multipliers on the same physical Haar ensemble. -/
namespace Audit32.blockorder
open Finset Real MeasureTheory FinalLayer Paper
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.RouteRectangles (Lcost L1)
open Paper.CycleCircuit.WalshCost (lawMean D exterior)

example {σ : ℕ → Fin 4} {L d : ℕ} (hσ : DepthGeometry.Cyclic σ)
    (hd : max 16 ⌈exp 1000000⌉₊ ≤ d) (R : Site L → Gate Qubit)
    (M : Finset (Site L)) (i j : ↥M) (hij : i ≠ j) (W : Finset Point)
    (hw : W ⊆ grid (max 1 (L / (20 * d * K_of_d d)))) :
    let hits := fun S : Finset ↥M => S.image fun x => coarseBlock L d x.val
    Lcost σ d R M i j (fun p => ∏ v ∈ W, ShellJoint.flag
      (v ∈ hits (p.1 ∪ p.2) ∧ ∃ u ∈ grid (coarseCount L d),
        side v u ∧ u ∉ hits (p.1 ∪ p.2))) ≤
      8 * (exp (-(d : ℝ) / 9216000)) ^ W.card := by
  intro hits
  rw [← Real.exp_nat_mul, mul_comm (W.card : ℝ)]
  simpa only [RouteRectangles.boundary, mem_filter, occupied] using
    RouteRectangles.fourth_root_joint hσ hd R hij W hw

example {σ : ℕ → Fin 4} {L d : ℕ} (hσ : DepthGeometry.Cyclic σ)
    (hd : max 16 ⌈exp 1000000⌉₊ ≤ d) (R : Site L → Gate Qubit)
    (M : Finset (Site L)) (W : Finset Point) (U : Point → Point)
    (hw : W ⊆ grid (coarseCount L d))
    (hsep : ∀ v ∈ W, ∀ w ∈ W, v ≠ w →
      v.1 + 5 ≤ w.1 ∨ w.1 + 5 ≤ v.1 ∨ v.2 + 5 ≤ w.2 ∨ w.2 + 5 ≤ v.2)
    (hu : ∀ v ∈ W, U v ∈ grid (coarseCount L d)) (hs : ∀ v ∈ W, side v (U v)) :
    let hits := fun S : Finset ↥M => S.image fun x => coarseBlock L d x.val
    L1 σ d R M (fun S => ∏ v ∈ W, ShellJoint.flag (v ∈ hits S ∧ U v ∉ hits S)) ≤
      exp (-(d : ℝ) / 92160 * W.card) :=
  RouteRectangles.sides_all_sizes hσ (ReviewWhole.quarter_regime hd) R M W U hw hsep hu hs

example {σ : ℕ → Fin 4} {L d : ℕ} (hσ : DepthGeometry.Cyclic σ) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (M : Finset (Site L)) (i j : ↥M) (hij : i ≠ j)
    (g h : Finset ↥M → ℝ) :
    let meanNorm := fun w : Finset ↥M → ℝ =>
      ∫ S, lawMean M (fun m z => |∑ A, m A * character z A * w A|)
        (measurement σ L d R S) ∂productHaar (Index σ L d)
    (∫ S, lawMean M (fun m z => √|D (exterior m z i j) i j (fun p => g p.1 * h p.2)|)
      (measurement σ L d R S) ∂productHaar (Index σ L d)) ≤
      8 * √(meanNorm g * meanNorm h) :=
  RouteRectangles.physical_product hσ
    (size_of_endpoints (show i.val ≠ j.val from fun e => hij (Subtype.ext e))) hd R hij g h

end Audit32.blockorder

/- SM 1982–1989 and 2098–2107. Linear CPTP inputs, spectral thresholds,
finite-word sampling and the physical global observable after the channels. -/
namespace Audit32.S8All
open Finset Real MeasureTheory FinalLayer
open scoped ComplexOrder
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (productHaar embed)
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble)
open Paper.ReviewBlockorder (amplify action outputEffect tensorAction measured ideal
  Known Entries inputs run output)
open Paper.EffectSampler (Service Effects SiteReply Tape)
open Paper.BasisTrace (pureDensity rotation)
open Paper.ArticleEvaluator (Evaluation execute)

/-- S5. The spectral rate and the channel witness are fixed before the
matching order, lattice size and requested accuracy. -/
example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
    ∀ T j : ℕ, ∃ B q : ℕ, ∀ Φ : Mat Qubit →ₗ[ℂ] Mat Qubit,
    (∀ X, (Φ X).trace = X.trace) →
    (∀ n X, X.PosSemidef → (amplify Φ n X).PosSemidef) →
    ∃ (N : QubitChannel) (h : (effect0 N).IsHermitian),
    let a := h.eigenvalues 0
    let b := h.eigenvalues 1
    let γ := 1 - (max a b - min a b)
    action N = Φ ∧ effect0 N = outputEffect Φ ∧
    (∀ X, (Φ X * proj0).trace = (X * effect0 N).trace) ∧
    γ ∈ Set.Icc (0:ℝ) 1 ∧ (Φ 1 ≠ 1 → 0 < γ) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
    let μ := productHaar (Index σ L d)
    let p := fun S => measured Φ (state σ L d (embed S))
    (∀ w : ℕ, 1 ≤ w → w ≤ L/4 →
      let F := fun S => tv (p S) (ideal N w S)
      Integrable F μ ∧ (∫ S, F S ∂μ) ≤ C*(↑(L*L)*exp (-c*w) + exp (-c*(↑(L*L)*γ)))) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*γ) →
    let m := ⌈1/ε⌉₊
    ∀ w, (w = Paper.ArticleWindow.cutoff L C c ε ∨ w = Paper.OracleInput.rows L K (512*m)) →
    ∀ (a : ℕ → SiteReply) (z : Ensemble σ L d → Entries σ L d),
    (∀ k x y u r, Measurable (fun S => (z S k x y u r).data)) →
    (∀ S, Known Φ (embed S) T j (z S) a) →
    let F := fun S => tv (p S) (output (inputs (z S) a) K m w)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
      ∀ S s, ((run (inputs (z S) a) K m w s).2 : ℝ) ≤ B*(↑(L*L)+2/ε+1)^q := by
  obtain ⟨C,c,K,hC,hc,hK,hpoly,H⟩ := Paper.ReviewBlockorder.explicit hd
  refine ⟨C,c,K,hC,hc,hK,fun T j => ?_⟩
  obtain ⟨B,q,hb⟩ := hpoly T j
  refine ⟨B,q,?_⟩
  intro Φ ht hp
  obtain ⟨N,_,rfl,hM,hpos,_⟩ := Paper.ReviewBlockorder.readout_of_cptp (Φ := Φ) ⟨ht,hp⟩
  refine ⟨N,effect0_isHermitian N,rfl,hM,fun X => trace_dual N X proj0,
    (Paper.Heterogeneous.channel_bounds N).1,hpos,?_⟩
  intro σ hσ L hL μ p
  obtain ⟨hw,hg⟩ := H hσ hL N
  constructor
  · intro w h1 h2 F
    simp only [F,p,Paper.ReviewBlockorder.measured_eq]
    exact ⟨(Paper.ReviewBlockorder.ideal_mean hσ (by omega : 2 ≤ L) (by omega : 4 ≤ d) N w).1,
      hw w h1 h2⟩
  intro ε he he' hr m w h a z hz ha
  obtain ⟨_,hcut,hrows⟩ := hg he (Paper.CyclePrecision.inverse_parameter he he').1 hr
  rcases h with rfl | rfl
  · exact Paper.ReviewBlockorder.accurate hcut he he' hb z a hz ha
  · exact Paper.ReviewBlockorder.accurate hrows he he' hb z a hz ha

/-- S7. A site-dependent linear map and basis determine each effect by
trace duality. The service reads the four Hermitian components directly. -/
example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j P k : ℕ, ∃ C q B b : ℕ, ∀ L : ℕ, 1 ≤ L → ∀ [Nonempty (Site L)]
    (Φ : Site L → Mat Qubit →ₗ[ℂ] Mat Qubit) (V : Site L → Gate Qubit),
    (∀ i, Paper.ReviewBlockorder.CPTP (Φ i)) →
    ∃ (M : Site L → Mat Qubit) (h : ∀ i, (M i).IsHermitian),
    (∀ i X, (Φ i X * (star (V i).val * proj0 * (V i).val)).trace = (X * M i).trace) ∧
    let l₀ := fun i => (h i).eigenvalues 0
    let l₁ := fun i => (h i).eigenvalues 1
    let γ := fun i => 1 - (max (l₀ i) (l₁ i) - min (l₀ i) (l₁ i))
    let n := L*L
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Z*log (2/ε) ≤ n*univ.inf' univ_nonempty γ →
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (a : Effects L) (o : Ensemble σ L d → Service σ L d)
      (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    let m := ⌈1/ε⌉₊
    let bound := fun p => T*(n+p+1)^j
    Service.Regular o → (∀ S, (o S).effects m = a) →
    (∀ S l x y p, ((o S).entry l x y false p).Certified p (bound p) ((embed S l).val x y).re ∧
      ((o S).entry l x y true p).Certified p (bound p) ((embed S l).val x y).im) →
    (∀ S i p, let r := (o S).readout i p
      r.tl.Certified p (bound p) (M i 0 0).re ∧ r.br.Certified p (bound p) (M i 1 1).re ∧
      r.re.Certified p (bound p) (M i 0 1).re ∧ r.im.Certified p (bound p) (M i 0 1).im) →
    let μ := productHaar (Index σ L d)
    let ρ := fun S => tensorAction Φ (pureDensity (state σ L d (embed S)))
    let A := rotation V
    let p := fun S x => let y := configBoolEquiv (Site L) x
                        ((A * ρ S * star A) y y).re
    let F := fun S => tv (p S) ((o S).distribution K m)
    (∀ S s, (o S).time K m s ≤ C*(n+m+1)^q) ∧ Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε ∧
    ((∀ x, |f x| ≤ 1) → (∀ u x, (g u x).Certified u (P*(n+u+1)^k) (f x)) →
      let O := star A * Matrix.diagonal (fun x => (f ((configBoolEquiv (Site L)).symm x) : ℂ)) * A
      let Y := fun S => execute n m (Paper.Article.drawService (o S) K m) g
      let E := fun S => (∑ r : Fin (4*m^2) → Tape L m,
        let y := (Y S r).1
        ‖(((y.1 : ℚ) / y.2 : ℚ) : ℂ) - (O * ρ S).trace‖) /
          Fintype.card (Fin (4*m^2) → Tape L m)
      Integrable E μ ∧ (∫ S, E S ∂μ) ≤ 3*ε ∧
        ∀ S r, 0 < (Y S r).1.2 ∧ (Y S r).2 ≤ B*(n+m+1)^b) := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.Article.observable_proposition hd
  refine ⟨K,Z,hK,hZ,fun T j P k => ?_⟩
  obtain ⟨C,q,B,b,h⟩ := H T j P k
  refine ⟨C,q,B,b,?_⟩
  intro L hL _ Φ V hc
  choose N _ hN using fun i => (Paper.ReviewBlockorder.cptp_iff _).mp (hc i)
  let D := Paper.BasisTrace.rotated N V
  refine ⟨fun i => effect0 (D i),fun i => effect0_isHermitian (D i),?_,?_⟩
  · intro i X
    dsimp only
    rw [← hN i,show effect0 (D i) = _ from Paper.BasisTrace.effect0_rotateChannel (N i) (V i)]
    exact trace_dual _ _ _
  intro l₀ l₁ γ n ε he he' hr σ hσ a o f g m bound ho ha hu hv μ ρ A p F
  have hm (S) : (o S).Model (embed S) D T j := by
    refine ⟨fun l x y u => (hu S l x y u).1,fun l x y u => (hu S l x y u).2,?_⟩
    intro i u
    obtain ⟨ht,hb,hr,hi⟩ := hv S i u
    exact ⟨ht,hb,hr,hi⟩
  obtain ⟨ht,hi,havg,hobs⟩ := h hσ L hL ε he he' N V hr a o f g ho ha hm
  have hρ : ρ = fun S => Paper.BasisTrace.noisyState N (pureDensity (state σ L d (embed S))) := by
    funext S
    dsimp only [ρ]
    rw [show Φ = fun i => action (N i) from funext fun i => (hN i).symm,
      Paper.ReviewBlockorder.tensor_action_eq]
  dsimp only [F,p]
  rw [hρ]
  refine ⟨ht,hi,havg,?_⟩
  intro hf hg
  obtain ⟨hw,hint,herr⟩ := hobs hf hg
  exact ⟨hint,herr,fun S r => ⟨(hw S r).1,(hw S r).2.2.2.2⟩⟩

end Audit32.S8All

/- SM 580–587, 875–881 and 1024–1029. Original fourth-root grid, any fixed
cyclic order, physical Haar projections, midpoint mass and admissible histories. -/
namespace Audit32.s8square
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.SpecialUnitary Paper.CycleCircuit
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.ReviewSlide
open scoped Classical

variable {L d : ℕ} {σ : ℕ → Fin 4}

/-- One box, any observed subset and product basis. The box data include the
two cardinality conditions on empty cells and occupied boundary cells. -/
example (hσ : ∀ t, ∃ p : Equiv.Perm (Fin 4), ∀ i : Fin 4, σ (t + i.val) = p i)
    (hd : max 16 ⌈exp 1000000⌉₊ ≤ d) (B : Box L d (K_of_d d))
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    (∫ S, boxL1 B M (bornProb (applyAllSingles W (state σ L d (embed S))))
      ∂(Measure.pi fun _ : Index σ L d => haarSU4)) ≤
      exp (250000 * (1 + ((B.occupied ∩ B.art).card : ℝ) * d * log d) -
        (1/23040 : ℝ) * d * B.occupied.card) :=
  Paper.ReviewS8squareCyclic.fourth_root_local hσ hd B M W

/-- The joint projection selects one Walsh support pattern across all boxes.
This includes the empty family and imposes no lower bound on the grid size. -/
example {r : ℕ} (hσ : Paper.DepthGeometry.Cyclic σ) (hd : max 16 ⌈exp 1000000⌉₊ ≤ d)
    (B : Fin r → Box L d (K_of_d d))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    let projected := fun S : Index σ L d → SU4 =>
      ∫ z, |∑ A : Finset ↥M, if ∀ i, ∀ u ∈ (B i).cells,
          (∃ x ∈ A, siteCell L d (K_of_d d) x.val = u) ↔ u ∈ (B i).occupied
        then signedWalsh (Plan.subLaw M (measurement σ L d W S)) z A else 0| ∂unifBool ↥M
    let μ := Measure.pi fun _ : Index σ L d => haarSU4
    Integrable projected μ ∧
      (∫ S, projected S ∂μ) ≤ ∏ i, exp (250000 * (1 + ((B i).b : ℝ) * d * log d) -
        (1/23040 : ℝ) * d * (B i).k) := by
  obtain ⟨hi,ha,hb⟩ := Paper.ReviewSlideCyclic.fourth_root_all_sizes hσ hd B hsep M W
  exact ⟨hi,ha.trans hb⟩

/-- The same unrestricted midpoint mass controls both the collision estimate
and the total weight of all histories reaching the required input supports. -/
example (hσ : Paper.DepthGeometry.Cyclic σ) (hd : max 16 ⌈exp 1000000⌉₊ ≤ d)
    (B : Box L d (K_of_d d)) :
    let U := (B.allowed \ B.scheduledIdle σ).image siteToPoint
    let w := flowList B.points (B.scheduledHigh σ) (seedPts B.points U)
    let Z := ∑ H ∈ B.points.powerset, w H
    let R := ∑ H ∈ B.points.powerset.filter B.reaches,
      flowList B.points (B.scheduledSequence σ) (seedPts B.points U) H
    let cost := 1 + (B.b : ℝ) * d * log d
    let bound := (B.sites.card : ℝ) * exp (-((d : ℝ) / (3840 * log d))) + 250000 * cost
    0 < Z ∧ log Z ≤ bound ∧ bound ≤ 280000 * cost ∧
    (∀ H ⊆ U, ∀ a ∈ Coins.paths [] (B.scheduledHigh σ) H,
      ∀ b ∈ Coins.paths [] (B.scheduledLow σ) a.cur, B.reaches b.cur →
        d * B.k ≤ 512 * Coins.changes (B.scheduledLow σ) b) ∧
    R = (∑ H ∈ B.points.powerset, w H *
      ((Coins.paths [] (B.scheduledLow σ) H).map fun b =>
        b.w * (4/5 : ℝ)^Coins.changes (B.scheduledLow σ) b *
          (if B.reaches b.cur then 1 else 0)).sum) ∧
    R ≤ Z * (4/5 : ℝ)^((1/512 : ℝ)*d*B.k) := by
  have hN : 1 ≤ Paper.ReviewSlide.count L d (K_of_d d) := by
    have hr := B.hrM
    by_contra hn
    rw [show Paper.ReviewSlide.count L d (K_of_d d) = 0 by omega, zero_mul] at hr
    omega
  have h16 : 16 ≤ d := (max_le_iff.mp hd).1
  have h := Paper.ReviewSlide.regime hd (K_of_d_pos (by omega))
    (Paper.ReviewS8squareCyclic.quarter_sized hd) hN
  obtain ⟨ha,hb⟩ := B.scheduledMidpoint_estimate hσ h hd _ (B.scheduledSupport_region σ h)
  refine ⟨B.scheduledMidpoint_pos σ _,ha,hb,?_,B.scheduledRestricted_exact σ _,
    B.history_mass hσ h _ (B.scheduledSupport_sub σ)⟩
  intro H hH a ha b hb hend
  have hm := B.coin_changes hσ h (hH.trans (B.scheduledSupport_sub σ)) ha hb hend
  have hfloor : d ≤ 16 * (d / 8) := by omega
  nlinarith [Nat.mul_le_mul_right B.k hfloor]

end Audit32.s8square

/- Main 321, SM 160, 1622–1680, 1892–1904, 3296–3304. -/
namespace Audit32.Bandflags
open Finset Real FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.BandClosure
open Paper.DepthGeometry (Cyclic)
open Paper.ShellTransfer (groupSide Tiling NoSplit asPartition beta)
open Paper.Sampler (retainedWindow)
open Paper.SingleSiteConcrete (maskWeightOn succRows chosenBlocks)
open Paper.BandFlags (flags)
open Paper.RouteReveal

example {σ : ℕ → Fin 4} {d L w : ℕ} (hs : Cyclic σ) (hd : 550 ≤ d)
    (hn : 3 ≤ Paper.ShellTransfer.blocks L d) (H : Tiling L d) (hH : NoSplit H (σ (d-1)))
    (hw : 4*w ≤ L) (hsz : 12 * groupSide d ≤ L) (T C : Finset (Site L)) (i : Site L)
    (R Q : Labels) :
    let G := asPartition hd H
    let D := groupSide d
    let β := beta (Paper.DepthProof.scale d)
    let B := blockWindow T G w i
    C ⊆ oldRegion G w (blockOf G i).1 →
    Paper.GroupCost.Holes G (insert i (B ∪ C)) R Prod.fst →
    Paper.GroupCost.Holes G (insert i (B ∪ C)) Q Prod.snd →
    meanResidual σ L d B C i ≤
      (distanceCoefficient D + reserveCoefficient D β) *
        ((L:ℝ)^2 * exp (-(1/(2*(D:ℝ))) * w) + exp (-β/3 * (↑(R.card+Q.card):ℝ))) ∧
    meanResidual σ L d (retainedWindow T w i) (extendedWindow T G w i \ retainedWindow T w i) i ≤
      (distanceCoefficient D + 144 * exp 1) * ((L:ℝ)^2 * exp (-(1/(2*(D:ℝ))) * w)) := by
  intro G D β B hC hR hQ
  have hp := Paper.ShellTransfer.sharp_cyclic hs hd hn H hH
  have hβ : 1 ≤ β := (by norm_num : (1:ℝ) ≤ 2).trans
    (Paper.ShellTransfer.beta_ge (Paper.DepthProof.scale_ge hd))
  constructor
  · simpa only [sites,Nat.cast_pow,Paper.GroupCost.sharpDiscount_pow,Paper.GroupCost.rate] using
      whole hp hβ hw hsz T hC hR hQ
  · simpa only [sites,Nat.cast_pow,Paper.GroupCost.rate] using sliding hp hβ hw hsz T i

example {b N : ℕ} {V : Type} [DecidableEq V] (γ : ℝ) (Y : Finset V)
    (rep : Fin b × Fin N → V) (hs : ∀ q, rep q ∈ Y) (hi : Function.Injective rep)
    (A : Finset (Fin b)) :
    (∑ S ∈ Y.powerset, if succRows (flags rep S) = A then maskWeightOn Y γ S else 0) =
      (1-(1-γ)^N)^A.card * ((1-γ)^N)^(b-A.card) := by
  simpa only [maskWeight,sub_sub_cancel,card_sdiff (subset_univ A),card_univ,Fintype.card_fin]
    using success_rows γ Y rep hs hi A

example {b N : ℕ} {V : Type} [DecidableEq V] (rep : Fin b × Fin N → V)
    (S : Finset V) (r : Fin b) (hr : ∃ c : Fin N, rep (r,c) ∈ S) :
    let pat := flags rep S
    ∃ k, let q := chosenBlocks b pat k
         q.1 = r ∧ rep q ∈ S ∧ ∀ c < q.2, rep (r,c) ∉ S := by
  intro pat
  have hm : r ∈ succRows pat := by simpa [succRows,pat,flags] using hr
  have hcap : (succRows pat).card ≤ b := by simpa using card_le_univ (succRows pat)
  obtain ⟨k,hk,_⟩ := all_rows b pat hcap r hm
  obtain ⟨hmem,hpre⟩ := first_lost b rep S k
  refine ⟨k,hk,hmem,?_⟩
  intro c hc
  rw [← hk]
  exact hpre c hc

/-- S22a after full mask averaging with one set of constants for every cyclic order. -/
example {d : ℕ} (hd : 550 ≤ d) :
    ∃ B a : ℝ, 0 ≤ B ∧ 0 < a ∧ a < 1 ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ {L w : ℕ} {γ : ℝ},
    3 ≤ Paper.ShellTransfer.blocks L d → 4*w ≤ L → 12*groupSide d ≤ L →
    (L:ℝ)^2 * exp (-(1/(2*(groupSide d:ℝ)))/2*w) ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    ∀ H : Tiling L d, NoSplit H (σ (d-1)) → ∀ i : Site L,
    let G := asPartition hd H
    let N := Paper.ShellTransfer.groups L d
    let b := (pastRows G w (blockOf G i).1).card
    let f := N-((blockOf G i).1+1)
    let t := N-((blockOf G i).2+1)
    let p := 1-(1-γ)^N
    Paper.GroupChain.blockCost σ G d w γ i ≤ 2*B*(a^w+a^(f+t)*(1-p+p*a)^b) := by
  have hD : 1 ≤ groupSide d := by
    have := Paper.ShellTransfer.cells_lower hd
    unfold groupSide
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hβ : 1 ≤ beta (Paper.DepthProof.scale d) := (by norm_num : (1:ℝ) ≤ 2).trans
    (Paper.ShellTransfer.beta_ge (Paper.DepthProof.scale_ge hd))
  obtain ⟨P,hc,_⟩ := Paper.LiteralScale.rates hD hβ
  refine ⟨P.B,alpha P,P.leaf_nn,(alpha_bounds P).1,(alpha_bounds P).2,?_⟩
  intro σ hσ L w γ hn hw hsz hwin h₀ h₁ H hH i
  have h := Paper.LiteralScale.target hσ (by omega : 4 ≤ d)
    (Paper.ShellTransfer.sharp_cyclic hσ hd hn H hH) hβ hc hw hsz
    (by simpa only [hc.rate_eq,Paper.GroupCost.rate,sites,Nat.cast_pow] using hwin) h₀ h₁ i
  exact h.1.trans (mul_le_mul_of_nonneg_left h.2 (mul_nonneg (by norm_num) P.leaf_nn))

end Audit32.Bandflags

namespace ArticleAudit
open Paper Real Filter Topology

/-- A single choice of constants must serve every cyclic matching order. -/
example {d : ℕ} (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z Y : ℝ),
    1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧ 0 < Y ∧
    OracleInput.WidthConstant C c K ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → log (4*C/ε)/c ≤ Z * log (2/ε)) ∧
    Article.ConstantExperiment d K Z ∧ Article.BinaryGuarantee d K Z ∧
    Article.TraceProgram d K (3*Z) ∧ Article.ProductProgram d K (3*Z) ∧
    ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      Article.AverageBounds σ d C c ∧
      CyclePrecision.OracleGuarantee σ d K Z ∧ EffectSampler.OracleGuarantee σ d K Z ∧
      CyclePrecision.FixedGuarantee σ d K Y ∧
      ∀ a b : ℝ, 0 < a → 0 < b → CyclePrecision.ConfidenceGuarantee σ d K (Y*(a+b+1)) a b :=
  Article.complete hd

/-- Fix the exact all-to-all rates and depths, keeping the TV inside the expectation. -/
example :
    let n := fun m : ℕ => 2*(m+1)
    let r := fun m => ShallowUniform.rate (n m)
    let D := fun (b : ℝ) m => ⌈b * log (n m)⌉₊
    let err := fun (b : ℝ) m => AllToAll.expectation (D b m)
      (AllToAll.noisyError (V := Fin (n m)) (r m).property.1 (r m).property.2)
    (∀ m, (r m : ℝ) = log (n m) / n m) ∧
    Tendsto (fun m => (r m : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun m => (n m : ℝ)*(r m : ℝ)) atTop atTop ∧
    Tendsto (fun m => (D (1/10) m : ℝ) / log (n m)) atTop (𝓝 (1/10)) ∧
    Tendsto (fun m => (D 200 m : ℝ) / log (n m)) atTop (𝓝 200) ∧
    Tendsto (err (1/10)) atTop (𝓝 1) ∧
    ¬ Tendsto (err (1/10)) atTop (𝓝 0) ∧
    Tendsto (err 200) atTop (𝓝 0) :=
  ShallowUniform.coefficient_counterexample

end ArticleAudit

-- Check the independent repair at the historical failure point and fix the depth bound.
namespace FinalLayer.Repaired
open Finset Real MeasureTheory

example (loss : ℝ) : ¬ FinalLayer.LayerInput 0 loss 1 :=
  Paper.VacuityAudit.layerInput_zero_false

example (loss : ℝ) : LayerInput 0 loss 1 := layerInput_zero_inhabited loss

example : Nonempty (Round (grid 2)) := round_grid2_inhabited

example : depthThreshold = (10 ^ 32) ^ 4 := rfl

-- Exercise the exported names with the statements from 370a241.
example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (L w : ℕ) (γ q : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 → 0 ≤ q → q ≤ 1 →
      let n : ℝ := (L * L : ℕ)
      let err := ∫ u : CircuitSpace L d,
        ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w)
        ∂circuitMeasure L d
      (∫ u : CircuitSpace L d, tv (noisyOutput u γ q) (winNoisyOutput u γ q w) ∂circuitMeasure L d) ≤ err ∧
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 :=
  FinalLayer.unconditional_retained_and_fill hd

example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
      let n : ℝ := (L * L : ℕ)
      let err := ∫ u : CircuitSpace L d,
        tv (depolarizedOutput u γ) (winNoisyOutput u γ (1 / 2) w) ∂circuitMeasure L d
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 :=
  FinalLayer.unconditional_depolarized_sampling hd

example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
      let n : ℝ := (L * L : ℕ)
      let γ : ℝ := N.effRate
      let err := ∫ u : CircuitSpace L d,
        tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d
      (0 ≤ γ ∧ γ ≤ 1) ∧
      (¬ N.IsUnital → 0 < γ) ∧
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 :=
  FinalLayer.unconditional_channel_sampling hd

example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ K_w : ℝ, 0 < K_w ∧
    ∀ (N : QubitChannel) (L w : ℕ) (ε e_clip e_draws e_povm : ℝ),
      2 ≤ L → w ≤ L / 4 → 0 < ε → ε ≤ 1 →
      K_w * log (((L * L : ℕ) : ℝ) / ε) ≤ w →
      K_w * log (((L * L : ℕ) : ℝ) / ε) ≤ ((L * L : ℕ) : ℝ) * N.effRate →
      e_clip ≤ ε / 16 → e_draws ≤ 3 * ε / 16 → e_povm ≤ ε / 8 →
      (∫ u : CircuitSpace L d, tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d) +
        e_clip + e_draws + e_povm < ε :=
  FinalLayer.unconditional_finite_precision_budget hd

end FinalLayer.Repaired

/- Overleaf arXiv manuscript, SM S3. These types force the actual supports,
the entropy constants, the shared gate law and the order of quantifiers.
The last estimate has no tiling assumption. -/
namespace Audit.ArxivS3
open Finset MeasureTheory Real Filter FinalLayer
open Paper Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit Paper.SpecialUnitary
open Paper.RouteRectangles (Lcost L1 bitSum)
open scoped Classical

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

-- Direct statement in terms of counts of occupied cells, independent
-- of the pattern filtration and assignment definitions.
example (hd : 1 ≤ d) (p : SupportPair ↥M) :
    ArxivPlanar.marks d (K_of_d d) (occupied p) =
      defectBlocks L d (p.1.image Subtype.val ∪ p.2.image Subtype.val) :=
  ArxivConsistency.site_masks hd p

example (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (U A B : Labels) :
    Lcost σ d R M i j (fun p =>
      if (ArxivPattern.cells d K U p.1, ArxivPattern.cells d K U p.2) = (A,B)
      then 1 else 0) ≤
      8 * √(L1 σ d R M (ArxivPattern.indicator d K U A) *
        L1 σ d R M (ArxivPattern.indicator d K U B)) :=
  ArxivPattern.joint_pattern hσ hL hd R hij K U A B

example (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ L K : ℕ, d ≤ K^4 → 9*K^2 ≤ d → 1 ≤ ReviewSlide.count L d K →
      ∀ (A B : Labels) (v : Point),
        v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K A B →
        ∃ (copy : Bool) (b : ReviewSlide.Box L d K),
          b.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
          b.occupied = (if copy then B else A) ∩ b.cells ∧
          ArxivRectangle.Branch (ReviewSlide.count L d K) K A B v copy b.cells b.k b.b ∧
          (b.b:ℝ)*log d / b.k ≤ ε ∧
          ∀ σ, DepthGeometry.Cyclic σ → ∀ (M : Finset (Site L)) (R : Site L → Gate Qubit),
            Integrable (fun S => ReviewSlide.boxL1 b M (measurement σ L d R S))
              (productHaar (Index σ L d)) ∧
            (∫ S, ReviewSlide.boxL1 b M (measurement σ L d R S) ∂productHaar (Index σ L d)) ≤
              exp (-(1/46080:ℝ)*d) :=
  ArxivBox.auxiliary ε he

example (hσ : DepthGeometry.Cyclic σ) (hd : Local.threshold ≤ d)
    (hn : 1 ≤ N_of_Ld L d) (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (W : Labels) :
    let g := fun p : SupportPair ↥M => ∏ v ∈ W,
      ShellJoint.flag (v ∈ ArxivPlanar.marks d (K_of_d d) (occupied p))
    let B := bitSum σ d R M i j g
    let C := Lcost σ d R M i j g
    let E := ∫ S, B S ∂productHaar (Index σ L d)
    Integrable B (productHaar (Index σ L d)) ∧ E = C / 4 ∧
      C ≤ 8 * exp (-(1/4608000:ℝ)*d*W.card) ∧ E ≤ 2 * exp (-(1/4608000:ℝ)*d*W.card) :=
  ArxivDefect.fourth_root_joint hσ hd hn R hij W

example {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 9*δ^2*log 8 ≤ (1/46080:ℝ)/100) :
    ∀ᶠ d : ℕ in atTop, let K := ⌊δ * √(d:ℝ)⌋₊
      ∀ {σ : ℕ → Fin 4} {L : ℕ}, DepthGeometry.Cyclic σ →
        1 ≤ ReviewSlide.count L d K → ∀ (R : Site L → Gate Qubit)
          {M : Finset (Site L)} {i j : ↥M}, i ≠ j → ∀ W : Labels,
          Lcost σ d R M i j (ArxivJoint.prescribed d K W) ≤
            8 * exp (-(1/4608000:ℝ)*d*W.card) :=
  ArxivDefect.enlarged hδ hu hc

example (hσ : DepthGeometry.Cyclic σ) (hd : Local.threshold ≤ d)
    (R : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (coarseCount L d))
    (hu : unread (coarseBlock L d) (insert i (insert j F)) P) (hs : separate P) :
    let r := blockGap (coarseBlock L d i) (coarseBlock L d j)
    let A := (coarseCount L d:ℝ)^2 * exp (-log 2 * r) +
      exp (-(((1/4608000:ℝ)*d-log 2)/24) * P.card)
    specialCov σ L d R F i j ≤ 32 * A ∧ specialDelta σ L d R F i j ≤ 16 * A :=
  ArxivDefect.fourth_root_hole hσ hd R F i j P hij hi hj hp hu hs

end Audit.ArxivS3

namespace Audit.ArxivFull
open Real MeasureTheory FinalLayer
open Paper Paper.GroupAssembly Paper.Sampler Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary (embed productHaar)
open Paper.AccuracyInput (Represents read first_exists)
variable {d : ℕ}

/- Keep d, the common constants and the physical domain in this order. -/
example (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧
      ArxivResults.Results d C c K Z := ArxivResults.complete hd

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    Z * log (↑(L*L)/ε) ≤ ↑(L*L) * γ → NewBasic.Actual d K T j B q σ L γ ε :=
  NewBasic.theorem_one hd

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
    Z * log (2/ε) / ↑(L*L) ≤ γ → NewBasic.Actual d K T j B q σ L γ ε :=
  NewSampler.uniform hd

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    0 < NewLogScale.coefficient Z ε ∧
    NewLogScale.coefficient Z ε * log (1/ε) = Z * log (2/ε) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
    NewLogScale.coefficient Z ε * log (1/ε) / ↑(L*L) ≤ γ →
      NewBasic.Actual d K T j B q σ L γ ε := NewSampler.fixed hd

example {Z : ℝ} (hz : 0 < Z) {n : ℕ} (hn : 2 ≤ n) {E : Set ℝ}
    (hE : E ⊆ Set.Ioo (0:ℝ) 1) :
    (∃ A : ℝ, 0 < A ∧ ∀ ε ∈ E, ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      A * log (1/ε) / n ≤ γ → Sufficient Z n γ ε) ↔
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ ε ∈ E, ε ≤ a :=
  NewLogScale.uniform_sufficient_iff hz hn hE

/- For the second algorithm, expand the accuracy and cost contracts.
Both must concern the very same program and the same constants. -/
example (hd : 550 ≤ d) :
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧
    ∀ T j : ℕ,
    (∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → ∀ he : 0 < ε, ε ≤ 1 →
      R * log (1/ε) / ↑(L*L) ≤ γ →
      ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
      let h := first_exists hb he
      let M := (read b h).1
      let μ := productHaar (Index σ L d)
      Fintype.card (UniformAccuracy.FullTape L M) =
        2 ^ (OracleInput.randomBits (L*L) M +
          (1+OracleInput.randomBits (L*L) 4+OracleInput.randomBits (L*L) 4)) ∧
      ∀ o : Ensemble σ L d → Service σ L d, Service.Regular o →
        (∀ X, (o X).Model (embed X) γ T j) →
        let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
          (state σ L d (embed X))) (LabelWords.empirical
            (fun s => (UniformAccuracy.run (o X) K A k b h s).1))
        Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε) ∧
    ∃ B q D r : ℕ, ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ ε : ℝ}
      (U : Gates σ L d) (o : Service σ L d), 0 ≤ γ → γ ≤ 1 → o.Model U γ T j →
      ∀ (he : 0 < ε) (b : ℕ → Bool) (hb : Represents b ε)
        (s : UniformAccuracy.FullTape L (read b (first_exists hb he)).1),
      ((UniformAccuracy.run o K A k b (first_exists hb he) s).2 : ℝ) ≤
        ↑(8*k+1) + (40*(2/ε+1)^2 + 3*B*(↑(L*L)+2/ε+1)^q) + ↑(D*(L*L+5)^r) + 1 :=
  UniformAccuracy.theorem_two hd

example (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
      let μ := productHaar (Index σ L d)
      let f := fun X => retainedTV σ L d w γ (embed X)
      let g := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
        (state σ L d (embed X))) (fillLaw w γ (1/2) (born σ L d (embed X)))
      let n : ℝ := ↑(L*L)
      let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
      let basic := C * n^3 * (exp (-c*w) + exp (-c*(n*γ)))
      Integrable f μ ∧ Integrable g μ ∧
      (∀ X, g X ≤ f X) ∧ (∫ X, g X ∂μ) ≤ (∫ X, f X ∂μ) ∧
      (∫ X, f X ∂μ) ≤ sharp ∧ (∫ X, g X ∂μ) ≤ sharp ∧
      (∫ X, f X ∂μ) ≤ basic ∧ (∫ X, g X ∂μ) ≤ basic :=
  NewBounds.joint hd

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
      NewBranch.FiniteRun d K Z T j C p ∧ NewBranch.FiniteRun d K Z 16 1 C p :=
  NewBranch.polynomial_time hd

example (hd : 550 ≤ d) :
    ∃ K : ℕ, ∃ D : ℝ, 0 < K ∧ 0 < D ∧ NewFixed.Sampling d K D ∧
      ∀ a b : ℝ, 0 < a → 0 < b → NewFixed.Confidence d K D a b :=
  NewFixed.confidence hd

example (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧
      NewChannel.Guarantees d C c K Z := NewChannel.readout hd

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ NewObservable.Physical d K Z ∧
      ∀ R ≥ 3*Z, Article.BinaryGuarantee d K R ∧ NewObservable.Estimating d K R :=
  NewObservable.physical hd

example (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → GroupAssembly.Scale σ d C c :=
  NewDepth.uniform_scale hd

end Audit.ArxivFull

/-! Independent type checks from ee08158. The two historical controls
and the eight repaired-interface checks above are shared. These examples
use the fixed H0, H1, V1, V0 circuit and the seeded column implementation. -/

namespace Audit.Seeded
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.MainTheorems
open Paper.Seeded.AdaptiveWindow Paper.Seeded.FixedCount Paper.Seeded.FinitePrecision Paper.Seeded.IntegerQuery Paper.Seeded.Consequences

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
        let n := L * L
        let retainedErr :=
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S *
            tv (Paper.Seeded.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
               (rowSampler (circuitBorn L d U) (univ \ S) w))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        let depolOutErr :=
          ∫ U, tv
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (Paper.Seeded.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        depolOutErr ≤ retainedErr ∧
        retainedErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * γ →
          retainedErr ≤ ε / 2) :=
  concrete_theorem1_retained

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
        let n := L * L
        let channelErr :=
          ∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
          ∂circuitHaar (Fin (circuitEdges L d).length)
        (applyChannel N 1 ≠ 1 → 0 < gammaEff N) ∧
        channelErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * gammaEff N))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * gammaEff N →
          channelErr ≤ ε / 2) :=
  concrete_theorem2_channel

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / ε)⌉₊
          let b := coinBits (L * L) ε
          1 ≤ w ∧ w ≤ L / 4 ∧
            (∫ U, tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
              ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε :=
  eventual_nonunital

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L * L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let δ := ε / (↑n + 1)
        let z := K * log (↑n * (↑n + 1) / ε)
        let f := maskTV L d (window L z) (coinBits n δ)
        let μ := circuitHaar (Fin (circuitEdges L d).length)
        z ≤ k →
        uniformMean k (fun S => ∫ U, f S U ∂μ) ≤ ε ∧
          ∀ t : ℝ, 0 < t → uniformMean k (fun S => μ.real {U | t ≤ f S U}) ≤ ε / t :=
  concrete_fixed_count

/-- Check the finite experiment directly, without going through a probability alias. -/
example {L d : ℕ} (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => output U T w m b seed = z).card : ℝ) /
      Fintype.card (↥T → Fin (2 ^ b)) = (Paper.Seeded.GatePrecision.rule U m b).law T w z :=
  output_law U T w m b z

example (u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
    Paper.Seeded.FinitePrecision.normalize u v = 1 / 2 := by
  simp [Paper.Seeded.FinitePrecision.normalize, max_eq_left hu, max_eq_left hv]

example {L : ℕ} (q : WindowRule L) (w : ℕ) (z : ↥(∅ : Finset (Site L)) → Bool) :
    q.law ∅ w z = 1 := by simp [WindowRule.law]

example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * countMass n 0 0 :=
  mode_mass (by norm_num) (by norm_num) (Nat.zero_le _) (by simp)

example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * countMass n 1 n :=
  mode_mass (by norm_num) le_rfl le_rfl (by simp)

example : tickets 5 0 0 = 16 ∧ tickets 5 1 2 = 10 ∧ tickets 5 1 0 = 32 := by decide

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / (ε / 2))⌉₊
          let b := coinBits (L * L) (ε / 2)
          let μ := circuitHaar (Fin (circuitEdges L d).length)
          1 ≤ w ∧ w ≤ L / 4 ∧ Integrable ((fun U : Gates L d => tv (noisyBorn N (circuitState L d U))
              (fill (down b (gammaEff N)) (down b (fillBias N))
                (seedLaw (Paper.Seeded.FinitePrecision.rotated N U) w (L * L + b) b)))) μ ∧
            (∫ U, (fun U : Gates L d => tv (noisyBorn N (circuitState L d U))
              (fill (down b (gammaEff N)) (down b (fillBias N))
                (seedLaw (Paper.Seeded.FinitePrecision.rotated N U) w (L * L + b) b))) U ∂μ) ≤ ε :=
  Paper.Seeded.Readout.finite_nonunital

end Audit.Seeded

namespace Audit.SeededArxiv
open Real Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.AdaptiveWindow
open Paper.Seeded.FinitePrecision Paper.Seeded.SpecialHaar Paper.Seeded.Consequences Paper.Seeded.FixedCount
open Paper.Seeded.ProductEffects Paper.Seeded.ProductSampler Paper.Seeded.ObservableMean

-- Fixed cycle, Fig. 1a, read with a zero-based origin at the top left.
example (L : ℕ) :
    matchingEdges L 0 = horizMatching L 0 ∧ matchingEdges L 1 = horizMatching L 1 ∧
    matchingEdges L 2 = vertMatching L 1 ∧ matchingEdges L 3 = vertMatching L 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

example : gateSU.IsHaarMeasure ∧ IsProbabilityMeasure gateSU := gateSU_haar
example (ι : Type) [Fintype ι] : ∀ᵐ U ∂circuitSU ι, ∀ j, (U j).val.det = 1 :=
  circuitSU_det ι

example (L : ℕ) (z : ℝ) : window L z = if ⌈z⌉₊ ≤ L/4 then ⌈z⌉₊ else L := rfl

-- Methods Eq. (11a). No size factor on the second exponential.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      (∫ U, (∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Seeded.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
        ∂circuitSU (Fin (circuitEdges L d).length)) ≤
        C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) :=
  Paper.Seeded.SpecialRefined.refined

-- Both bounds with identical depth constants, including fair filling.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      let n : ℝ := ↑(L*L)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let E := ∫ U, Paper.Seeded.SpecialRefined.retainedTV L d w γ U ∂μ
      let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
      Integrable (Paper.Seeded.SpecialRefined.filledTV L d w γ) μ ∧ Integrable (Paper.Seeded.SpecialRefined.retainedTV L d w γ) μ ∧
      (∫ U, Paper.Seeded.SpecialRefined.filledTV L d w γ U ∂μ) ≤ E ∧ E ≤ sharp ∧
      sharp ≤ C * n^3 * (exp (-c*w) + exp (-c*(n*γ))) :=
  Paper.Seeded.ArxivBounds.both

-- Theorem 2. TV of the actual readout law after dyadic rounding.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1), K * log (2/ε) ≤ ↑(L*L) * γ →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let N := depolarizingChannel γ hg hg'
      Integrable (Paper.Seeded.Readout.error L d N w b) μ ∧ (∫ U, tv (noisyBorn N (circuitState L d U)) (Paper.Seeded.Readout.channel N w b U) ∂μ) ≤ ε :=
  Paper.Seeded.ArxivTwo.depolarizing

-- Fixed accuracy. Witnesses on the short branch for all sufficiently large grids.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n : ℝ := ↑(L*L)
      let γ := K * log (2/ε) / n
      let w := ⌈K * log (2*n/ε)⌉₊
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      2 ≤ L ∧ 0 < γ ∧ n * γ = K * log (2/ε) ∧ 1 ≤ w ∧ w ≤ L/4 ∧
      (∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)) = K * log (2/ε) ∧
      (∑ S : Finset (Site L), maskWeight (down b γ) S * (S.card : ℝ)) ≤ K * log (2/ε) ∧
      ∃ h0 : 0 ≤ γ, ∃ h1 : γ ≤ 1,
        let N := depolarizingChannel γ h0 h1
        Integrable (Paper.Seeded.Readout.error L d N w b) μ ∧ (∫ U, Paper.Seeded.Readout.error L d N w b U ∂μ) ≤ ε :=
  Paper.Seeded.ArxivTwo.constant_count

-- Corollary on uniform fixed-size masks. Probability is joint in the mask and circuit.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (L k : ℕ), 2 ≤ L → k ≤ L*L →
        let n := L*L
        let C := K * (a+b+3)
        let ε := (n : ℝ) ^ (-(a+b))
        let δ := ε / (↑n + 1)
        let w := window L (K * log (2 * ↑n / δ))
        let f := maskTV L d w (coinBits n (δ/2))
        let ν := circuitSU (Fin (circuitEdges L d).length)
        C * log n ≤ k →
        (w : ℝ) ≤ 4 * (C * log n + 1) ∧
        uniformMean k (fun S => ν.real {U | (n : ℝ) ^ (-a) < f S U}) ≤ (n : ℝ) ^ (-b) ∧
        1 - (n : ℝ) ^ (-b) ≤ uniformMean k (fun S => ν.real {U | f S U ≤ (n : ℝ) ^ (-a)}) :=
  Paper.Seeded.SpecialMarginal.marginals

-- Corollary on homogeneous readout.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      K * log (2/ε) ≤ ↑(L*L) * gammaEff N →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      Integrable (Paper.Seeded.Readout.error L d N w b) μ ∧ (∫ U, Paper.Seeded.Readout.error L d N w b U ∂μ) ≤ ε :=
  Paper.Seeded.ArxivTwo.channel

-- Fixed nonunital channel and any positive real exponent.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ N : QubitChannel, applyChannel N 1 ≠ 1 → ∀ a : ℝ, 0 < a →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let n : ℝ := ↑(L * L)
          let ε := n ^ (-a)
          let w := ⌈K * log (2*n/ε)⌉₊
          let b := coinBits (L * L) (ε/2)
          let μ := circuitSU (Fin (circuitEdges L d).length)
          K * log (2/ε) ≤ n * gammaEff N ∧ 1 ≤ w ∧ w ≤ L/4 ∧
            Integrable (Paper.Seeded.Readout.error L d N w b) μ ∧ (∫ U, Paper.Seeded.Readout.error L d N w b U ∂μ) ≤ ε :=
  Paper.Seeded.SpecialNonunital.inverse_polynomial

-- Product bases and site-dependent channels.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (N : Site L → QubitChannel) (W : Site L → Gate Qubit)
        (ε : ℝ), 0 < ε → ε ≤ 1 →
      let M := fun i => postRotate (N i) (W i)
      let g := minRate M
      K * log (2/ε) ≤ ↑(L*L) * g →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let F := fun U => tv (target M U) (sampler M hL hd g w b U)
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε :=
  Paper.Seeded.ProductSampler.sampling

-- Mean absolute error, exact and approximate function values.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (W : Site L → Gate Qubit) (ε γ : ℝ),
      0 < ε → ε ≤ 1 → ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      3*K * log (2/ε) ≤ ↑(L*L) * γ →
      ∀ f : (Site L → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      let δ := ε/3
      let M := fun i => postRotate (depolarizingChannel γ hg hg') (W i)
      let w := window L (K * log (2 * ↑(L*L) / δ))
      let b := coinBits (L*L) (δ/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let p := target (d:=d) M
      let q := sampler M hL hd γ w b
      let F := fun U => mae ⌈1/δ^2⌉₊ (p U) (q U) f
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε ∧
        ∀ f' : (Site L → Bool) → ℝ, (∀ x, |f' x - f x| ≤ δ/2) →
        let G := fun U => roundedMAE ⌈4/δ^2⌉₊ (p U) (q U) f f'
        Integrable G μ ∧ (∫ U, G U ∂μ) ≤ ε :=
  Paper.Seeded.ArxivObservable.diagonal

open scoped Matrix.L2OpNorm Kronecker
open Paper.Seeded.PairedParity

-- Two halves may carry arbitrary operators, including nondiagonal ones.
example {m r : ℕ} (P Q : Fin r → Half m)
    (he : ‖observable m - ∑ k, P k ⊗ₖ Q k‖ ≤ 1/2) :
    3/4 * (2 : ℝ)^m ≤ (r : ℝ) :=
  Paper.Seeded.PairedParity.half_error P Q he

end Audit.SeededArxiv

namespace Audit.SeededColumns
open Real Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.FinitePrecision Paper.Seeded.SpecialHaar
open Paper.Seeded.ColumnReadout Paper.Seeded.ColumnParameters Paper.Seeded.ColumnPrecision Paper.Seeded.ColumnOracle
open Paper.Seeded.IntegerQuery Paper.Seeded.ColumnPack Paper.Seeded.ChannelsConcrete

-- Both components of a query. Keep the original numerator on the right.
example {L H : ℕ} (gs : List (WordGate L)) (h : Fits gs H) (M : ℕ)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    (Paper.Seeded.ColumnContract.run H M gs A i x s).val = (numerator gs A i x s : GaussianInt) :=
  Paper.Seeded.ColumnContract.run_eq h M A i x s

-- The bit transfer refines the actual shared word tables and their charge.
example {α : Type} [Inhabited α] [DecidableEq α] (k : ℕ) (xs : List α)
    (L : ℕ) (f : Paper.Seeded.ColumnDP.Factor α) (M : ℕ)
    (hk : (Paper.Seeded.ColumnDP.execute xs L f M).peak ≤ 2^k) :
    (Paper.Seeded.ColumnRefine.execute k xs L f M).val = (Paper.Seeded.ColumnDP.execute xs L f M).val ∧
    (Paper.Seeded.ColumnRefine.execute k xs L f M).ops ≤
      (Paper.Seeded.ColumnDP.execute xs L f M).ops * (16 * (100 * (2*k+4+2)^2)) :=
  Paper.Seeded.ColumnRefine.refine_execute k xs L f M hk

-- Hold the tolerance and integer schedule fixed before varying the
-- lattice, rate, approximate answers and seeds. Expand the input error,
-- total time and true output law independently of the top-level wrappers.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ t : ℕ, 0 < (t:ℝ)/log 2 ∧
      ∀ A r : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ m : ℕ, ε/2 ≤ 1/2^m ∧ 1/2^m ≤ ε ∧
      ∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      3 * ((t:ℝ)/log 2) * log (2/ε) ≤ ↑(L*L) * γ →
      let b := Nat.log2 (L*L) + 1 + m + 3
      let p := L*L + 1 + 6*(d*(L*L)) + (L*L+b)
      Fintype.card (Seeds L b) = 2^(3*(L*L)*b) ∧
      (∃ (E : Encoder) (y : ℤ), Measurable E ∧ Accurate p E ∧
        |(y:ℝ)/2^(b+1)-γ| ≤ 1/2^(b+1)) ∧
      ∀ (E : Encoder) (y : ℤ), Measurable E →
        (∀ (G : Gate EdgeSpace) (u v : EdgeSpace),
          |((E G u v).1 : ℝ)/2^(p+2) - (G.val u v).re| ≤ 1/2^(p+2) ∧
          |((E G u v).2 : ℝ)/2^(p+2) - (G.val u v).im| ≤ 1/2^(p+2)) →
        |(y:ℝ)/2^(b+1)-γ| ≤ 1/2^(b+1) →
        (∀ (U : Gates L d) (a : Seeds L b),
          ((↑(Paper.Seeded.ColumnTime.queryBill A r d b (coded E U) +
            (Paper.Seeded.ColumnProgram.sample t d m (coded E U) y a).ops)) : ℝ) ≤ C * (↑(L*L)/ε)^q) ∧
        let μ := circuitSU (Fin (circuitEdges L d).length)
        let f := fun U : Gates L d =>
          tv (noisyBorn (depolarizingChannel γ hg hg') (circuitState L d U))
            (prob (fun a : Seeds L b => (Paper.Seeded.ColumnProgram.sample t d m (coded E U) y a).val))
        Integrable f μ ∧ (∫ U, f U ∂μ) ≤ ε :=
  Paper.Seeded.ColumnTheorem.polynomial_time

end Audit.SeededColumns

namespace Audit.Release
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.MainTheorems

section UniformSampling
open scoped Paper.ReleaseEncoding
open Filter Paper.CycleCircuit Paper.CyclePrecision Paper.ReleaseUniform
open Paper.ReleaseRates (InversePowers FixedErrors)
open Paper.ReleaseEncoding (Sampling RegularTables Tables Sound)
open Paper.OracleInput (digitFactor)
open Paper.RouteQuantifiers (size)
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents first_exists)
open Paper.SpecialUnitary (embed productHaar)
open Paper.UniformAccuracy (FullTape)
variable {d K k A : ℕ} {a c Z R B : ℝ}

example (hZ : 0 < Z) :
    (∀ᶠ L in atTop, Sufficient Z (L*L) (c*log (size L)/size L) (size L ^ (-a))) ↔
      Z*a < c :=
  Paper.ReleaseRates.test_iff hZ

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ P : ℝ, 0 < P ∧ ∃ p : ℕ,
        InversePowers d K T j Z P p ∧ FixedErrors d K T j Z P p :=
  Paper.ReleaseRates.abstract_rates hd

example (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ) (Z : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧ 0 < Z ∧
      Paper.ArxivResults.Results d C c K Z ∧
      ∃ (A k : ℕ) (R : ℝ), 0 < k ∧ 0 < R ∧
      ∀ T j : ℕ,
        (∃ P : ℝ, 0 < P ∧ ∃ p : ℕ,
          InversePowers d K T j Z P p ∧ FixedErrors d K T j Z P p) ∧
        (∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Sampling d K A k R T j B q) :=
  Paper.ReleaseEncoding.complete hd

-- Specialize to prepaid words. Check the order of the quantifiers, the
-- exact cardinality, price on every tape, the two averaging operations,
-- and both probability statements without relying on the name Sampling.
example {q : ℕ} (H : Sampling d K A k R 0 0 B q)
    (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1) (b : ℕ → Bool) (hb : Represents b ε) :
    let m := cells k (first_exists hb he)
    let w := fun i : Fin m => b i.val
    ∃ hw : ∃ i, Paper.ReleaseUniform.pad w i = true,
    let p := prepare k w hw
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
    ∀ γ : ℝ, ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1),
    let n := L*L
    let μ := productHaar (Index σ L d)
    Fintype.card ((Fin m → Bool) × Tables σ L d p.M × FullTape L p.M) =
      2 ^ Paper.ReleaseEncoding.count σ L d m p.M ∧
    (∃ y : Ensemble σ L d → Tables σ L d p.M, RegularTables y ∧ ∀ X, Sound X γ (y X)) ∧
    (∀ (X : Ensemble σ L d) (y : Tables σ L d p.M), Sound X γ y →
      ∀ s : FullTape L p.M, ((Paper.ReleaseEncoding.sample 0 0 K A p y s).2:ℝ) ≤ B*(↑n/ε)^q) ∧
    (R*log (1/ε) ≤ n*γ →
      Paper.ReleaseEncoding.count σ L d m p.M ≤
        Paper.ReleaseEncoding.budget d k (digitFactor d (factor R))*n^2 ∧
      ∀ y : Ensemble σ L d → Tables σ L d p.M, RegularTables y →
        (∀ X, Sound X γ (y X)) →
        let f := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
          (state σ L d (embed X))) (Paper.LabelWords.empirical
            (fun s => (Paper.ReleaseEncoding.sample 0 0 K A p (y X) s).1))
        Measurable f ∧ Integrable f μ ∧ (∫ X, f X ∂μ) ≤ ε ∧
        ∀ t : ℝ, 0 < t → μ.real {X | t < f X} ≤ ε/t ∧ 1-ε/t ≤ μ.real {X | f X ≤ t}) :=
  (H ε he hu).2 b hb

example {L : ℕ} {γ ε : ℝ} (hR : 0 < R) (hL : 1 ≤ L) (he : 0 < ε)
    (hr : R*log (↑(L*L)/ε) ≤ ↑(L*L)*γ) :
    R*log (1/ε) ≤ ↑(L*L)*γ :=
  Paper.ReleaseEncoding.basic_rate hR hL he hr
end UniformSampling

section PhysicalRows
open Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.GroupOrder (Partition blockSites)
open Paper.ReleaseRows (joint conditional successes)
open Paper.DepthGeometry (Cyclic)
variable {L N D w d : ℕ} {γ : ℝ} {i : Site L} {B : Finset (Site L)}

example (G : Partition L N D) (j : ℕ) :
    j < Paper.ReleaseRows.count G w i ↔
      j < N ∧ ∀ c < N, blockSites G (j,c) ⊆ oldOf w i :=
  Paper.ReleaseRows.complete_iff G w i j

example (G : Partition L N D) (hB : B ⊆ windowOf w i) (h₀ : 0 < γ) (h₁ : γ < 1)
    (m : ℕ) :
    let k := Paper.ReleaseRows.count G w i
    let p := 1-(1-γ)^N
    conditional G γ w i B (fun J S => if successes J S = m then 1 else 0) =
      (k.choose m : ℝ) * p^m * (1-p)^(k-m) :=
  Paper.ReleaseRows.binomial G hB
    ((Paper.ReleaseRows.observation_pos hB h₀.le h₁.le).mpr ⟨h₁,Or.inl h₀⟩) m

example (G : Partition L N D) (hB : B ⊆ windowOf w i) (h₀ : 0 < γ) (h₁ : γ < 1)
    (hl : 16*D ≤ L) (ht : L < 2*(i.1.val+1)) (hw : 4*w ≤ L) :
    let μ := conditional G γ w i B (fun J S => (successes J S : ℝ))
    let v := min ((L:ℝ)^2 * γ) L
    (1-Real.exp (-1))/(8*(D:ℝ)^2) * v ≤ μ ∧ μ ≤ v :=
  Paper.ReleaseRows.mean_order G hB
    ((Paper.ReleaseRows.observation_pos hB h₀.le h₁.le).mpr ⟨h₁,Or.inl h₀⟩)
    h₀.le h₁.le hl ht hw

example (G : Partition L N D) (ht : i.1.val = 0) :
    conditional G (1/2) w i (windowOf w i) (fun J S => (successes J S : ℝ)) = 0 :=
  Paper.ReleaseRows.early_zero G (Finset.Subset.refl _)
    ((Paper.ReleaseRows.observation_pos (Finset.Subset.refl _) (by norm_num) (by norm_num)).mpr
      ⟨by norm_num, Or.inr rfl⟩) (by omega)

example (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {L w : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}, Cyclic σ → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
    ∀ (W : Site L → Gate Qubit) (i : Site L),
      let n := (↑(L*L):ℝ)
      let M := C*n^2*(Real.exp (-c*w) + Real.exp (-c*(n*γ)))
      (∀ B ⊆ windowOf w i, 0 < joint γ w i B (fun _ => 1) →
        (∑ S : Finset (Site L), if i ∉ S ∧ retainedWindow (Finset.univ \ S) w i = B
          then FinalLayer.maskWeight γ S * Paper.NewBand.shift σ d w W i S else 0) /
          joint γ w i B (fun _ => 1) ≤ M) ∧
      (∑ S : Finset (Site L), FinalLayer.maskWeight γ S * Paper.NewBand.shift σ d w W i S) ≤
        (1-γ)*M :=
  Paper.ReleaseRows.sweep_550 hd

end PhysicalRows

section CompleteBandRows
open Paper.Circuit
open Paper.GroupOrder (Partition blockSites oldRegion blockOf pastRows)
open Paper.ReleaseRows (Picks successes)
open Paper.ReleaseRows.Band (anchor)
variable {L N D w : ℕ} {G : Partition L N D} {i : Site L}

example (j : ℕ) :
    j ∈ pastRows G w (blockOf G i).1 ↔
      j < N ∧ ∀ c < N, blockSites G (j,c) ⊆ oldRegion G w (blockOf G i).1 :=
  Paper.ReleaseRows.Band.complete G w i j

example (J : Picks G w (anchor G i)) {R : Finset (Site L)}
    (hR : R ⊆ Finset.univ \ oldRegion G w (blockOf G i).1) (γ a : ℝ) :
    let X := Finset.univ \ oldRegion G w (blockOf G i).1
    let b := (pastRows G w (blockOf G i).1).card
    let f := N - ((blockOf G i).1+1)
    let t := N - ((blockOf G i).2+1)
    (∑ S : Finset (Site L), if S ∩ X = R then
      FinalLayer.maskWeight γ S * a^min w (f+t+successes J S) else 0) =
      Paper.SingleSiteConcrete.maskWeightOn X γ R *
        FinalLayer.trials (1-(1-γ)^N) b (fun z => a^min w (f+t+z)) :=
  Paper.ReleaseRows.Band.cap_mean J hR γ a

end CompleteBandRows

section ChannelCorollaries
open Filter Paper.Circuit Paper.CycleCircuit
open Paper.ReviewBlockorder (QMap CPTP)
open Paper.SpecialUnitary (productHaar embed)
open Paper.DepthGeometry (Cyclic)
open Paper.NewObservable (Given minimum bound triple traceError productLaw)
open Paper.ReleaseCorollary (AtAccuracy seedBits)
open Paper.ArticleEvaluator (Model Evaluation)
open Paper.AccuracyInput (Represents first_exists)
variable {d K T j P k C q B u L : ℕ} {σ : ℕ → Fin 4} {ε : ℝ}

example (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j P k : ℕ, ∃ C q B u : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L : ℕ), 1 ≤ L →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ [Nonempty (Site L)] (Φ : Site L → QMap)
      (h : ∀ i, CPTP (Φ i)) (V : Site L → Gate Qubit),
      Z * Real.log (2/ε) / ↑(L*L) ≤ minimum h V →
      AtAccuracy σ d K T j P k C q B u Φ V ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.ReleaseCorollary.product hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j P k
  obtain ⟨C,q,B,u,h⟩ := H T j P k
  refine ⟨C,q,B,u,?_⟩
  intro σ hσ L hL ε he hu _ Φ hΦ V hr
  exact h hσ L hL ε he hu Φ hΦ V
    (Or.inl ((Paper.NewObservable.rate_iff (Nat.mul_pos hL hL)).mp hr))

example {Φ : Site L → QMap} {V : Site L → Gate Qubit}
    (H : AtAccuracy σ d K T j P k C q B u Φ V ε)
    (he : 0 < ε) (bits : ℕ → Bool) (hb : Represents bits ε) :
    let t := triple (Paper.AccuracyInput.read bits (first_exists hb he)).1
    ∀ o : Paper.CyclePrecision.Ensemble σ L d → Paper.EffectSampler.Service σ L d,
    Paper.EffectSampler.Service.Regular o → (∀ S, (o S).effects t.1 = (o 1).effects t.1) →
    (∀ S, Given (o S) (embed S) Φ V T j) →
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    (∫ S, FinalLayer.tv (productLaw Φ V (ψ S)) ((o S).distribution K t.1) ∂μ) ≤ ε/3 ∧
    ∀ (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    (∀ x, |f x| ≤ 1) → Model g (L*L) P k f →
      (∫ S, traceError Φ V (ψ S) (o S) K t.1 f g ∂μ) ≤ ε := by
  intro t o ho hs hg μ ψ
  obtain ⟨_,_,_,hTV,_,_,ha⟩ := H he bits hb o ho hs hg
  exact ⟨hTV,fun f g hf hm => (ha f g hf hm).2.2⟩

example (hd : 550 ≤ d) :
    ∃ K : ℕ, 0 < K ∧
    ∀ (T j P k : ℕ) (a : ℝ), 0 < a → ∃ C q B u b p : ℕ,
    ∀ (Φ : QMap), CPTP Φ → Φ 1 ≠ 1 → ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let e := (n:ℝ)^(-a)
      0 < e ∧ e ≤ 1 ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ V : Site L → Gate Qubit,
        AtAccuracy σ d K T j P k C q B u (fun _ : Site L => Φ) V e) ∧
      bound n C q e ≤ ↑(b*n^p) ∧ bound n B u e ≤ ↑(b*n^p) ∧
      ∀ m : ℕ, (m:ℝ) ≤ 6/e → seedBits n m ≤ b*n^p :=
  Paper.ReleaseCorollary.inverse_power hd

end ChannelCorollaries

section MatchingExposure
open Paper.AllToAll Paper.ReleaseMixing
variable {V : Type} [LinearOrder V] [Fintype V] {W R H : Finset V}
  {P M : Finset (V × V)} {j : ℕ}

example (h : Exposure H j W R P) (hw : Even W.card) :
    0 < (completions W P).card ∧ (completions W P).card = (pairings R).card ∧
    ∀ f : Finset (V × V) → ℝ,
      ((completions W P).card : ℝ)⁻¹ * (∑ M ∈ completions W P, f (M \ P)) = pairingAvg R f :=
  conditional_law h hw

example (hm : Perfect W M) (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card)
    (hj : j ≤ ⌈((W ∩ H).card : ℝ) / 2⌉₊) :
    ∃ R P, Exposure H j W R P ∧ P ⊆ M ∧ prefixCount j W H M = crossings H P :=
  prefix_exists hm hle hj

example (h : Exposure H j W R P) (hw : Even W.card) (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card)
    (hj : j < ⌈((W ∩ H).card : ℝ) / 2⌉₊) :
    0 < (completions W P).card ∧ (R ∩ H).Nonempty ∧
    ∀ x ∈ R ∩ H,
      let p := givenEdges W P (partnerTest R x (fun y => if y ∈ Hᶜ then 1 else 0))
      let m := givenEdges W P (partnerTest R x (fun y => edgeFactor H (edge x y)))
      p = ((R ∩ Hᶜ).card : ℝ) / ((R ∩ H).card + ((R ∩ Hᶜ).card : ℝ) - 1) ∧
      1/2 ≤ p ∧ m = 1 - p/5 ∧ m ≤ 9/10 :=
  conditional_crossing h hw hle hj

end MatchingExposure

section DepthEnding
open Real MeasureTheory FinalLayer Paper.GroupAssembly
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.NewBounds
open Paper.SpecialUnitary (embed productHaar)

example {d : ℕ} (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ (perm : Equiv.Perm (Fin 4)) (e : Fin 4),
    let σ := ending perm e d
    σ (d - 1) = perm e ∧
    ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → 1 ≤ w → 4*w ≤ L → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
      let μ := productHaar (Index σ L d)
      let f := fun X => retainedTV σ L d w γ (embed X)
      let g := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
        (state σ L d (embed X))) (fillLaw w γ (1/2) (born σ L d (embed X)))
      let n : ℝ := ↑(L*L)
      let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
      let basic := C * n^3 * (exp (-c*w) + exp (-c*(n*γ)))
      Integrable f μ ∧ Integrable g μ ∧
      (∀ X, g X ≤ f X) ∧ (∫ X, g X ∂μ) ≤ (∫ X, f X ∂μ) ∧
      (∫ X, f X ∂μ) ≤ sharp ∧ (∫ X, g X ∂μ) ≤ sharp ∧
      (∫ X, f X ∂μ) ≤ basic ∧ (∫ X, g X ∂μ) ≤ basic := by
  obtain ⟨C,c,hC,hc,bounds⟩ := joint hd
  exact ⟨C,c,hC,hc, fun perm e => ⟨ending_last perm e d,fun L w γ hL _ hw =>
    bounds (ending_cyclic perm e d) L w γ hL (by omega)⟩⟩

end DepthEnding

section PatchReports
open Paper.ObservableMean Paper.ProtocolWeight Paper.Empirical.Patch
open Paper.ReleasePatch Paper.Empirical
variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r))
  (G : ∀ r, Paper.RouteEstimates.Sycamore.Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V)

example (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    mean (Coupled.run M G loc w γ q B m) (Coupled.xebReport M G B m d) =
      mean (iid (Report.sampledOutput M G loc w γ q d))
        (fun xs : Fin (m d) → Outcome V =>
          Calibration.instanceScore (atCut M G d (fun r => (M r).z)) (fun r j => xs j r)) :=
  Report.report_mean M G loc w γ q hq hG hd hB hm

example (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    let P := Report.exactOutput M G γ q d
    let Q := Report.sampledOutput M G loc w γ q d
    let u := Coupled.run M G loc w γ q B m
    let ε := mean u (Coupled.tvReport M G loc w B m d)
    let F := mean u (Coupled.xebReport M G B m d)
    let f := scores (M := m d) (Report.reference M G d)
    let c := (Fintype.card R : ℝ) * ∏ r, (2 : ℝ) ^ Fintype.card (V r)
    Normalized P ∧ Normalized Q ∧ tv P Q ≤ ε ∧
      |F - mean (iid P) f| ≤ c * ε ∧
      ∀ H : Outcome V → ℝ, Normalized H →
        |tv H Q - tv H P| ≤ ε ∧ |F - mean (iid H) f| ≤ c * (ε + tv H P) :=
  Report.transfer M G loc w γ q hγ hq hG hd hB hm

end PatchReports

section PatchLimits
open Paper.ObservableMean Paper.ReleasePatch Paper.Empirical.Patch Paper.Empirical
variable {R : Type} [Fintype R] [DecidableEq R] {L M N : ℕ}

example (r₀ : R) (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (loc : ∀ _ : R, Bool ↪ Site L) (w : ℕ) (hm : 0 < M) (hn : 0 < N) :
    let gs := benchmark r₀ v hv
    let γ : Rates (fun _ : R => Bool) := fun _ _ => 1
    let q := resetBias (output R false)
    let Q := sample gs loc γ q w
    let H := point (output R true)
    target gs γ q = Q ∧ estimate gs loc γ w = 0 ∧ tv Q H = 1 ∧
      ∀ (xs : Fin M → Outcome (fun _ : R => Bool))
        (ys : Fin N → Outcome (fun _ : R => Bool)), iid Q xs ≠ 0 → iid H ys ≠ 0 →
          scores gs xs = v ∧ scores gs ys = v := by
  have h := disjoint_records (u := fun _ : Unit => 1) (by simp)
    (fun _ => benchmark r₀ v hv) loc w r₀ v hv hm hn
  have hs {X : Type} (p : X → ℝ) : push (fun _ : Unit => 1) (fun _ => p) = p := by
    funext x
    simp [push]
  simp only [hs,mean,Fintype.sum_unique,one_mul] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩

example {D : Type} [Fintype D] [Nonempty D] (r₀ : R) (v : D → Fin 20 → ℝ)
    (hv : ∀ d i, v d i ∈ Set.Icc (-1 : ℝ) 1)
    (hp : ∀ d, 0 < Calibration.twenty (v d))
    (m : D → Fin 20 → ℕ) (hm : ∀ d i, 0 < m d i) (b : Bool)
    (x : D → ℝ) (hx : 0 < Fit.spread x) (t : ℝ) :
    let s := Paper.ReleasePatch.series r₀ v hv m b
    let μ := fun d => Calibration.twenty (s d)
    s = v ∧ (∀ d, μ d = Calibration.twenty (v d) ∧
        circuitSE id (s d) = circuitSE id (v d)) ∧
      1 - Fit.exponential x μ (t + 1) / Fit.exponential x μ t =
        Fit.decay x (fun d => Calibration.twenty (v d)) :=
  reported_curve r₀ v hv hp m hm b x hx t

open Paper.ReleasePatch.Deletion in
example {i j : R} (h : i ≠ j) (loc : ∀ _ : R, Unit ↪ Site L) (w : ℕ) (hm : 0 < M) :
    let γ : Rates (fun _ : R => Unit) := fun _ _ => 0
    let q : Rates (fun _ : R => Unit) := fun _ _ => 1/2
    tv (full (circuit h true)) (full (circuit h false)) = 1 ∧
    cut (circuit h true) = cut (circuit h false) ∧
    ∀ b, let gs := cut (circuit h b)
         target gs γ q = point (record i) ∧ sample gs loc γ q w = point (record i) ∧
         estimate gs loc γ w = 0 ∧ ∀ xs : Fin M → Outcome (fun _ : R => Unit),
           iid (sample gs loc γ q w) xs ≠ 0 → scores gs xs = 1 :=
  removed_gate h loc w hm

end PatchLimits

section CliffordScan
open Paper.ReleaseClifford Paper.Empirical Paper.Empirical.Binary
variable {e : Fin 720 ≃ Generator.Action} {C : Replay.Decoder}
  {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} {draws : ∀ c, Ω → Grid.Batch e c}

example (hC : Replay.Correct C) (h : Grid.IsScan e ρ draws) (c : Grid.Cell) :
    Grid.physicalTV e c ≤ Grid.bound e c ∧
      Paper.ObservableMean.mean ρ (Grid.score e C c ∘ draws c) = Grid.bound e c :=
  Grid.unbiased hC h c

example (hC : Replay.Correct C) (h : Grid.IsScan e ρ draws) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    chance ρ (fun ω => ∃ c, Grid.score e C c (draws c ω) +
      Real.sqrt (Real.log (152 / α) / (2 * Grid.trials c)) ≤ Grid.physicalTV e c) ≤ α :=
  Grid.physical_scan hC h hα

example (hC : Replay.Correct C) (h : Grid.IsScan e ρ draws) :
    chance ρ (fun ω => ∃ c, Grid.score e C c (draws c ω) = 0 ∧
      1 / 64 ≤ Grid.physicalTV e c) ≤ 1 / 20 :=
  Grid.zero_scan hC h

end CliffordScan

section BulkAveraging
open Paper.ReleaseClifford.Bulk Paper.RouteStatistics

example {n L r u v : ℕ} (hn : n = 96 ∨ n = 192) (hu : u + 1 ≤ r)
    (hv : v + 1 ≤ r) (hr : r + 4 ≤ L) (y₀ y₁ target : ℝ) :
    let x := rowExponent n L r u v y₀ y₁ target
    let y := rowExponent n L (r+1) u v y₀ y₁ target
    let G := Paper.ReviewIterate.Windows.work n
      (Paper.Empirical.Fit.interpolate u v y₀ y₁ target)
    let A := (dense n x + dense n y) / 2
    G = Real.sqrt (dense n x * dense n y) ∧ G ≤ A ∧ (G < A ↔ x ≠ y) :=
  interpolated hn hu hv hr y₀ y₁ target

example :
    let G := costAt 4 .center / costAt 8 .center
    let A := arithmeticAt 4 / arithmeticAt 8
    (82000 < G ∧ G < 85000) ∧ (14000 < A ∧ A < 17000) :=
  arithmetic_ratio

end BulkAveraging

section RetainedCosts
open Paper.CycleCircuit Paper.CyclePrecision Paper.CycleColumns
open Paper.OracleInput (request digitFactor)

example (d K R T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L M : ℕ}, 1 ≤ L → request d (L*L) M ≤ R*(L*L) →
      ∀ (U : Paper.CycleCircuit.Gates σ L d) (o : Service σ L d), o.Entries U T j →
      ∀ w ≤ L, ∀ (S : Finset (Site L)) (s : KeptTape S M),
        (Paper.NewCost.keep o K M w S s).2 ≤ B*(L*L+1)^q * 2^(4*(d+1)*min L (w+2*d+1)) :=
  Paper.ReleaseCost.retained_time d K R T j

example (d : ℕ) (a : ℝ) :
    let k := 10*(d+1)
    ∀ {σ : ℕ → Fin 4} {L w : ℕ}, 1 ≤ L → (w : ℝ) ≤ a * log (↑(L*L)) →
      ∀ (U : Paper.CycleCircuit.Gates σ L d) (S : Finset (Site L)) records outcomes,
        let n := L*L
        let D := 2^(k*(2*d+1)) * n^⌈(k:ℝ)*a*log 2⌉₊
        exactWork U S w records outcomes ≤ n * (2*((n+2)*D)+2) :=
  Paper.ReleaseCost.arithmetic_logarithmic d a

example (d T j : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    ∃ B q k : ℕ, ∀ {σ : ℕ → Fin 4} {L : ℕ} {ε : ℝ},
      1 ≤ L → 0 < ε → ε ≤ 1 → Z * log (2/ε) ≤ ↑(L*L) →
      let n := L*L
      let M := ⌈1/ε⌉₊
      let w₀ := ⌈Z * log (2 * ↑n / ε)⌉₊
      let w := if w₀ ≤ L/4 then w₀ else L
      request d n M ≤ digitFactor d Z * n ∧ w ≤ L ∧ w < 4*w₀ ∧
      ∀ (U : Paper.CycleCircuit.Gates σ L d) (o : Service σ L d), o.Entries U T j →
      ∀ S : Finset (Site L),
        let p := Paper.CycleCircuit.born σ L d U
        let P := Paper.Sampler.marginalDist p S
        let Q := Paper.Sampler.rowSampler p S w
        let run := Paper.NewCost.keep o ⌈2*Z⌉₊ M w S
        let output := Paper.LabelWords.empirical (fun s => (run s).1)
        tv P output ≤ tv P Q + ε/4 + ε/8 ∧
        (L/4 < w₀ → w = L ∧ Q = P ∧ tv P output ≤ 3*ε/8) ∧
        ∀ s, ((run s).2 : ℝ) ≤ B*(↑n+1)^q*(↑n/ε)^k :=
  Paper.ReleaseCost.printed_retained d T j hZ

end RetainedCosts

section MethodsReveals
open Paper.SpecialUnitary (embed SU4)
open Paper.CycleCircuit Paper.CycleCircuit.Reveal Paper.ReleaseMethods

variable {L d : ℕ} (σ : ℕ → Fin 4) (U : Index σ L d → SU4)
    {F : Finset (Site L)} {j : Site L} (hj : j ∉ F) (i : Site L) (x : Site L → Bool)

example (hx : 0 < born σ L d (embed U) x) (hb : x j = true) :
    let p := born σ L d (embed U)
    0 < condBitOn p F j x true ∧
    condBitOn p (insert j F) i x true - condBitOn p F i x true =
      bitCovariance p F i j x / condBitOn p F j x true := by
  simpa only [hb, if_true, one_mul] using observed (born_nonneg σ L d (embed U)) hj hx i

example (hm : 0 < marginalOn (born σ L d (embed U)) F x)
    (hz : condBitOn (born σ L d (embed U)) F j x true = 0) :
    let p := born σ L d (embed U)
    bitCovariance p F i j x = 0 ∧
    condBitOn p (insert j F) i (Function.update x j true) true = 1/2 :=
  (branch (born_nonneg σ L d (embed U)) hj hm i true).2.2.1 hz

example (fallback : (↥F → Bool) → Bool → ℝ) :
    let p := born σ L d (embed U)
    let Z := univ.filter (fun z => 0 < marginalDist p F z)
    let post := fun z b =>
      let y := Function.update (pad F z) j b
      if marginalOn p (insert j F) y = 0 then fallback z b
      else condBitOn p (insert j F) i y true
    delta p F i j = ∑ z ∈ Z, marginalDist p F z *
      ∑ b, condBitOn p F j (pad F z) b * |post z b - condBitOn p F i (pad F z) true| :=
  Paper.ReleaseMethods.records (born_nonneg σ L d (embed U)) hj i fallback

example (d : ℕ) :
    let p := born σ L d 1
    let z := fun _ : Site L => false
    let y := Function.update z j true
    marginalOn p F z = 1 ∧ marginalOn p (insert j F) y = 0 ∧
    condBitOn p F j z true = 0 ∧ bitCovariance p F i j z = 0 ∧
    condBitOn p (insert j F) i y true - condBitOn p F i z true = 1/2 ∧
    condBitOn p (insert j F) i y true - condBitOn p F i z true ≠
      bitCovariance p F i j z / condBitOn p F j z true :=
  identity_branch σ d hj i

end MethodsReveals

section FiniteInputCharge
open Paper.AccuracyInput (Represents first_exists)
open Paper.CycleCircuit (edges)
open Paper.CyclePrecision (Ensemble)
open Paper.DepthGeometry (Cyclic)
open Paper.OracleInput (gateBits randomBits)
open Paper.ReleaseEncoding (Tables Sound Sampling)
open Paper.ReleaseUniform (Plan cells pad prepare plan)
open Paper.UniformAccuracy (FullTape)
variable {σ : ℕ → Fin 4} {L d : ℕ}

example (T j K A k : ℕ) {b : ℕ → Bool} (h : ∃ i, b i = true)
    (y : Tables σ L d (plan k b h).M) (s : FullTape L (plan k b h).M) :
    let p := plan k b h
    max k (Nat.find h + 1) + Paper.ReleaseEncoding.length σ L d p.M +
      Paper.ReleaseEncoding.length σ L d 4 +
      (randomBits (L*L) p.M + (1 + randomBits (L*L) 4 + randomBits (L*L) 4)) ≤
        (Paper.ReleaseEncoding.sample T j K A p y s).2 :=
  Paper.ReleaseEncoding.all_bits T j K A k h y s

example (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    let base := Paper.ReleaseEncoding.sample 0 0 K A p y s
    let gates := 32 * (edges σ L d).length
    let cost := Paper.NewBranch.queryBill T j p.M σ L d + Paper.NewBranch.queryBill T j 4 σ L d +
      gates * (T * (L*L + (gateBits L d 4 + 2) + 1)^j)
    Paper.ReleaseEncoding.sample T j K A p y s = (base.1, cost + base.2) :=
  Paper.ReleaseEncoding.tariff T j K A p y s

example (hd : 550 ≤ d) :
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧
    ∀ T j : ℕ, ∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Sampling d K A k R T j B q ∧
    ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 → ∀ (b : ℕ → Bool) (hb : Represents b ε),
      let m := cells k (first_exists hb he)
      let w := fun i : Fin m => b i.val
      ∃ hw : ∃ i, pad w i = true,
      let p := prepare k w hw
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
      (Paper.ReleaseEncoding.count σ L d m p.M : ℝ) ≤ B*(↑(L*L)/ε)^q ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
        ∀ (X : Ensemble σ L d) (y : Tables σ L d p.M), Sound X γ y →
        ∀ s : FullTape L p.M,
          ((Paper.ReleaseEncoding.sample T j K A p y s).2 : ℝ) ≤ B*(↑(L*L)/ε)^q := by
  obtain ⟨K,A,k,R,hK,hk,hR,F⟩ := Paper.ReleaseEncoding.finite_bit hd
  refine ⟨K,A,k,R,hK,hk,hR,?_⟩
  intro T j
  obtain ⟨B,hB,q,H⟩ := F T j
  exact ⟨B,hB,q,H,fun _ he hu _ hb => H.charges he hu hb⟩

end FiniteInputCharge

section RectangularCutProbes
open Paper.ReleaseRectangular Paper.ReviewIterate.Windows
open Paper.Empirical.Fit Paper.ReleaseClifford.Bulk Paper.RouteStatistics

example {H C w : ℕ} (hH : Even H) (hC : 2 ≤ C) (hw : w + 4 ≤ H) :
    let r := H - 3
    peak H C r w [true] + peak H C (r+1) w [true] = 2*(16+4*w) ∧
    peak H C r w [false,true] + peak H C (r+1) w [false,true] = 2*(20+8*w) := by
  obtain ⟨k,hk⟩ := hH
  exact parity hC (by omega) (by omega) (by omega)

example :
    peak 24 8 21 18 [false,true] = 164 ∧ peak 24 8 22 18 [false,true] = 164 ∧
    peak 24 8 21 20 [false,true] = 180 ∧ peak 24 8 22 20 [false,true] = 180 := by
  simp only [peak_eq (show 2 ≤ (8:ℕ) by decide) (show 21 < (24:ℕ) by decide),
    peak_eq (show 2 ≤ (8:ℕ) by decide) (show 22 < (24:ℕ) by decide)]
  decide

example {t : Trial} (ht : t ∈ accepted) (s : Shift) :
    let H := if t.n = 192 then 24 else 16
    let C := if t.n = 192 then 8 else 6
    let vs := if t.n = 192 then [false,true] else [true]
    let a := t.left s
    let b := t.right s
    let f := fun r =>
      let p := fun w => (peak H C r w vs : ℝ)
      if t.idx s = 0 then p b.w else
        interpolate (p a.w) (p b.w) (score s a) (score s b) t.goal
    let x := f (H-3)
    let y := f (H-3+1)
    let G := work t.n (t.width s)
    let A := (dense t.n x + dense t.n y)/2
    G = Real.sqrt (dense t.n x * dense t.n y) ∧ G ≤ A ∧ (G < A ↔ x ≠ y) :=
  plotted ht s

example {t : Trial} (ht : t ∈ accepted) {y : Entry → ℝ} (hy : Within t y) :
    let H : ℝ := ↑(if t.n = 192 then 24 else 16 : ℕ)
    let d : ℝ := ↑(if t.n = 192 then 6 else 4 : ℕ)
    let W : List Trial := [⟨192,1,3⟩,⟨192,2,3⟩,⟨192,2,2⟩,⟨192,4,2⟩]
    ∃ x, IsLeast (feasible t y) x ∧ (H < x + 2*d ↔ t ∈ W) ∧ (x + 2*d < H ↔ t ∉ W) :=
  domain_iff ht hy
end RectangularCutProbes

section PositionProbes
open Paper.ReleaseRectangular Finset
example {H C r j : ℕ} (hC : 2 ≤ C) (hr : r < H) (hj : j < C) (w : ℕ) (vs : List Bool) :
    sitePeak H C r j w vs = 4 * Paper.Empirical.Cuts.sumRows H ⟨r-w,r⟩ vs :=
  (site_peak hC hr hj w vs).trans (peak_eq hC hr w vs)

example :
    let cost := fun w => (↑(16 * ∑ r ∈ range 24, ∑ j ∈ range 8,
      (2:ℕ)^sitePeak 24 8 r j w [false,true]) : ℝ)
    let A := cost 3 / Paper.ReviewIterate.Windows.work 192 3
    let B := cost 4 / Paper.ReviewIterate.Windows.work 192 4
    6.031 < A ∧ A < 6.032 ∧ 0.750 < B ∧ B < 0.751 :=
  Paper.ReleaseRectangular.comparison
end PositionProbes

section ReferenceInputs
open Paper.CyclePrecision (Ensemble)
open Paper.CycleCircuit (Index)
open Paper.ReleaseEncoding (Tables Sound)
open Paper.ReleaseUniform (Plan)
open Paper.UniformAccuracy (FullTape)
variable {σ : ℕ → Fin 4} {L d : ℕ}

-- Arithmetic shortcut in the two mask comparisons, both components checked.
example (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    Paper.ReleaseEvaluation.evaluate T j K A p y s =
      Paper.ReleaseEncoding.sample T j K A p y s :=
  Paper.ReleaseEvaluation.evaluate_eq T j K A p y s

-- The reference does not return a price, so compare the entire string.
example (T j K A : ℕ) (p : Plan) {y : Tables σ L d p.M} (s : FullTape L p.M)
    {X : Ensemble σ L d} {γ : ℝ} (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (h : Sound X γ y) :
    (Paper.ReleaseEncoding.sample T j K A p y s).1 = Paper.ReleaseReference.draw T j K A p y s :=
  Paper.ReleaseReference.draw_eq T j K A p s h₀ h₁ h

-- No service hypothesis or regularity promise for the checked example family.
example (f : Index σ L d → Bool) (full : Bool)
    (T j K A : ℕ) (p : Plan) (s : FullTape L p.M) :
    let y := Paper.ReleaseExamples.tables f full p.M
    Paper.ReleaseReference.draw T j K A p y s = (Paper.ReleaseEncoding.sample T j K A p y s).1 :=
  Paper.ReleaseExamples.draw f full T j K A p s

-- The zero-weight fallback is unchanged by exact integer rescaling.
example (b : ℕ) (c : ℕ) (hc : 0 < c) :
    Paper.IntegerQuery.tickets b (c*0) (c*0) = 2^b / 2 := by
  rw [Paper.ReleaseScale.tickets_eq hc]
  simp [Paper.IntegerQuery.tickets]
-- Signed half ties use Euclidean division, including negative inputs.
example (p : ℕ) (x : ℤ) :
    Paper.OracleInput.quantize p (x,p+1) = (x+1)/2 :=
  Paper.ReleaseHalf.one_extra p x

example (a : Index σ L d → Bool) (T j K A : ℕ) (p : Plan) (s : FullTape L p.M) :
    let y := Paper.ReleaseInterference.tables a p.M
    Sound (Paper.ReleaseInterference.gates a) (1/2) y ∧
      Paper.ReleaseReference.draw T j K A p y s = (Paper.ReleaseEncoding.sample T j K A p y s).1 :=
  ⟨Paper.ReleaseInterference.sound a _,Paper.ReleaseInterference.draw a T j K A p s⟩

end ReferenceInputs

section MaskCharge
open Paper.AccuracyInput (Represents first_exists)
open Paper.CyclePrecision (Ensemble)
open Paper.DepthGeometry (Cyclic)
open Paper.ReadoutSeeds (Seed)
open Paper.ReleaseEncoding (Tables Sound Sampling)
open Paper.ReleaseUniform (Plan cells pad prepare)
open Paper.UniformAccuracy (FullTape)
open Paper.TensorCost (bitMask opCost)
open Paper.LabelWords (empirical)
open Paper.ReleaseMaskCharge (evaluate)
variable {σ : ℕ → Fin 4} {L d W b g u : ℕ} {γ : ℝ}

example (s : Seed L b) (hb : b < W) (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    let S := bitMask W g s.1
    (∑ i, (Paper.TensorCost.Bit.lt W (s.1 i).val g).2) +
      (∑ i ∈ S, (Paper.TensorCost.Bit.le W u (s.2 i).val).2) ≤
      (L*L + S.card) * (32*(W+1)) :=
  (Paper.ReleaseMaskCharge.comparison_cost s (Vector.ofFn fun _ => false) hb hg hu).2.2

example (S : Finset (Site L)) (W : ℕ) :
    8*(2*(L*L)*S.card + 2*(L*L))*opCost W ≤ 32*(L*L+1)^2*opCost W :=
  Paper.ReleaseMaskCharge.scan_room S W

example (T j K A : ℕ) (p : Plan) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {X : Ensemble σ L d} {y : Tables σ L d p.M} (hy : Sound X γ y) (s : FullTape L p.M) :
    (evaluate T j K A p y s).1 = (Paper.ReleaseEncoding.sample T j K A p y s).1 ∧
    (evaluate T j K A p y s).2 ≤ (Paper.ReleaseEncoding.sample T j K A p y s).2 :=
  Paper.ReleaseMaskCharge.evaluate_le T j K A p h₀ h₁ hy s

example (hd : 550 ≤ d) :
    ∃ (K A k : ℕ) (R : ℝ), 0 < K ∧ 0 < k ∧ 0 < R ∧
    ∀ T j : ℕ, ∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, Sampling d K A k R T j B q ∧
    ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 → ∀ (r : ℕ → Bool) (hr : Represents r ε),
    let m := cells k (first_exists hr he)
    let w := fun i : Fin m => r i.val
    ∃ hw : ∃ i, pad w i = true,
    let p := prepare k w hw
    ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ L : ℕ, 1 ≤ L →
    (Paper.ReleaseEncoding.count σ L d m p.M : ℝ) ≤ B*(↑(L*L)/ε)^q ∧
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
      ∀ (X : Ensemble σ L d) (y : Tables σ L d p.M), Sound X γ y →
        empirical (fun s => (evaluate T j K A p y s).1) =
          empirical (fun s => (Paper.ReleaseEncoding.sample T j K A p y s).1) ∧
        ∀ s : FullTape L p.M, ((evaluate T j K A p y s).2 : ℝ) ≤ B*(↑(L*L)/ε)^q := by
  obtain ⟨K,A,k,R,hK,hk,hR,F⟩ := Paper.ReleaseEncoding.finite_bit hd
  refine ⟨K,A,k,R,hK,hk,hR,?_⟩
  intro T j
  obtain ⟨B,hB,q,H⟩ := F T j
  exact ⟨B,hB,q,H,fun _ he hu _ hr => Paper.ReleaseMaskCharge.certified H he hu hr⟩

end MaskCharge

section PauliSpectrumProbe
open Polynomial
example {p : FinalLayer.PairLabel} (hp : p ≠ (0,0)) :
    (FinalLayer.pauli2 p).charpoly = (X - 1)^2 * (X + 1)^2 ∧
      rootMultiplicity 1 (FinalLayer.pauli2 p).charpoly = 2 ∧
      rootMultiplicity (-1) (FinalLayer.pauli2 p).charpoly = 2 :=
  ⟨Paper.ReleasePauliSpectrum.characteristic hp, Paper.ReleasePauliSpectrum.multiplicities hp⟩
end PauliSpectrumProbe

section ReaderCharge
open Paper.ReadoutSeeds (Table context queries)
open Paper.TensorChain (dim probeWire getLayer filterPass owner scanCost)
open Paper.TensorCost (ReaderFits bitRead bitHistory bitWire opCost bitGate bitAdjacent
  digitsIn queryBudgetBits stripDim)
open Paper.IntegerQuery (WordGate numerator)
open Paper.OperationalCost (slots overhead)
open Paper.ReleaseReaderCharge (rate access queryBill)
variable {L d w W r : ℕ}

example (tab : Table L) (A : Finset (Site L)) (i : Site L) (x : Site L → Bool)
    (s : Bool) (v : Site L) (k : Fin (dim w tab.length i)) (h : ReaderFits w tab.length i W) :
    let q := bitRead W w tab.length i k v.1
    let z := bitWire W tab.get A i x s v (bitHistory W w tab.length i k v.1)
    (probeWire tab A i x s v (rate q 0)).1 = z.1 ∧
    (probeWire tab A i x s v (rate q 0)).2 * opCost W +
      ((q 0).2 + (q (Fin.last tab.length)).2 +
        ∑ t : Fin tab.length, ((q t.castSucc).2 + (q t.succ).2)) ≤ z.2 :=
  Paper.ReleaseReaderCharge.wire_cost tab A i x s v k h

example (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) (t : Fin d)
    (g : WordGate L) (h : ReaderFits w d i W) :
    let q := access W w d i j a b
    let u := q g.1
    let v := q g.2.1
    2*((u t.castSucc).2 + (v t.castSucc).2 + (u t.succ).2 + (v t.succ).2) +
      62*opCost W ≤
      (bitGate W t g (bitAdjacent W w d i j a b g.1) (bitAdjacent W w d i j a b g.2.1)).2 :=
  (Nat.le_add_left _ _).trans (Paper.ReleaseReaderCharge.gate_cost i j a b t g h)

example (tab : Table L) (j : ℕ) :
    (∑ t : Fin tab.length,
      let l := getLayer tab t
      let z := filterPass (fun g => decide ((owner g).val = j)) l.1
      z.2 + l.2 + 16) + 8*L + 64 ≤ scanCost L tab.length tab.flatten.length :=
  Paper.ReleaseReaderCharge.filter_cost tab j

example {σ : ℕ → Fin 4} {ls : Table L} {U : Paper.CycleCircuit.Gates σ L d}
    (h : Paper.CyclePrecision.Accurate U r ls) (T : Finset (Site L)) (hw : w ≤ L)
    (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let W := digitsIn L d r b
    let B := context T w i
    let tab := Paper.OracleInput.cone ls B i
    let D := dim w tab.length i
    let y := Paper.OperationalCost.event W tab B w i x s
    y.1 = numerator (queries ls B i) B i x s ∧
    queryBill tab B w i x s W + (slots D L + D)*overhead W ≤ y.2 ∧
    y.2 ≤ 3 * queryBudgetBits (stripDim L d w) L d r b :=
  Paper.ReleaseReaderCharge.event_cost (w := w) h T hw i x s b

end ReaderCharge

end Audit.Release
