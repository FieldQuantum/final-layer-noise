import Paper.EmpiricalSpans
import Paper.EmpiricalSymplectic

/-!
# SM S10. The forward stabilizer frame and the output directions

We propagate each of the input generators Zᵢ through an arbitrary list
of Clifford gates. The X bits of these words span exactly the translations
of the measured support, including after forgetting environment wires.
The proof uses the dual propagation of test Paulis to the all-zero input.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.AllToAll Paper.Sampler
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def wordPhase (a b : Word V) : ℝ := ∏ i, phase (a i) (b i)

/-- The X-bit of I, X, Y and Z is respectively 0, 1, 1 and 0. -/
def xBits (a : Word V) : V → F := fun i => if a i = 0 ∨ a i = 3 then 0 else 1

/-- The Z-bit of I, X, Y and Z is respectively 0, 0, 1 and 1. -/
def zBits (a : Word V) : V → F := fun i => if a i = 0 ∨ a i = 1 then 0 else 1

theorem wordPhase_Z (A : Finset V) (p : Word V) :
    wordPhase (wordZ A) p = directionSign (xBits p) A := by
  have h (i : V) : phase (wordZ A i) (p i) =
      if i ∈ A then (if xBits p i = 0 then (1 : ℝ) else -1) else 1 := by
    by_cases hi : i ∈ A
    · unfold xBits
      generalize p i = a
      fin_cases a <;> simp +decide [wordZ,hi,phase]
    · simp [wordZ,hi,phase]
  simp only [wordPhase,h,directionSign]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one]

theorem wordPhase_singleton (p : Word V) (i : V) :
    wordPhase p (wordZ {i}) = 1 ↔ p i = 0 ∨ p i = 3 := by
  have h : wordPhase p (wordZ {i}) = phase (p i) 3 := by
    rw [wordPhase, Fintype.prod_eq_single i]
    · simp [wordZ]
    intro j hj
    simp [wordZ,hj,phase]
  rw [h]
  generalize p i = a
  fin_cases a <;> simp +decide [phase] <;> norm_num

/-- The two-site factor can be peeled off without requiring an ordering of
all other sites. -/
theorem wordPhase_split (p q : Word V) {e : V × V} (he : e.1 ≠ e.2) :
    wordPhase p q = pairPhase (readPair p e) (readPair q e) *
      ∏ i ∈ (univ.erase e.1).erase e.2, phase (p i) (q i) := by
  have hy : e.2 ∈ univ.erase e.1 := mem_erase.mpr ⟨he.symm, mem_univ _⟩
  unfold wordPhase
  rw [← prod_erase_mul _ _ (mem_univ e.1), ← prod_erase_mul _ _ hy]
  simp only [pairPhase,readPair]
  ring

theorem wordPhase_step (p q : Word V) {e : V × V} (he : e.1 ≠ e.2)
    {U : Gate EdgeSpace} (hu : CliffordGate U) :
    wordPhase (writePair p e (backward U (readPair p e))) q =
      wordPhase p (writePair q e (forward U (readPair q e))) := by
  rw [wordPhase_split _ _ he, wordPhase_split p _ he, read_write _ _ he, read_write _ _ he,
    symplectic (backward_spec hu _) (forward_spec hu _)]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨h₂, hi⟩ := mem_erase.mp hi
  simp [writePair,h₂,(mem_erase.mp hi).1]

abbrev Gates (V : Type) := List (V × V × Gate EdgeSpace)

def CliffordList (gs : Gates V) : Prop :=
  ∀ g ∈ gs, g.1 ≠ g.2.1 ∧ CliffordGate g.2.2

def frameStep (p : Word V) (g : V × V × Gate EdgeSpace) : Word V :=
  let e := (g.1,g.2.1)
  writePair p e (forward g.2.2 (readPair p e))

def frame (gs : Gates V) (i : V) : Word V :=
  gs.foldl frameStep (wordZ {i})

def frameBits (gs : Gates V) (i : V) : V → F := xBits (frame gs i)

def out (gs : Gates V) := bornProb (applyGateList gs (ketZero V))

theorem frame_square (gs : Gates V) (hg : CliffordList gs) (p : Word V) :
    pauliSquare (applyGateList gs (ketZero V)) p = 1 ↔
      ∀ i, wordPhase p (frame gs i) = 1 := by
  induction gs using List.reverseRecOn generalizing p with
  | nil =>
    rw [show applyGateList [] (ketZero V) = ketZero V from rfl, pauliSquare_zero]
    change productOn univ zeroSite p = 1 ↔ ∀ i, wordPhase p (wordZ {i}) = 1
    simp_rw [wordPhase_singleton]
    unfold productOn zeroSite
    rw [Finset.prod_ite_zero]
    split <;> simp_all
  | append_singleton gs g ih =>
    obtain ⟨he, hu⟩ := hg g (by simp)
    have he' : (g.1,g.2.1).1 ≠ (g.1,g.2.1).2 := he
    have hh : applyGateList (gs ++ [g]) (ketZero V) =
        applyGate (g.1,g.2.1) g.2.2 (applyGateList gs (ketZero V)) := by
      simp [applyGateList]
    rw [hh, transport_explicit _ he' _ (backward_spec hu _),
      ih (fun a ha => hg a (by simp [ha]))]
    apply forall_congr'
    intro i
    rw [wordPhase_step _ _ he' hu]
    simp [frame,frameStep]

theorem frame_walsh (gs : Gates V) (hg : CliffordList gs) (A : Finset V) :
    walsh (out gs) A ≠ 0 ↔ ∀ i, directionSign (frameBits gs i) A = 1 := by
  have h := frame_square gs hg (wordZ A)
  rw [pauliSquare_wordZ] at h
  simp_rw [wordPhase_Z] at h
  unfold frameBits
  rw [← h]
  exact ⟨clifford_spectrum gs hg A, fun e h₀ => by rw [out] at h₀; rw [h₀] at e; norm_num at e⟩

theorem frame_directions (gs : Gates V) (hg : CliffordList gs) :
    directions (out gs) = Submodule.span F (Set.range (frameBits gs)) :=
  directions_eq_span _ _ (frame_walsh gs hg)

theorem frame_observed (f : V ↪ E) (gs : Gates E) (hg : CliffordList gs) :
    directions (observed f (out gs)) =
      Submodule.span F (Set.range fun i => frameBits gs i ∘ f) :=
  observed_span f _ _ (frame_walsh gs hg)

open Paper.ObservableMean Paper.MainTheorems

theorem out_nonneg (gs : Gates E) (y : E → Bool) : 0 ≤ out gs y :=
  bornProb_nonneg _ _

theorem out_sum (gs : Gates E) (hg : CliffordList gs) : ∑ y, out gs y = 1 := by
  apply bornProb_sum
  rw [applyGateList_normSq _ (fun g h => (hg g h).1), ketZero_normSq]

variable {L : ℕ}

def frameCount (f : Site L ↪ E) (gs : Gates E) (T : Finset (Site L)) (w : ℕ) : ℝ :=
  ∑ i ∈ T, rankSite (Submodule.span F (Set.range fun j => frameBits gs j ∘ f)) T w i

theorem frame_sum (f : Site L ↪ E) (gs : Gates E) (hg : CliffordList gs)
    (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, bitError (observed f (out gs)) T w i) = frameCount f gs T w := by
  rw [rank_sum (observed_nonneg f (out_nonneg gs)) (observed_sum f (out_sum gs hg))
    (observed_spectrum f (clifford_spectrum gs hg)), frame_observed f gs hg]
  rfl

/-- The rank count is evaluated separately for each trajectory before averaging.
This also permits a trajectory-dependent final readout channel. -/
theorem frame_mixture {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y]
    (f : Site L ↪ E) (gs : Ω → Gates E) (hg : ∀ a, CliffordList (gs a))
    (T : Ω → Finset (Site L)) (w : ℕ) (K : ∀ a, (↥(T a) → Bool) → Y → ℝ)
    (hK : ∀ a, Stochastic (K a)) {u : Ω → ℝ} (hu : ∀ a, 0 ≤ u a) :
    let law := fun a => observed f (out (gs a))
    let target := fun a => marginalDist (law a) (T a)
    let proposal := fun a => rowSampler (law a) (T a) w
    let d := tv (push u (fun a => push (target a) (K a)))
      (push u (fun a => push (proposal a) (K a)))
    let est := mean u (fun a => mean (proposal a) (shortfall (target a) (proposal a)))
    d ≤ est ∧ est ≤ mean u (fun a => frameCount f (gs a) (T a) w) := by
  intro law target proposal d est
  have h := noisy_output_bound law (fun a => observed_nonneg f (out_nonneg (gs a)))
    (fun a => observed_sum f (out_sum (gs a) (hg a))) T w K hK hu
  refine ⟨h.1, h.2.trans_eq ?_⟩
  exact congrArg (mean u) (funext fun a => frame_sum f _ (hg a) _ _)

end
end Paper.Empirical.Binary
