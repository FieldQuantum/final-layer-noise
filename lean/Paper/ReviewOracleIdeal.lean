import Paper.CyclePrecisionKeptService
import Paper.SquareFarFull

/-!
# Passing the empty mask to a retained sampler

These statements hold for arbitrary schedules and include the oracle
program. A single call with all sites retained has exactly its usual
cost. The conditional premise for this reduction is an average of the
mask-specific distances at a sublogarithmic expected loss count.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset Real MeasureTheory Filter Topology FinalLayer Paper.Circuit Paper.Sampler
open Paper.CycleCircuit Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (embed productHaar)
open Paper.SquareFar (fullEquiv tv_full emptyProbability empty_mask_le costExponent Sublog)
noncomputable section
variable {σ : ℕ → Fin 4} {L d K M T j : ℕ} {γ : ℝ}

abbrev Laws (σ : ℕ → Fin 4) (L d : ℕ) :=
  ∀ R : Finset (Site L), Ensemble σ L d → (↥R → Bool) → ℝ

def distance (Q : Laws σ L d) (R : Finset (Site L)) (X : Ensemble σ L d) :=
  tv (marginalDist (born σ L d (embed X)) R) (Q R X)

def full (Q : Laws σ L d) :=
  ∫ X, tv (born σ L d (embed X)) (fun x => Q univ X (fullEquiv _ x)) ∂productHaar (Index σ L d)

def masked (Q : Laws σ L d) (γ : ℝ) :=
  ∫ X, ∑ S : Finset (Site L), maskWeight γ S * distance Q (univ \ S) X
    ∂productHaar (Index σ L d)

theorem isolate (Q : Laws σ L d)
    (hi : ∀ R, Integrable (distance Q R) (productHaar (Index σ L d)))
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (1-γ)^(L*L) * full Q ≤ masked Q γ := by
  unfold masked full
  rw [integral_finset_sum _ (fun S _ => (hi _).const_mul _)]
  simp_rw [integral_const_mul]
  have h := empty_mask_le h0 h1
    (fun S => ∫ X, distance Q (univ \ S) X ∂productHaar (Index σ L d))
    (fun _ => integral_nonneg fun _ =>
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
  have hn : univ \ (∅ : Finset (Site L)) = univ := by ext; simp
  have ht : distance Q univ =
      fun X => tv (born σ L d (embed X)) (fun x => Q univ X (fullEquiv _ x)) :=
    funext fun _ => tv_full _ _
  simpa only [emptyProbability,Site,Fintype.card_prod,Fintype.card_fin,hn,ht] using h

theorem retained_empty (σ : ℕ → Fin 4) (L d w : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    let Q : Laws σ L d := fun R X => rowSampler (born σ L d (embed X)) R w
    (1-γ)^(L*L) * full Q ≤ retainedError σ L d w γ := by
  intro Q
  rw [← (ideal_transfer σ L d w γ).2]
  apply isolate Q _ h0 h1
  intro R
  let f := fun p => tv (marginalDist p R) (rowSampler p R w)
  have h := born_transfer (σ := σ) (d := d) f (integrable_tv_retained R w) 1
  simpa only [one_mul] using h.1

abbrev Accessors (σ : ℕ → Fin 4) (L d : ℕ) :=
  Finset (Site L) → Ensemble σ L d → Service σ L d

def laws (o : Accessors σ L d) (K M : ℕ) : Laws σ L d :=
  fun R X => (o R X).retainedLaw K M R

theorem service_integrable {o : Accessors σ L d}
    (ho : ∀ R, Service.RegularEntries (o R))
    (hs : ∀ R X, (o R X).Entries (embed X) T j)
    (K M : ℕ) (R : Finset (Site L)) :
    Integrable (distance (laws o K M) R) (productHaar (Index σ L d)) := by
  have h := (keptError_integrable K (univ \ R)
    ((ho R).measurable M) (fun X => (hs R X).available M)).1
  let f := fun A X => tv (marginalDist (born σ L d (embed X)) A)
    (keptLaw (allowance d T j (L*L) M) K M ((o R X).transcript M) A)
  change Integrable (f (univ \ (univ \ R))) _ at h
  rw [show univ \ (univ \ R) = R by ext; simp] at h
  have he : distance (laws o K M) R = f R := by
    funext X
    rw [distance,laws,(hs R X).retainedLaw_eq]
  rw [he]
  exact h

end

variable {σ : ℕ → Fin 4} {L d K M T j : ℕ}

/-- Index the returned string on all sites. -/
def ideal (o : Service σ L d) (K M : ℕ)
    (seed : KeptTape (univ : Finset (Site L)) M) : Site L → Bool :=
  let y := o.drawRetained K M univ seed
  fun i => y ⟨i,mem_univ _⟩

theorem ideal_law (o : Accessors σ L d) (X : Ensemble σ L d)
    (K M : ℕ) (x : Site L → Bool) :
    ((univ.filter fun s : KeptTape (univ : Finset (Site L)) M =>
      ideal (o univ X) K M s = x).card : ℝ) / Fintype.card (KeptTape (univ : Finset (Site L)) M)
        = laws o K M univ X (fullEquiv _ x) := by
  have he (s : KeptTape (univ : Finset (Site L)) M) :
      ideal (o univ X) K M s = x ↔
        (o univ X).drawRetained K M univ s = fullEquiv _ x := by
    exact ((fullEquiv (Site L)).injective.eq_iff (a := ideal (o univ X) K M s) (b := x)).symm
  simp only [he,laws,Service.retainedLaw]

/-- The empty mask inherits the polynomial cost with no probability of
rejection. All outputs are returned in physical row order. -/
theorem ideal_time (d K T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L M : ℕ} (o : Service σ L d)
      (X : Ensemble σ L d), o.Entries (embed X) T j →
      ∀ s : KeptTape (univ : Finset (Site L)) M,
        o.timeRetained K M univ s ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,h⟩ := service_polynomial d K T j
  exact ⟨B,q,fun _ _ ho s => (ho.timeRetained_le K _ univ s).trans (h _ _)⟩

/-- The same empty-mask reduction at every phase of the schedule for
the actual service. The inverse-polynomial mean premise is conditional. -/
theorem recover_service {γ : ℕ → ℝ} (h : Sublog γ) (h0 : ∀ᶠ n in atTop, 0 ≤ γ n)
    (K : ℕ) (m : ℕ → ℕ) (o : ∀ L, Accessors σ L d)
    (ho : ∀ L R, Service.RegularEntries (o L R))
    (hs : ∀ L R X, (o L R X).Entries (embed X) T j) :
    Tendsto (costExponent γ) atTop (𝓝 0) ∧
    ∀ᶠ L : ℕ in atTop, let n := L*L
                       let Q := laws (o L) K (m L)
                       let δ := masked Q (γ n)
                       full Q ≤ δ * (n:ℝ)^costExponent γ n ∧
                       ∀ a : ℝ, δ ≤ (n:ℝ)^(-a) → full Q ≤ (n:ℝ)^(-a+costExponent γ n) := by
  refine ⟨SquareFar.costExponent_limit h h0, ?_⟩
  have hx : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)
  have hu := (SquareFar.sublog_rate_zero h).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hx.eventually h0,hx.eventually hu,hx.eventually (eventually_gt_atTop 1)]
    with L hl hb hL
  have h1 : γ (L*L) < 1 := hb
  have hE := isolate _ (service_integrable (ho L) (hs L) K (m L)) hl h1.le
  exact ⟨SquareFar.recover_full hL h1 hE,fun _ => SquareFar.recover_polynomial hL h1 hE⟩

end Paper.ReviewOracle
