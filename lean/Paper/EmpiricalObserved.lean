import Paper.EmpiricalClifford

/-!
# Partial computational-basis readout of a stabilizer state

The reset benchmark works with a purified circuit. Only a subset of the
wires is read out. We prove that the rank test may be performed on the full
purification, selecting only the measured coordinates. This avoids assuming
that averaging over different noise trajectories preserves affine support.
-/

set_option autoImplicit false

namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.Sampler
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  {p : (E → Bool) → ℝ}

/-- Sum over all outcomes on unobserved wires, including the environment. -/
def observed (f : V ↪ E) (p : (E → Bool) → ℝ) (x : V → Bool) : ℝ :=
  ∑ y ∈ univ.filter (fun y => y ∘ f = x), p y

theorem mean_observed (f : V ↪ E) (p : (E → Bool) → ℝ) (g : (V → Bool) → ℝ) :
    ∑ x, observed f p x * g x = ∑ y, p y * g (y ∘ f) := by
  simp only [observed,sum_mul,sum_filter]
  rw [sum_comm]
  simp

omit [DecidableEq V] in
theorem observed_nonneg (f : V ↪ E) (hp : ∀ y, 0 ≤ p y) (x : V → Bool) :
    0 ≤ observed f p x :=
  sum_nonneg fun y _ => hp y

theorem observed_sum (f : V ↪ E) (sp : ∑ y, p y = 1) :
    ∑ x, observed f p x = 1 := by
  simpa [sp] using mean_observed f p (fun _ => 1)

theorem observed_walsh (f : V ↪ E) (p : (E → Bool) → ℝ) (A : Finset V) :
    walsh (observed f p) A = walsh p (A.map f) := by
  rw [walsh,mean_observed,walsh]
  simp [character,prod_map]

theorem observed_spectrum (f : V ↪ E) (hd : DiscreteSpectrum p) :
    DiscreteSpectrum (observed f p) := by
  intro A ha
  rw [observed_walsh] at ha ⊢
  exact hd _ ha

private theorem positive_term {A : Type} {s : Finset A} {g : A → ℝ}
    (h : 0 < ∑ a ∈ s, g a) : ∃ a ∈ s, 0 < g a := by
  by_contra! hall
  exact not_le_of_gt h (sum_nonpos hall)

omit [DecidableEq V] in
theorem lift_observed (f : V ↪ E) {x : V → Bool} (hx : 0 < observed f p x) :
    ∃ y, 0 < p y ∧ y ∘ f = x := by
  obtain ⟨y,hy,h⟩ := positive_term hx
  exact ⟨y,h,(mem_filter.mp hy).2⟩

/-- Every binary direction of the marginal extends to one of the original
pure-state law, and every restricted direction preserves the marginal. -/
theorem observed_direction (f : V ↪ E) (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) (s : V → F) :
    s ∈ directions (observed f p) ↔ ∃ t ∈ directions p, t ∘ f = s := by
  constructor
  · intro hs
    obtain ⟨x,_,hx⟩ := positive_term (show 0 < ∑ x, observed f p x by
      rw [observed_sum f sp]; norm_num)
    have hx' : 0 < observed f p (toggle s x) := by rwa [toggle_invariant hs]
    obtain ⟨y,hy,he⟩ := lift_observed f hx
    obtain ⟨z,hz,he'⟩ := lift_observed f hx'
    refine ⟨difference y z,difference_mem hp sp hd hy hz,?_⟩
    funext i
    change (if (y ∘ f) i = (z ∘ f) i then (0 : F) else 1) = s i
    rw [he,he']
    rcases binary (s i) with h | h <;> cases h' : x i <;> simp [toggle,h,h']
  · rintro ⟨t,ht,rfl⟩ A hA
    rw [observed_walsh] at hA
    simpa [directionSign,prod_map] using ht _ hA

theorem observed_insert (f : V ↪ E) (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) (A : Finset V) (i : V) :
    observedRank (directions (observed f p)) (insert i A) =
      observedRank (directions (observed f p)) A ↔
    observedRank (directions p) (insert (f i) (A.map f)) = observedRank (directions p) (A.map f) := by
  rw [rank_iff,rank_iff]
  constructor
  · intro h t ht hz
    exact h (t ∘ f) ((observed_direction f hp sp hd _).mpr ⟨t,ht,rfl⟩)
      fun j hj => hz (f j) (mem_map.mpr ⟨j,hj,rfl⟩)
  · intro h s hs hz
    obtain ⟨t,ht,rfl⟩ := (observed_direction f hp sp hd s).mp hs
    apply h t ht
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    exact hz a ha

theorem observed_rank_error (f : V ↪ E) (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) (A B : Finset V) (i : V) :
    rankError (directions (observed f p)) A B i =
      rankError (directions p) (A.map f) (B.map f) (f i) := by
  simp only [rankError,Ne,observed_insert f hp sp hd]

variable {L : ℕ}

def purifiedCount (f : Site L ↪ E) (p : (E → Bool) → ℝ)
    (T : Finset (Site L)) (w : ℕ) : ℝ :=
  ∑ i ∈ T, rankError (directions p) ((T ∩ pastOf i).map f) ((retainedWindow T w i).map f) (f i)

theorem observed_rank_sum (f : Site L ↪ E) (hp : ∀ y, 0 ≤ p y) (sp : ∑ y, p y = 1)
    (hd : DiscreteSpectrum p) (T : Finset (Site L)) (w : ℕ) :
    (∑ i ∈ T, bitError (observed f p) T w i) = purifiedCount f p T w := by
  rw [rank_sum (observed_nonneg f hp) (observed_sum f sp) (observed_spectrum f hd)]
  exact sum_congr rfl fun i _ => observed_rank_error f hp sp hd _ _ i

end
end Paper.Empirical.Binary
