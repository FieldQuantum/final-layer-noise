import Paper.CyclePrecisionFixedResult
import Paper.OperationalCostResult
import Paper.LiteralScale

/-!
# The supplied-loss-set program of arXiv S6

We set the precision multiplier to n+1, independently of the actual
cardinality k. The existing header takes a cap parameter whose value n
selects this multiplier. The supplied set S still determines every
retained site, tape and output. No mask or replacement bit is sampled.
-/
set_option autoImplicit false
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)

variable {σ : ℕ → Fin 4} {L d K M J T j k n : ℕ} {ε τ Z : ℝ}

/-- The header computes the adjusted reciprocal by counted integer operations. -/
def reciprocal (L M J : ℕ) := (maskHeader L (L*L) M J).1

theorem reciprocal_eq (L M J : ℕ) :
    reciprocal L M J = M*(L*L)^J*(L*L+1) := by
  rw [reciprocal,(maskHeader_spec (le_refl (L*L)) M J).1,
    fixedRequest,increased,min_eq_left (show L*L+1 ≤ 2*(L*L)+1 by omega)]

theorem sufficient (L : ℕ) (hm : 1 ≤ ε * ↑(M*(L*L)^J)) :
    1 ≤ ε / ((↑(L*L):ℝ)+1) * reciprocal L M J := by
  rw [reciprocal_eq,Nat.cast_mul (M*(L*L)^J) (L*L+1),Nat.cast_add,Nat.cast_one,mul_comm (↑(M*(L*L)^J):ℝ),
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact hm

abbrev Seed (M J : ℕ) (S : Finset (Site L)) :=
  KeptTape (univ \ S) (reciprocal L M J)

/-- If every site is lost there is one seed, the empty tape. -/
theorem seed_count {S : Finset (Site L)} (hs : S.card = k) (M J : ℕ) :
    Fintype.card (Seed M J S) = 2^((L*L-k) * bits (L*L) (M*(L*L)^J*(L*L+1))) := by
  unfold Seed
  rw [kept_seed,card_sdiff (subset_univ S),card_univ,hs,reciprocal_eq]
  simp [Site]

def run (o : Service σ L d) (K M J : ℕ) (S : Finset (Site L)) (s : Seed M J S) :
    (↥(univ \ S) → Bool) × ℕ :=
  let y := OperationalCost.keep o K (reciprocal L M J) (univ \ S) s
  (y.1,maskTime L (L*L) M J + y.2)

noncomputable def error (o : Service σ L d) (K M J : ℕ) (S : Finset (Site L))
    (X : Ensemble σ L d) : ℝ :=
  tv (marginalDist (born σ L d (embed X)) (univ \ S))
    (LabelWords.empirical fun s : Seed M J S => (run o K M J S s).1)

theorem error_eq (o : Service σ L d) (K M J : ℕ) (S : Finset (Site L))
    (X : Ensemble σ L d) :
    error o K M J S X = o.loss K (reciprocal L M J) S X := by
  unfold error run Service.loss
  rw [(OperationalCost.laws o K (reciprocal L M J)).1 (univ \ S)]

theorem pointwise {o : Service σ L d} {X : Ensemble σ L d} (hu : o.Entries (embed X) T j)
    (ht : 0 < τ) (hm : 1 ≤ τ * reciprocal L M J) (K : ℕ) (S : Finset (Site L)) :
    let p := born σ L d (embed X)
    let R := univ \ S
    let w := rows L K (reciprocal L M J)
    error o K M J S X ≤ (1/2) * ∑ i ∈ R, deltaSite p R w i + τ/4 + τ/8 := by
  intro p R w
  rw [error_eq,hu.loss_eq]
  refine (keptError_le (hu.available _) _ _).trans ?_
  have ht' := rowSampler_tv_bound (born_nonneg σ L d (embed X)) (born_sum σ L d (embed X)) R w
  have hs : (∑ i, deltaSite p R w i) = ∑ i ∈ R, deltaSite p R w i := by
    exact (sum_subset (subset_univ R) fun i _ hi => by simp [deltaSite,hi]).symm
  have hb := coin_budget (L*L) ht hm
  unfold keptBound
  dsimp only
  unfold p R w at *
  rw [hs] at ht'
  simp only [div_eq_mul_inv] at hb
  rw [div_eq_mul_inv (2:ℝ)]
  linarith only [ht',hb,ht]

/-- A bound on every seed, with a pass over the supplied mask and its complement. -/
theorem runtime (d K T j J : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L M : ℕ} (U : Gates σ L d) (o : Service σ L d),
      o.Entries U T j → ∀ (S : Finset (Site L)) (s : Seed M J S),
        (run o K M J S s).2 ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,h⟩ := mask_polynomial d K T j J
  refine ⟨3*B,q,?_⟩
  intro σ L M U o ho S s
  have ht := h L (L*L) M le_rfl
  have hm := (maskHeader_spec (le_refl (L*L)) M J).1
  dsimp only at ht
  rw [← hm] at ht
  have hc := (OperationalCost.keep_simulates o K (reciprocal L M J) (univ \ S) s).2
  have hb := ho.timeRetained_le K (reciprocal L M J) (univ \ S) s
  dsimp only at hc
  simp only [run,reciprocal] at hc hb ⊢
  rw [Nat.mul_assoc 3]
  omega

/-- Overhead for the real-log prescription before its full-history cutoff. -/
theorem width_overhead (hn : 1 ≤ n) (he : 0 < ε) (Z : ℝ) :
    ⌈Z * log (n / (ε / ((n:ℝ)+1)))⌉₊ ≤
      ⌈Z * log (n / ε)⌉₊ + ⌈Z * log ((n:ℝ)+1)⌉₊ := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_div_eq_mul_div,mul_div_right_comm,log_mul (by positivity) (by positivity),mul_add]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)

end Paper.NewFixed
