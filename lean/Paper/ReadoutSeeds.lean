import Paper.SpecialBounds

/-! Two independent b-bit words per site suffice for the full noisy string.
The second word is used exactly once, either for a retained transition or
for the filler. The first array is always independent of the second. -/
set_option autoImplicit false
namespace Paper.ReadoutSeeds
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.FinitePrecision Paper.GatePrecision
open Paper.IntegerQuery Paper.AdaptiveWindow Paper.SpecialUnitary
variable {L d b : ℕ}

abbrev Words (L b : ℕ) := Site L → Fin (2^b)
abbrev Seed (L b : ℕ) := Words L b × Words L b
abbrev Queries (L : ℕ) := Finset (Site L) → Site L → List (WordGate L)

def mask (g : ℕ) (r : Words L b) : Finset (Site L) :=
  univ.filter fun i => (r i).val < g

def context (T : Finset (Site L)) (w : ℕ) (i : Site L) : Finset (Site L) :=
  T.filter fun j => rank j < rank i ∧ i.1.val ≤ j.1.val + w

def complete (Q : Queries L) (w u : ℕ) (S : Finset (Site L)) (r : Words L b) :
    Site L → Bool :=
  let T := univ \ S
  let B := context T w
  let x := sweep T B (fun i => Q (B i) i) (fun j => r j.val) (L*L)
  fun i => if i ∈ S then decide (u ≤ (r i).val) else x i

/-- Integer entry point. Q supplies encoded query cones on demand.
g counts mask tickets and u counts fill-zero tickets. -/
def execute (Q : Queries L) (w g u : ℕ) (r : Seed L b) : Site L → Bool :=
  complete Q w u (mask g r.1) r.2

abbrev Table (L : ℕ) := List (List (WordGate L))

/-- Traverse the input in reverse layer order, keeping repeated occurrences. -/
def select : Finset (Site L) → Table L → Table L
  | _, [] => []
  | A, layer :: rest =>
    (layer.filter fun g => decide (g.1 ∈ A ∨ g.2.1 ∈ A)) ::
      select (LightCone.ball A 1) rest

def queries (ls : Table L) : Queries L := fun A i =>
  (select (insert i A) ls.reverse).reverse.flatten

/-- The entire integer sampler, given a single encoded circuit and thresholds. -/
def simulate (ls : Table L) (w g u : ℕ) (r : Seed L b) : Site L → Bool :=
  execute (queries ls) w g u r

theorem context_eq (T : Finset (Site L)) (w : ℕ) :
    context T w = retainedWindow T w := by
  funext i
  ext j
  simp only [context, retainedWindow, windowOf, pastOf, mem_inter, mem_filter,
    mem_univ, true_and]
  rfl

theorem seed_card (L b : ℕ) : Fintype.card (Seed L b) = 2 ^ (2 * (L*L) * b) := by
  simp only [Seed, Words, Site, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, ← pow_mul, show b * (L * L + L * L) = 2 * (L * L) * b by ring]

noncomputable section

private theorem independent_words (P : Site L → Fin (2^b) → Prop)
    [∀ i, DecidablePred (P i)] :
    ((univ.filter fun r : Words L b => ∀ i, P i (r i)).card : ℝ) /
      Fintype.card (Words L b) =
      ∏ i, ((univ.filter (P i)).card : ℝ) / 2^b := by
  have h : (univ.filter fun r : Words L b => ∀ i, P i (r i)).card =
      ∏ i, (univ.filter (P i)).card := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)),
      Fintype.card_pi]
    exact prod_congr rfl (fun i _ => Fintype.card_subtype (P i))
  simp only [h, Words, Fintype.card_pi, Nat.cast_prod, ← prod_div_distrib,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private theorem complement_count {g : ℕ} (hg : g ≤ 2^b) :
    ((univ.filter fun a : Fin (2^b) => g ≤ a.val).card : ℝ) / 2^b =
      1 - (g : ℝ) / 2^b := by
  have h := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun a : Fin (2^b) => a.val < g)
  simp only [not_lt, word_count hg, card_univ, Fintype.card_fin] at h
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, h, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

theorem mask_law {g : ℕ} (hg : g ≤ 2^b) (S : Finset (Site L)) :
    ((univ.filter fun r : Words L b => mask g r = S).card : ℝ) / Fintype.card (Words L b) =
      maskWeight (g / (2 : ℝ)^b) S := by
  let P := fun i (a : Fin (2^b)) => a.val < g ↔ i ∈ S
  have he : (univ.filter fun r : Words L b => mask g r = S) =
      univ.filter fun r => ∀ i, P i (r i) := by
    ext r
    simp only [mem_filter, mask, Finset.ext_iff, mem_univ, true_and, P]
  rw [he, independent_words P, ← prod_sdiff (subset_univ S), maskWeight, mul_comm]
  congr 1
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    simp only [P, hi, iff_true, word_count hg]
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    simp only [P, (mem_sdiff.mp hi).2, iff_false, not_lt]
    exact complement_count hg

private theorem append_prob (q : ℝ) (S : Finset (Site L)) (x : Site L → Bool)
    (p : (↥(univ \ S) → Bool) → ℝ) :
    push p (fillKernel q S) x = p (fun i => x i.val) * ∏ i ∈ S, bit q (x i) := by
  let z : ↥(univ \ S) → Bool := fun i => x i.val
  have he (y : ↥(univ \ S) → Bool) : agreeOn (univ \ S) (pad (univ \ S) y) x ↔ z = y := by
    constructor
    · intro h
      funext i
      simpa [pad,z] using h i.val i.property
    · rintro rfl i hi
      simp [pad,hi,z]
  simp only [push, fillKernel, he, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq, z]

/-- Condition only on the selected set. The remaining words are independent,
including when all sites, or no sites, have been masked. -/
theorem complete_law (U : Gates L d) (m w : ℕ) {u : ℕ} (hu : u ≤ 2^b)
    (S : Finset (Site L)) (x : Site L → Bool) :
    ((univ.filter fun r : Words L b => complete (query U m) w u S r = x).card : ℝ) /
      Fintype.card (Words L b) =
      push (seedLaw U w m b (univ \ S)) (fillKernel (u / (2 : ℝ)^b) S) x := by
  let T := univ \ S
  let z : ↥T → Bool := fun i => x i.val
  let B := retainedWindow T w
  let P := fun i (a : Fin (2^b)) =>
    (if i ∈ S then decide (u ≤ a.val)
     else draw (query U m (B i) i) (B i) i (pad T z) b a) = x i
  have he : (univ.filter fun r : Words L b => complete (query U m) w u S r = x) =
      univ.filter fun r => ∀ i, P i (r i) := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
    let seed : ↥T → Fin (2^b) := fun i => r i.val
    have hkeep (i) (hi : i ∈ T) :
        complete (query U m) w u S r i = output U T w m b seed ⟨i,hi⟩ := by
      unfold complete
      simp only [context_eq, if_neg (mem_sdiff.mp hi).2]
      rfl
    constructor
    · intro h i
      have hz : output U T w m b seed = z := by
        funext j
        rw [← hkeep j.val j.property, h]
      by_cases hi : i ∈ S
      · simpa [P,complete,hi] using congrFun h i
      · have ht : i ∈ T := mem_sdiff.mpr ⟨mem_univ _,hi⟩
        simp only [P, if_neg hi]
        exact (output_iff U T w m b seed z).mp hz ⟨i,ht⟩
    · intro h
      have hz : output U T w m b seed = z := by
        refine (output_iff U T w m b seed z).mpr fun i => ?_
        simpa only [P,if_neg (mem_sdiff.mp i.property).2] using h i.val
      funext i
      by_cases hi : i ∈ S
      · simpa [P,complete,hi] using h i
      · rw [hkeep i (mem_sdiff.mpr ⟨mem_univ i,hi⟩), hz]
  rw [he, independent_words P, ← prod_sdiff (subset_univ S), append_prob, seedLaw_eq,
    WindowRule.law]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hz : pad T z i = x i := by simp [pad,z,show i ∈ T from hi]
    simp only [P, if_neg (mem_sdiff.mp hi).2]
    exact (draw_kernel U m b (B i) i (pad T z) (x i)).trans (congrArg _ hz.symm)
  · refine prod_congr rfl fun i hi => ?_
    simp only [P, if_pos hi]
    cases x i
    · simp only [decide_eq_false_iff_not, not_le, word_count hu]; rfl
    · simp only [decide_eq_true_eq]
      exact complement_count hu

/-- Count pairs of word arrays by first grouping the flag array by its mask. -/
private theorem count_mix {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] (a : X → Z) (P : Z → Y → Prop) [∀ z, DecidablePred (P z)] :
    ((univ.filter fun r : X × Y => P (a r.1) r.2).card : ℝ) / Fintype.card (X × Y) =
      ∑ z, ((univ.filter fun x => a x = z).card : ℝ) / Fintype.card X *
        (((univ.filter (P z)).card : ℝ) / Fintype.card Y) := by
  rw [← sum_boole, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_fiberwise univ a, Finset.sum_div]
  apply sum_congr rfl
  intro z _
  rw [div_mul_div_comm]
  congr 1
  rw [← nsmul_eq_mul, ← sum_const, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  have hz := (mem_filter.mp hx).2
  subst z
  rfl

theorem execute_law (U : Gates L d) (m w : ℕ) {g u : ℕ} (hg : g ≤ 2^b) (hu : u ≤ 2^b)
    (x : Site L → Bool) :
    ((univ.filter fun r : Seed L b => execute (query U m) w g u r = x).card : ℝ) /
      Fintype.card (Seed L b) =
      fill (g / (2 : ℝ)^b) (u / (2 : ℝ)^b) (seedLaw U w m b) x := by
  have he := count_mix (mask (b := b) (L := L) g)
    (fun S (r : Words L b) => complete (query U m) w u S r = x)
  simp only [mask_law hg, complete_law U m w hu] at he
  exact he

def table (U : Gates L d) (m : ℕ) : Table L :=
  (LightCone.circuitLayers L d U).map (List.map (entry (precision L d m)))

private theorem select_eq (A : Finset (Site L)) (ls : List (Strip.Layer L)) (r : ℕ) :
    select A (ls.map (List.map (entry r))) =
      (LightCone.backwardConeAux A ls).map (List.map (entry r)) := by
  induction ls generalizing A with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, select, LightCone.backwardConeAux, ih, List.filter_map]
    rfl

theorem queries_eq (U : Gates L d) (m : ℕ) :
    queries (table U m) = query U m := by
  funext A i
  unfold queries table query gatesOn LightCone.backwardCone
  rw [← List.map_reverse, select_eq, List.map_flatten, List.map_reverse]

theorem simulate_law (U : Gates L d) (m w : ℕ) {g u : ℕ} (hg : g ≤ 2^b) (hu : u ≤ 2^b)
    (x : Site L → Bool) :
    ((univ.filter fun r : Seed L b => simulate (table U m) w g u r = x).card : ℝ) /
      Fintype.card (Seed L b) =
      fill (g / (2 : ℝ)^b) (u / (2 : ℝ)^b) (seedLaw U w m b) x := by
  simp only [simulate, queries_eq]
  exact execute_law U m w hg hu x

def threshold (b : ℕ) (x : ℝ) := ⌊x * (2 : ℝ)^b⌋₊

private theorem threshold_le (b : ℕ) {x : ℝ} (hx : x ≤ 1) : threshold b x ≤ 2^b := by
  have h := Nat.floor_mono (mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2^b) hx)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, Nat.floor_natCast] at h
  simpa only [threshold,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Exact parameter specification for the integer entry point. -/
def sample (N : QubitChannel) (w b : ℕ) (U : Gates L d) : Seed L b → Site L → Bool :=
  simulate (table (Paper.FinitePrecision.rotated N U) (L*L+b)) w
    (threshold b (gammaEff N)) (threshold b (fillBias N))

def law (N : QubitChannel) (w b : ℕ) (U : Gates L d) (x : Site L → Bool) : ℝ :=
  ((univ.filter fun r => sample N w b U r = x).card : ℝ) / Fintype.card (Seed L b)

theorem law_eq (N : QubitChannel) (w b : ℕ) (U : Gates L d) :
    law N w b U = Readout.channel N w b U := by
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨_,hg,_,hq,_⟩ := rate_bounds hl hlh hh
  funext x
  exact simulate_law (Paper.FinitePrecision.rotated N U) (L*L+b) w
    (threshold_le b hg) (threshold_le b hq) x

/-- SU(4) product Haar, fixed channel, and a finite uniform seed for the entire
output string. The conclusion explicitly includes integrability. -/
theorem channel_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
        let z := K * log (↑(L*L) / (ε/2))
        let w := window L z
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A))) (law N w b (embed A))
        z ≤ ↑(L*L) * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 3*ε/4 := by
  obtain ⟨d₀,h16,h⟩ := finite_retained
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,hg⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L N ε hL hε hε' z w b μ f hr
  simp only [f, law_eq]
  exact SpecialUnitary.finite_channel (by omega : 2 ≤ d) hg N hL hε hε' hr

end
end Paper.ReadoutSeeds
