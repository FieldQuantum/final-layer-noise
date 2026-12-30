import Paper.ReviewTensorlocalRuntime
import Paper.CyclePrecisionKeptService

/-!
# Dyadic calls made by the physical sampler

Each matrix coordinate needs two scalar replies. The addresses retain the
occurrence index even when the same pair of sites occurs in several layers.
The filled sampler also uses one rate reply. The same reads determine the
cached integers, the mask threshold and the input terms in the bit counters.
-/

set_option autoImplicit false
namespace Paper.RouteCostModel
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput (bits gateBits configure configure_spec header threshold bootWidth
  randomBits request noise_request serviceBound adaptCost adaptWidth quantize adapt_spec)

variable {σ : ℕ → Fin 4} {L d K M T j R : ℕ} {γ : ℝ}
  {o : Service σ L d} {U : Gates σ L d}

abbrev Component (σ : ℕ → Fin 4) (L d : ℕ) :=
  (Index σ L d × EdgeSpace × EdgeSpace) × Bool

abbrev Call (σ : ℕ → Fin 4) (L d : ℕ) := Option (Component σ L d)

private theorem matching_size (L : ℕ) (r : Fin 4) :
    2 * (matchingEdges L r).length ≤ L*L := by
  let E := (matchingEdges L r).toFinset
  let endpoint : ↥E × Bool → Site L := fun v => if v.2 then v.1.val.2 else v.1.val.1
  have hinj : Function.Injective endpoint := by
    rintro ⟨e,b⟩ ⟨f,c⟩ he
    have he' := List.mem_toFinset.mp e.property
    have hf' := List.mem_toFinset.mp f.property
    by_cases h : e = f
    · subst f
      have hn := (matchingEdges_proper he').1
      cases b <;> cases c
      · rfl
      · exact (hn he).elim
      · exact (hn he.symm).elim
      · rfl
    · obtain ⟨h₀,h₁,h₂,h₃⟩ := matchingEdges_disjoint he' hf' (fun hh => h (Subtype.ext hh))
      cases b <;> cases c
      · exact (h₀ he).elim
      · exact (h₁ he).elim
      · exact (h₂ he).elim
      · exact (h₃ he).elim
  have h := Fintype.card_le_of_injective endpoint hinj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
    show E.card = _ from List.toFinset_card_of_nodup
      (Paper.CircuitDisintegration.matchingEdges_nodup L r),
    show Fintype.card (Site L) = L*L by simp [Site]] at h
  rwa [Nat.mul_comm]

/-- Each layer uses both endpoints of each occurrence. -/
theorem occurrence_bound (σ : ℕ → Fin 4) (L d : ℕ) :
    2 * (edges σ L d).length ≤ d * (L*L) := by
  suffices ∀ ts : List ℕ, 2 * (ts.flatMap fun t => matchingEdges L (σ t)).length ≤
      ts.length * (L*L) by simpa only [edges,List.length_range] using this (List.range d)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append,Nat.mul_add,List.length_cons,Nat.succ_mul ts.length,
      Nat.add_comm]
    exact Nat.add_le_add ih (matching_size L (σ t))

/-- Exact scalar call counts for the supplied-mask and filled samplers. -/
theorem call_count (σ : ℕ → Fin 4) (L d : ℕ) :
    Fintype.card (Component σ L d) = 32 * (edges σ L d).length ∧
    Fintype.card (Call σ L d) = 32 * (edges σ L d).length + 1 ∧
    Fintype.card (Call σ L d) ≤ 16 * d * (L*L) + 1 := by
  have hc : Fintype.card (Component σ L d) = 32 * (edges σ L d).length := by
    simp only [Component,Index,EdgeSpace,Qubit,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool]
    ring
  rw [show Fintype.card (Call σ L d) = Fintype.card (Component σ L d) + 1 from
    Fintype.card_option,hc]
  have h := Nat.mul_le_mul_left 16 (occurrence_bound σ L d)
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at h
  exact ⟨rfl,rfl,Nat.add_le_add_right h _⟩

/-- The adapter uses one fewer digit than the request. -/
def digits (M : ℕ) : Call σ L d → ℕ
  | none => bits (L*L) M
  | some _ => gateBits L d M + 1

def reply (o : Service σ L d) (M : ℕ) : Call σ L d → Reply
  | none => o.rate (bits (L*L) M + 1)
  | some i => o.entry i.1.1 i.1.2.1 i.1.2.2 i.2 (gateBits L d M + 2)

def read (o : Service σ L d) (M : ℕ) (a : Call σ L d) : ℤ × ℕ :=
  (reply o M a).read (digits M a)

noncomputable def exactValue (U : Gates σ L d) (γ : ℝ) : Call σ L d → ℝ
  | none => γ
  | some i =>
    let z := (U i.1.1).val i.1.2.1 i.1.2.2
    if i.2 then z.im else z.re

theorem cache_value (o : Service σ L d) (K M : ℕ) (k : Index σ L d) (a b : EdgeSpace) :
    let q := (configure L d K M).1
    fetch (cache (o.gates q.r q.gateRequest)) k a b =
      ((read o M (some ((k,a,b),false))).1,(read o M (some ((k,a,b),true))).1) := by
  simp only [(configure_spec L d K M).1,fetch_cache]
  rfl

theorem threshold_value (o : Service σ L d) (K M : ℕ) :
    (o.control K M).2.1 =
      (threshold (bootWidth L d K M) (read o M none).1 (2^bits (L*L) M)).1 := by
  simp only [Service.control,(configure_spec L d K M).1]
  rfl

theorem gate_charge (o : Service σ L d) (M : ℕ) :
    (∑ i : Component σ L d, (read o M (some i)).2) =
      o.gateTime (gateBits L d M) (gateBits L d M + 2) := by
  rw [Fintype.sum_prod_type]
  unfold Service.gateTime
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  exact Nat.add_comm _ _

theorem full_charge (o : Service σ L d) (K M : ℕ) :
    (∑ i : Call σ L d, (read o M i).2) =
      o.gateTime (o.control K M).1.r (o.control K M).1.gateRequest +
        (o.control K M).2.2.2 := by
  rw [Fintype.sum_option,gate_charge,Service.header_eq]
  simp only [Service.control,(configure_spec L d K M).1]
  exact Nat.add_comm _ _

theorem retained_time_eq (o : Service σ L d) (K M : ℕ) (S : Finset (Site L))
    (s : KeptTape S M) :
    o.timeRetained K M S s = (configure L d K M).2 + S.card * bits (L*L) M +
      (∑ i : Component σ L d, (read o M (some i)).2) + (o.retained K M S s).2 := by
  simp only [Service.timeRetained,(configure_spec L d K M).1,gate_charge,header]

theorem full_time_eq (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    o.time K M s = (o.control K M).2.2.1 + randomBits (L*L) M +
      (∑ i : Call σ L d, (read o M i).2) + (o.invoke K M s).2 := by
  rw [full_charge o K M,← Nat.add_assoc]
  rfl

theorem supplied_time_eq (o : Service σ L d) (w M : ℕ) (s : Tape L M) :
    Methods.timeWidth o w M s = (o.control 0 M).2.2.1 + randomBits (L*L) M +
      (∑ i : Call σ L d, (read o M i).2) + (Methods.invokeWidth o w M s).2 := by
  rw [full_charge o 0 M,← Nat.add_assoc]
  rfl

/-- The precision cap bounds requested digits. The dyadic answer fields
may be longer. Their lengths and the adapter work obey separate bounds. -/
def ReadBound (o : Service σ L d) (U : Gates σ L d) (γ : ℝ) (M R T j : ℕ)
    (a : Call σ L d) : Prop :=
  let n := L*L
  let A := serviceBound R T j n
  let p := digits M a
  p + 1 ≤ R*n ∧ (reply o M a).Certified (p+1) A (exactValue U γ a) ∧
    (read o M a).1 = quantize p (reply o M a).data ∧
    |exactValue U γ a - ((read o M a).1 : ℝ) / 2^p| ≤ 1 / 2^p ∧
    (read o M a).2 ≤ A + adaptCost A (R*n)

private theorem read_bound (a : Call σ L d) (hp : request d (L*L) M ≤ R*(L*L))
    (hv : (reply o M a).Certified (digits M a + 1)
      (T*((L*L)+(digits M a + 1)+1)^j) (exactValue U γ a)) :
    ReadBound o U γ M R T j a := by
  have hq : digits M a + 1 ≤ R*(L*L) := by
    cases a with
    | none => exact (noise_request d (L*L) M).trans hp
    | some _ => exact hp
  have ha := hv.within (A := serviceBound R T j (L*L)) (by unfold serviceBound; gcongr)
  have he : (read o M a).1 = quantize (digits M a) (reply o M a).data := by
    simp only [read,Reply.read,(adapt_spec ha.encoded (digits M a)).1]
  refine ⟨hq,ha,he,?_,(ha.read_spec (digits M a)).2.trans ?_⟩
  · rw [he]
    exact ha.valid.quantized
  · unfold adaptCost adaptWidth
    gcongr
    exact (Nat.le_succ _).trans hq

theorem gate_read_bound (ho : o.Entries U T j) (hp : request d (L*L) M ≤ R*(L*L))
    (γ : ℝ) (i : Component σ L d) : ReadBound o U γ M R T j (some i) := by
  apply read_bound _ hp
  rcases i with ⟨⟨k,a,b⟩,c⟩
  cases c
  · exact ho.re k a b _
  · exact ho.im k a b _

theorem full_read_bound (ho : o.Model U γ T j) (hp : request d (L*L) M ≤ R*(L*L))
    (a : Call σ L d) : ReadBound o U γ M R T j a := by
  cases a with
  | none => exact read_bound _ hp (ho.noise _)
  | some i => exact gate_read_bound ho.entries hp γ i

end Paper.RouteCostModel
