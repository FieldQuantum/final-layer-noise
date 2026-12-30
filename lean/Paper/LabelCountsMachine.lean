import Paper.LabelCountsBounds
import Paper.TensorCostBit
import Paper.IntegerSearch

/-!
# Two-pass binary implementation of the five-label decoder

A row is computed from two signed spectral numerators. The first pass takes
the minimum of the local discard counts. The second recomputes each row,
performs the one integer division and decodes one word. The bit costs use
the digit operations of `TensorCost.Bit` and `IntegerSearch`, including a
zero test in restoring division. Fixed allowances cover sign tests, copies,
and selection of the output label. Input order and widths are prescribed.
-/

set_option autoImplicit false
namespace Paper.LabelCounts
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.LabelWords
open Paper.TensorCost

/-- The width includes spare digits for signed or out-of-range inputs.
The sign itself is read separately. -/
def width (b : ℕ) : ℕ := b + 4

theorem width_big (b : ℕ) : 2^b < (2:ℕ)^width b :=
  Nat.pow_lt_pow_right (by decide) (show b < b + 4 by omega)

private theorem lifted {x b : ℕ} (h : x ≤ 2^b) : x < 2^width b :=
  h.trans_lt (width_big b)

private theorem toNat_bound {x : ℤ} {w : ℕ} (h : x.natAbs < 2^w) :
    x.toNat < 2^w := by omega

/-- Compute the total, local discard and zero counts in this order.
A negative input is replaced by zero by inspecting its sign. -/
def prepare (b : ℕ) (hi lo : ℤ) : (ℕ × ℕ × ℕ) × ℕ :=
  let w := width b
  let d := Bit.shl 1 1 b
  let h := Bit.min w hi.toNat d.1
  let l := Bit.min w lo.toNat d.1
  let a := Bit.sub w d.1 h.1
  let r := Bit.add w a.1 l.1
  ((d.1,r.1,l.1), d.2+h.2+l.2+a.2+r.2 + 32*(w+1))

theorem prepare_spec {b : ℕ} {hi lo : ℤ} (hh : hi.natAbs < 2^width b)
    (hl : lo.natAbs < 2^width b) :
    (prepare b hi lo).1 = (2^b, 2^b - clip (2^b) hi + clip (2^b) lo, clip (2^b) lo) ∧
    (prepare b hi lo).2 ≤ 256*(width b+1) := by
  obtain ⟨hd,hc⟩ := Bit.shl_spec (by decide : 1 < (2:ℕ)^1) b
  rw [one_mul] at hd
  obtain ⟨hh',hhc⟩ := Bit.min_spec (toNat_bound hh) (width_big b)
  obtain ⟨hl',hlc⟩ := Bit.min_spec (toNat_bound hl) (width_big b)
  change _ = clip (2^b) hi at hh'
  change _ = clip (2^b) lo at hl'
  obtain ⟨ha,hac⟩ := Bit.sub_spec (width_big b) (lifted (clip_le (2^b) hi))
  obtain ⟨hr,hrc⟩ := Bit.add_spec (lifted (Nat.sub_le (2^b) (clip (2^b) hi)))
    (lifted (clip_le (2^b) lo))
  simp only [prepare, hd, hh', hl', ha, hr, true_and]
  unfold width at *
  omega

/-- A concrete count function returned once all four differences have
been computed. No arithmetic remains in the lookups. -/
def rowOf (k c₀ c₁ e₀ e₁ : ℕ) : Label → ℕ
  | none => k
  | some (true,false) => c₀
  | some (true,true) => c₁
  | some (false,false) => e₀
  | some (false,true) => e₁

/-- One row of the decoder table from unsigned counts. The product and
the dividend use a second copy of the word width. -/
def row (w D r l g : ℕ) : (Label → ℕ) × ℕ :=
  let m := Bit.mul w g l
  let c := Bit.div (2*w) m.1 r
  let k := Bit.sub w D r
  let c₁ := Bit.sub w g c.1
  let e₀ := Bit.sub w l c.1
  let z := Bit.sub w r l
  let e₁ := Bit.sub w z.1 c₁.1
  (rowOf k.1 c.1 c₁.1 e₀.1 e₁.1, m.2+c.2+k.2+c₁.2+e₀.2+z.2+e₁.2 + 32*(w+1))

theorem row_spec {w D r l g : ℕ} (hd : D < 2^w) (hr : r ≤ D)
    (hl : l ≤ r) (hg : g ≤ r) :
    (row w D r l g).1 = split D r l g ∧ (row w D r l g).2 ≤ 8192*(w+1)^2 := by
  have hr' := hr.trans_lt hd
  have hl' := hl.trans_lt hr'
  have hg' := hg.trans_lt hr'
  have hm' : g*l < 2^(2*w) := by
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul_right l hg'.le).trans_lt (Nat.mul_lt_mul_of_pos_left hl' (by positivity))
  have hr'' : r < 2^(2*w) := hr'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨h₁,_,_⟩ := split_valid hl hg
  have hc' := h₁.trans_lt hg'
  obtain ⟨hm,cm⟩ := Bit.mul_spec hg' hl'
  obtain ⟨hc,cc⟩ := Bit.div_spec hm' hr''
  obtain ⟨hk,ck⟩ := Bit.sub_spec hd hr'
  obtain ⟨ha,ca⟩ := Bit.sub_spec hg' hc'
  obtain ⟨hb,cb⟩ := Bit.sub_spec hl' hc'
  obtain ⟨hz,cz⟩ := Bit.sub_spec hr' hl'
  obtain ⟨he,ce⟩ := Bit.sub_spec ((Nat.sub_le _ l).trans_lt hr')
    ((Nat.sub_le _ (g*l/r)).trans_lt hg')
  simp only [row, hm, hc, hk, ha, hb, hz, he]
  constructor
  · funext t
    rcases t with _ | ⟨c,b⟩
    · rfl
    cases c <;> cases b <;> rfl
  · nlinarith only [cm,cc,ck,ca,cb,cz,ce]

/-- Decode via the four cumulative thresholds in `LabelWords.choose`.
The comparisons are all evaluated, even if the first one succeeds. -/
def select (w : ℕ) (c : Label → ℕ) (a : ℕ) : Label × ℕ :=
  let t₀ := c none
  let t₁ := Bit.add w t₀ (c (some (true,false)))
  let t₂ := Bit.add w t₁.1 (c (some (true,true)))
  let t₃ := Bit.add w t₂.1 (c (some (false,false)))
  let z₀ := Bit.lt w a t₀
  let z₁ := Bit.lt w a t₁.1
  let z₂ := Bit.lt w a t₂.1
  let z₃ := Bit.lt w a t₃.1
  let label := if z₀.1 then none else if z₁.1 then some (true,false) else
    if z₂.1 then some (true,true) else if z₃.1 then some (false,false) else some (false,true)
  (label, t₁.2+t₂.2+t₃.2+z₀.2+z₁.2+z₂.2+z₃.2 + 32*(w+1))

theorem select_spec {w a : ℕ} {c : Label → ℕ} (hc : (∑ t, c t) < 2^w)
    (ha : a < 2^w) :
    (select w c a).1 = LabelWords.choose c a ∧ (select w c a).2 ≤ 256*(w+1) := by
  simp only [Label, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at hc
  have h₀ : c none < 2^w := by omega
  have h₁ : c none + c (some (true,false)) < 2^w := by omega
  have h₂ : c none + c (some (true,false)) + c (some (true,true)) < 2^w := by omega
  have h₃ : c none + c (some (true,false)) + c (some (true,true)) +
      c (some (false,false)) < 2^w := by omega
  obtain ⟨ht₁,ct₁⟩ := Bit.add_spec h₀ (show c (some (true,false)) < 2^w by omega)
  obtain ⟨ht₂,ct₂⟩ := Bit.add_spec h₁ (show c (some (true,true)) < 2^w by omega)
  obtain ⟨ht₃,ct₃⟩ := Bit.add_spec h₂ (show c (some (false,false)) < 2^w by omega)
  obtain ⟨hz₀,cz₀⟩ := Bit.lt_spec ha h₀
  obtain ⟨hz₁,cz₁⟩ := Bit.lt_spec ha h₁
  obtain ⟨hz₂,cz₂⟩ := Bit.lt_spec ha h₂
  obtain ⟨hz₃,cz₃⟩ := Bit.lt_spec ha h₃
  simp only [select, ht₁, ht₂, ht₃, hz₀, hz₁, hz₂, hz₃, decide_eq_true_eq, LabelWords.choose,
    true_and]
  omega

variable {I : Type} {b : ℕ} {hi lo : I → ℤ}

/-- Width and order preconditions for the arithmetic. -/
structure Ready (b : ℕ) (hi lo : I → ℤ) : Prop where
  ordered : ∀ i, lo i ≤ hi i
  upper : ∀ i, (hi i).natAbs < 2^width b
  lower : ∀ i, (lo i).natAbs < 2^width b

theorem ready_of_spectrum (N : I → QubitChannel) (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ)/2^b - lamHi (N i)| ≤ 8/2^b)
    (hlo : ∀ i, |(lo i:ℝ)/2^b - lamLo (N i)| ≤ 8/2^b) : Ready b hi lo := by
  refine ⟨hord, ?_, ?_⟩
  · intro i
    obtain ⟨hl,hle,hh⟩ := lam_bounds (N i)
    exact numerator_bound ⟨hl.trans hle,hh⟩ (hhi i)
  · intro i
    obtain ⟨hl,hle,hh⟩ := lam_bounds (N i)
    exact numerator_bound ⟨hl,hle.trans hh⟩ (hlo i)

/-- First pass over a fixed site sequence. The initial value is obtained
by shifting a one through b digits. -/
def firstPass (b : ℕ) (hi lo : I → ℤ) : List I → ℕ × ℕ
  | [] => Bit.shl 1 1 b
  | i :: s =>
    let a := firstPass b hi lo s
    let p := prepare b (hi i) (lo i)
    let z := Bit.min (width b) p.1.2.1 a.1
    (z.1, a.2+p.2+z.2 + 16*(width b+1))

theorem firstPass_spec (h : Ready b hi lo) (s : List I) :
    (∀ z, z ≤ (firstPass b hi lo s).1 ↔ z ≤ 2^b ∧ ∀ i ∈ s, z ≤ localCount b hi lo i) ∧
    (firstPass b hi lo s).2 ≤ (s.length+1)*(512*(width b+1)) := by
  induction s with
  | nil =>
    obtain ⟨he,hc⟩ := Bit.shl_spec (by decide : 1 < (2:ℕ)^1) b
    simp only [firstPass, he, one_mul, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, iff_self, forall_const, true_and, List.length_nil]
    unfold width
    omega
  | cons i s ih =>
    have hr : localCount b hi lo i ≤ 2^b := by
      have hl := clip_mono (2^b) (h.ordered i)
      have hh := clip_le (2^b) (hi i)
      unfold localCount
      omega
    obtain ⟨he,hc⟩ := prepare_spec (h.upper i) (h.lower i)
    have h₀ := (ih.1 _).mp le_rfl
    obtain ⟨hm,cm⟩ := Bit.min_spec (lifted hr) (lifted h₀.1)
    change _ = (2^b, localCount b hi lo i, clip (2^b) (lo i)) at he
    simp only [firstPass, he, hm, List.length_cons]
    constructor
    · intro z
      change z ≤ min (localCount b hi lo i) (firstPass b hi lo s).1 ↔ _
      rw [le_min_iff, ih.1, List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
    · rw [Nat.succ_mul (s.length+1)]
      have := ih.2
      omega

variable [Fintype I] [Nonempty I]

theorem firstPass_value (h : Ready b hi lo) {s : List I} (hs : ∀ i, i ∈ s) :
    (firstPass b hi lo s).1 = commonCount b hi lo := by
  have he := (firstPass_spec h s).1
  apply le_antisymm
  · exact le_inf' _ _ fun i _ => ((he _).mp le_rfl).2 i (hs i)
  · obtain ⟨j⟩ := ‹Nonempty I›
    have hbounds (i) := count_bounds b hi lo h.ordered i
    exact (he _).mpr ⟨(hbounds j).2.2.trans (hbounds j).1, fun i _ => (hbounds i).2.2⟩

/-- One site of the second pass. Schedule and widths depend only on b. -/
def decodeOne (b : ℕ) (hi lo : ℤ) (g a : ℕ) : Label × ℕ :=
  let p := prepare b hi lo
  let c := row (width b) p.1.1 p.1.2.1 p.1.2.2 g
  let z := select (width b) c.1 a
  (z.1, p.2 + c.2 + z.2 + 16*(width b+1))

theorem decodeOne_spec (h : Ready b hi lo) (i : I) (a : Fin (2^b)) :
    (decodeOne b (hi i) (lo i) (commonCount b hi lo) a.val).1 =
      LabelWords.choose (counts b hi lo i) a.val ∧
    (decodeOne b (hi i) (lo i) (commonCount b hi lo) a.val).2 ≤
      12288*(width b+1)^2 := by
  obtain ⟨hr,hl,hg⟩ := count_bounds b hi lo h.ordered i
  obtain ⟨hp,cp⟩ := prepare_spec (h.upper i) (h.lower i)
  change _ = (2^b, localCount b hi lo i, clip (2^b) (lo i)) at hp
  obtain ⟨hc,cc⟩ := row_spec (width_big b) hr hl hg
  change _ = counts b hi lo i at hc
  obtain ⟨hz,cz⟩ := select_spec ((counts_sum b hi lo h.ordered i).trans_lt (width_big b))
    (a.isLt.trans (width_big b))
  simp only [decodeOne, hp, hc, hz, true_and]
  nlinarith only [cp,cc,cz]

/-- Construct and use each count row exactly once, in the supplied site order. -/
def secondPass (b : ℕ) (hi lo : I → ℤ) (g : ℕ) (a : I → Fin (2^b)) :
    List I → List Label × ℕ
  | [] => ([],0)
  | i :: s =>
    let z := decodeOne b (hi i) (lo i) g (a i).val
    let rest := secondPass b hi lo g a s
    (z.1 :: rest.1, z.2 + rest.2 + 16*(width b+1))

theorem secondPass_spec (h : Ready b hi lo) (a : I → Fin (2^b)) (s : List I) :
    (secondPass b hi lo (commonCount b hi lo) a s).1 =
      s.map (fun i => LabelWords.choose (counts b hi lo i) (a i).val) ∧
    (secondPass b hi lo (commonCount b hi lo) a s).2 ≤ s.length * (16384*(width b+1)^2) := by
  induction s with
  | nil => simp [secondPass]
  | cons i s ih =>
    obtain ⟨hz,cz⟩ := decodeOne_spec h i (a i)
    simp only [secondPass, hz, ih.1, List.map_cons, List.length_cons, true_and]
    rw [Nat.succ_mul s.length]
    nlinarith only [cz, ih.2]

/-- The site order is supplied once. Both passes consume the same fixed
array of spectral numerators. The first returned component lists the labels. -/
def binaryLabels (b : ℕ) (hi lo : I → ℤ) (a : I → Fin (2^b)) (s : List I) :
    List Label × ℕ :=
  let m := firstPass b hi lo s
  let l := secondPass b hi lo m.1 a s
  (l.1,m.2+l.2)

theorem binaryLabels_spec (h : Ready b hi lo) (a : I → Fin (2^b)) {s : List I}
    (hs : ∀ i, i ∈ s) :
    (binaryLabels b hi lo a s).1 =
      s.map (fun i => LabelWords.choose (counts b hi lo i) (a i).val) ∧
    (binaryLabels b hi lo a s).2 ≤ (s.length+1)*(32768*(b+5)^2) := by
  have hm := firstPass_value h hs
  have hc := (firstPass_spec h s).2
  obtain ⟨he,ht⟩ := secondPass_spec h a s
  simp only [binaryLabels, hm, he, true_and]
  refine (add_le_add hc ht).trans ?_
  have hx : (s.length+1)*(512*(width b+1)) ≤ (s.length+1)*(16384*(b+5)^2) := by
    apply Nat.mul_le_mul_left
    unfold width
    nlinarith
  have hy := Nat.mul_le_mul_right (16384*(b+5)^2) (Nat.le_succ s.length)
  unfold width
  exact (add_le_add hx hy).trans_eq (by rw [Nat.succ_eq_add_one]; ring)

/-- The decoder supplied to the retained sweep is exactly what the two
binary passes produce for all first-word arrays. The cost here is the
arithmetic for the labels only, with the row-major wiring fixed. -/
theorem physical_decoder {L : ℕ} [Nonempty (Site L)] (N : Site L → QubitChannel)
    (b : ℕ) (hi lo : Site L → ℤ) (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ)/2^b - lamHi (N i)| ≤ 8/2^b)
    (hlo : ∀ i, |(lo i:ℝ)/2^b - lamLo (N i)| ≤ 8/2^b)
    (r : ReadoutSeeds.Words L b) :
    let s := List.ofFn (Sampler.rowMajor L)
    (binaryLabels b hi lo r s).1 = List.ofFn (fun j =>
      LabelWords.decode (counts b hi lo) r (Sampler.rowMajor L j)) ∧
    (binaryLabels b hi lo r s).2 ≤ (L*L+1)*(32768*(b+5)^2) := by
  intro s
  have hs : ∀ i, i ∈ s := by
    intro i
    exact List.mem_ofFn.mpr ((Sampler.rowMajor L).surjective i)
  simpa only [s, List.length_ofFn, List.map_ofFn, Function.comp_def, LabelWords.decode] using
    binaryLabels_spec (ready_of_spectrum N hord hhi hlo) r hs

end Paper.LabelCounts
