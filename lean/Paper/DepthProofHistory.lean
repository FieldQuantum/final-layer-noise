import Paper.ShellCutDefs
import Paper.DepthProofForward

/-!
# Weighted path summation for the actual finite swap flow

The kernel below is obtained by running the existing list of Haar swap
updates from a point mass. The exponential test is applied to all successor
states. Positivity is used to extend a history only after this test, so no
coin law has to be conditioned on a later geometric event.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Paper.SwapScheduleConcrete Real Finset
open scoped Classical
noncomputable section

abbrev Layers := ℕ → List Edge

def Internal (V : Labels) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V

def through (E : Layers) (n : ℕ) : List Edge := (List.range n).flatMap E
def afterLayers (E : Layers) (n k : ℕ) : List Edge := ((List.range n).drop k).flatMap E

theorem through_succ (E : Layers) (n : ℕ) :
    through E (n+1) = through E n ++ E n := by
  simp [through, List.range_succ]

theorem afterLayers_zero (E : Layers) (n : ℕ) : afterLayers E n 0 = through E n := by
  simp [through, afterLayers]

theorem afterLayers_end (E : Layers) (n : ℕ) : afterLayers E n n = [] := by
  unfold afterLayers
  rw [List.drop_eq_nil_of_le (by simp), List.flatMap_nil]

theorem afterLayers_succ (E : Layers) {n k : ℕ} (hk : k < n) :
    afterLayers E n k = E k ++ afterLayers E n (k+1) := by
  have hl : k < (List.range n).length := by simpa using hk
  unfold afterLayers
  rw [List.drop_eq_getElem_cons hl, List.flatMap_cons, List.getElem_range]

theorem through_internal {V : Labels} {E : Layers} {n : ℕ}
    (h : ∀ i < n, Internal V (E i)) : Internal V (through E n) := by
  intro e he
  obtain ⟨i,hi,hie⟩ := List.mem_flatMap.mp he
  exact h i (List.mem_range.mp hi) e hie

def kernel (V : Labels) (es : List Edge) (S : Labels) : Labels → ℝ :=
  flowList V es (fun A => if A = S then 1 else 0)

theorem kernel_nonneg {V : Labels} (es : List Edge) (S : Labels)
    {T : Labels} (hT : T ∈ V.powerset) : 0 ≤ kernel V es S T :=
  flowList_nonneg es (by intro A _; split <;> norm_num) T hT

theorem kernel_test {V S : Labels} {es : List Edge} (he : Internal V es)
    (hS : S ∈ V.powerset) (f : TestFn) :
    ∑ T ∈ V.powerset, kernel V es S T * f T = evalList es f S := by
  rw [kernel, flowList_adjoint es he]
  simp [ite_mul, hS]

theorem kernel_value {V S T : Labels} {es : List Edge} (he : Internal V es)
    (hS : S ∈ V.powerset) (hT : T ∈ V.powerset) :
    kernel V es S T = evalList es (fun A => if A = T then 1 else 0) S := by
  rw [← kernel_test he hS]
  simp [mul_ite, hT]

theorem flow_value {V T : Labels} {es : List Edge} (he : Internal V es)
    (a : Labels → ℝ) (hT : T ∈ V.powerset) :
    flowList V es a T = ∑ S ∈ V.powerset, a S * kernel V es S T := by
  have h := flowList_adjoint es he a (fun A => if A = T then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', hT, ↓reduceIte] at h
  rw [h]
  exact sum_congr rfl fun S hS => by rw [kernel_value he hS hT]


/-- A positive-weight trajectory, indexed by the number of completed layers. -/
structure History (V : Labels) (E : Layers) (n : ℕ) (S : ℕ → Labels) : Prop where
  inside : ∀ i ≤ n, S i ∈ V.powerset
  move : ∀ i < n, 0 < kernel V (E i) (S i) (S (i+1))

namespace History
variable {V : Labels} {E : Layers} {n : ℕ} {S : ℕ → Labels}

theorem truncate (h : History V E n S) {k : ℕ} (hk : k ≤ n) : History V E k S :=
  ⟨fun i hi => h.inside i (hi.trans hk), fun i hi => h.move i (hi.trans_le hk)⟩

theorem extend (h : History V E n S) {T : Labels} (hT : T ∈ V.powerset)
    (hmove : 0 < kernel V (E n) (S n) T) :
    History V E (n+1) (Function.update S (n+1) T) := by
  constructor
  · intro i hi
    by_cases he : i = n+1
    · rw [he, Function.update_self]; exact hT
    · rw [Function.update_of_ne he]
      exact h.inside i (by omega)
  · intro i hi
    rw [Function.update_of_ne (show i ≠ n+1 by omega)]
    by_cases he : i = n
    · rw [he, Function.update_self]
      exact hmove
    · rw [Function.update_of_ne (show i+1 ≠ n+1 by omega)]
      exact h.move i (by omega)

private theorem exists_pos_of_sum_pos {s : Finset Labels} {f : Labels → ℝ}
    (hp : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra h
  exact (not_le.mpr hp) (sum_nonpos (fun i hi => le_of_not_gt fun hpos => h ⟨i,hi,hpos⟩))

theorem of_flow {a : Labels → ℝ} (ha : ∀ A ∈ V.powerset, 0 ≤ a A)
    (he : ∀ i < n, Internal V (E i))
    {T : Labels} (hT : T ∈ V.powerset) (hf : 0 < flowList V (through E n) a T) :
    ∃ S, History V E n S ∧ 0 < a (S 0) ∧ S n = T := by
  induction n generalizing T with
  | zero =>
    exact ⟨fun _ => T, ⟨fun _ _ => hT, by intro i hi; omega⟩, hf, rfl⟩
  | succ n ih =>
    rw [through_succ, flowList_append, flow_value (he n (by omega)) _ hT] at hf
    obtain ⟨B,hB,hp⟩ := exists_pos_of_sum_pos hf
    have hA := pos_of_mul_pos_left hp (kernel_nonneg _ _ hT)
    have hm := pos_of_mul_pos_right hp (flowList_nonneg (through E n) ha B hB)
    obtain ⟨S,hS,hS₀,rfl⟩ := ih (fun i hi => he i (by omega)) hB hA
    exact ⟨_, hS.extend hT hm, by simpa using hS₀, Function.update_self _ _ _⟩

end History


/-- Local exponential tests and an accumulated price on every accepted path. -/
structure PathTilt (V : Labels) (E : Layers) (q : ℕ) (a : Labels → ℝ)
    (good : Labels → Prop) (F G : ℕ → Labels → ℝ) (price : ℝ) : Prop where
  internal : ∀ i < q, Internal V (E i)
  start : ∀ S, F 0 S = 0
  terminal : ∀ S, F q S = 0
  step : ∀ i < q, ∀ S, History V E i S → 0 < a (S 0) →
    evalList (E i) (fun T => exp (F (i+1) T)) (S i) ≤ exp (F i (S i) - G i (S i))
  cost : ∀ S, History V E q S → 0 < a (S 0) → good (S q) →
    price ≤ ∑ i ∈ range q, G i (S i)

namespace PathTilt
variable {V : Labels} {E : Layers} {q : ℕ} {a : Labels → ℝ}
    {good : Labels → Prop} {F G : ℕ → Labels → ℝ} {price : ℝ}

private theorem update_sum (G : ℕ → Labels → ℝ) (S : ℕ → Labels) (i : ℕ) (T : Labels) :
    ∑ j ∈ range (i+1), G j (Function.update S (i+1) T j) =
    (∑ j ∈ range i, G j (S j)) + G i (S i) := by
  rw [← sum_range_succ]
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_range.mp hj).ne]


theorem tail (h : PathTilt V E q a good F G price) (k : ℕ) (hk : k ≤ q)
    (S : ℕ → Labels) (hS : History V E k S) (h₀ : 0 < a (S 0)) :
    evalList (afterLayers E q k) (fun T => if good T then 1 else 0) (S k) ≤
      exp (F k (S k) + (∑ i ∈ range k, G i (S i)) - price) := by
  induction hk using Nat.decreasingInduction generalizing S with
  | self =>
    rw [afterLayers_end, evalList, h.terminal, zero_add]
    by_cases hgood : good (S q)
    · rw [if_pos hgood]
      exact one_le_exp_iff.mpr (sub_nonneg.mpr (h.cost S hS h₀ hgood))
    · rw [if_neg hgood]
      exact (exp_pos _).le
  | of_succ i hi ih =>
    let R := (∑ j ∈ range i, G j (S j)) + G i (S i) - price
    have htilt := h.step i hi S hS h₀
    have hK := h.internal i hi
    have hsi := hS.inside i le_rfl
    rw [← kernel_test hK hsi] at htilt
    rw [afterLayers_succ E hi, evalList_append, ← kernel_test hK hsi]
    apply le_trans _ ((mul_le_mul_of_nonneg_right htilt (exp_pos R).le).trans
      (le_of_eq (show exp (F i (S i) - G i (S i)) * exp R = _ by
        rw [← exp_add]; congr 1; unfold R; ring)))
    rw [sum_mul]
    apply sum_le_sum
    intro T hT
    have hnn := kernel_nonneg (E i) (S i) hT
    rcases hnn.eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul, zero_mul]
    have he := hS.extend hT hp
    have hv := ih _ he (by simpa using h₀)
    rw [Function.update_self, update_sum] at hv
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hnn
    exact hv.trans (le_of_eq (by congr 1; unfold R; ring))


/-- Sum the original path weights over the retained terminal set. -/
theorem bound (h : PathTilt V E q a good F G price)
    (ha : ∀ S ∈ V.powerset, 0 ≤ a S) :
    ∑ T ∈ V.powerset.filter good, flowList V (through E q) a T ≤
      (∑ S ∈ V.powerset, a S) * exp (-price) := by
  have he := flowList_adjoint _ (through_internal h.internal) a
    (fun T => if good T then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at he
  rw [he, sum_mul]
  apply sum_le_sum
  intro S hS
  rcases (ha S hS).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hb := h.tail 0 (Nat.zero_le _) (fun _ => S)
    ⟨fun _ _ => hS, by intro i hi; omega⟩ hp
  simpa only [afterLayers_zero, h.start, sum_range_zero, zero_add, zero_sub] using hb

end PathTilt

def offset (E : Layers) (n : ℕ) : Layers := fun i => E (n+i)

theorem through_add (E : Layers) (n q : ℕ) :
    through E (n+q) = through E n ++ through (offset E n) q := by
  induction q with
  | zero => simp [through]
  | succ q ih =>
    rw [← Nat.add_assoc, through_succ, ih, through_succ, List.append_assoc]
    rfl

/-- Concatenation keeps one witness trajectory for the entire circuit. -/
theorem History.append {V : Labels} {E : Layers} {n q : ℕ} {S T : ℕ → Labels}
    (h : History V E n S) (g : History V (offset E n) q T) (he : S n = T 0) :
    ∃ R, History V E (n+q) R ∧ R 0 = S 0 ∧ ∀ i, R (n+i) = T i := by
  let R := fun i => if i < n then S i else T (i-n)
  have hr (i) : R (n+i) = T i := by simp [R]
  have hl (i) (hi : i ≤ n) : R i = S i := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [R, he]
    · simp [R, hi]
  refine ⟨R, ⟨?_, ?_⟩, hl _ (Nat.zero_le n), hr⟩
  · intro i hi
    by_cases hi' : i ≤ n
    · rw [hl _ hi']
      exact h.inside _ hi'
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
      rw [hr]
      exact g.inside _ (by omega)
  · intro i hi
    by_cases hi' : i < n
    · rw [hl _ hi'.le, hl _ hi']
      exact h.move _ hi'
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
      rw [hr, Nat.add_assoc, hr]
      exact g.move j (by omega)

end
end Paper.DepthProof
