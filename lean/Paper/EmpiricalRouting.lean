import Paper.EmpiricalTable

/-!
# SM S10. Counting cut legs by tracing every active wire

Each wire remembers the column of the last tensor visited while walking
backwards. The assignment of a two-qubit gate is its leftmost column.
Inactive wires have their home column by default. Each move across the
cut contributes two legs, one each from the ket and the bra. The last
step connects every wire to its input column.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing
open Finset
open scoped Classical
noncomputable section

def cost (c k k' : ℕ) : ℕ :=
  if k ≤ c ∧ c < k' ∨ k' ≤ c ∧ c < k then 2 else 0

def across (L p : ℕ) (A : Active) (r i : ℕ) : Prop :=
  i + 1 < L ∧ i % 2 = p ∧ (A r i ∨ A r (i + 1))

def along (L p : ℕ) (A : Active) (r j : ℕ) : Prop :=
  ∃ i, edge L p r i ∧ (A r j ∨ A i j)

def destination (L t : ℕ) (A : Active) (r j k : ℕ) : ℕ :=
  if t < 2 then
    if across L t A r j then j
    else if 0 < j ∧ across L t A r (j - 1) then j - 1 else k
  else if along L (t-2) A r j then j else k

def evolve (L t : ℕ) (A : Active) : Active :=
  if t < 2 then horizontal L t A else vertical L (t - 2) A

/-- Sum every move and the return to the input column. -/
def trace (L c r j : ℕ) (A : Active) (k : ℕ) : List ℕ → ℕ
  | [] => cost c k j
  | t :: ts =>
    let k' := destination L t A r j k
    cost c k k' + trace L c r j (evolve L t A) k' ts

def adjacent (j k : ℕ) : Prop := k = j ∨ k + 1 = j

def valid (A : Active) (r j k : ℕ) : Prop :=
  adjacent j k ∧ (k ≠ j → A r j)

variable {L p c r j k : ℕ} {A : Active}

theorem horizontal_iff :
    horizontal L p A r j ↔ A r j ∨ across L p A r j ∨ (0 < j ∧ across L p A r (j-1)) := by
  constructor
  · rintro (h | ⟨i,⟨hl,hi,h⟩,ha⟩)
    · exact Or.inl h
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact Or.inr (Or.inl ⟨hi,h,Or.inr ha⟩)
    · exact Or.inr (Or.inr ⟨by omega,hl,h,Or.inl ha⟩)
  · rintro (ha | ⟨hl,hp,ha|ha⟩ | ⟨hj,hl,hp,ha|ha⟩)
    · exact Or.inl ha
    · exact Or.inl ha
    · exact Or.inr ⟨j+1,⟨by omega,hl,Or.inl ⟨rfl,hp⟩⟩,ha⟩
    · exact Or.inr ⟨j-1,⟨by omega,by omega,Or.inr ⟨by omega,hp⟩⟩,ha⟩
    · rw [Nat.sub_add_cancel hj] at ha
      exact Or.inl ha

theorem vertical_iff : vertical L p A r j ↔ A r j ∨ along L p A r j := by
  constructor
  · rintro (h | ⟨i,h,ha⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,h,Or.inr ha⟩
  · rintro (h | ⟨i,h,ha|ha⟩)
    · exact Or.inl h
    · exact Or.inl ha
    · exact Or.inr ⟨i,h,ha⟩

theorem exclusive (h : across L p A r j) (g : 0 < j ∧ across L p A r (j-1)) :
    False := by
  unfold across at *
  omega

theorem stays (t : ℕ) (h : adjacent j k) :
    adjacent j (destination L t A r j k) := by
  unfold destination adjacent
  split_ifs <;> unfold adjacent at h <;> omega

theorem valid_step (t : ℕ) (h : valid A r j k) :
    valid (evolve L t A) r j (destination L t A r j k) := by
  refine ⟨stays t h.1,?_⟩
  unfold destination evolve
  by_cases ht : t < 2
  · rw [if_pos ht,if_pos ht,horizontal_iff]
    split_ifs with h₁ h₂
    · exact fun _ => Or.inr (Or.inl h₁)
    · exact fun _ => Or.inr (Or.inr h₂)
    · exact fun hn => Or.inl (h.2 hn)
  · rw [if_neg ht,if_neg ht,vertical_iff]
    split
    · exact fun hn => (hn rfl).elim
    · exact fun hn => Or.inl (h.2 hn)

theorem home (A : Active) (r j : ℕ) : valid A r j j :=
  ⟨Or.inl rfl,fun h => (h rfl).elim⟩

theorem cost_self (c j : ℕ) : cost c j j = 0 := by
  unfold cost
  split <;> omega

theorem away {k' : ℕ} (hj : j ≠ c+1) (h : adjacent j k) (h' : adjacent j k') :
    cost c k k' = 0 := by
  unfold cost
  unfold adjacent at *
  split <;> omega

theorem trace_away (hj : j ≠ c+1) (hk : adjacent j k) (ts : List ℕ) :
    trace L c r j A k ts = 0 := by
  induction ts generalizing A k with
  | nil => exact away hj hk (Or.inl rfl)
  | cons t ts ih =>
    rw [trace,away hj hk (stays t hk),ih (stays t hk),zero_add]

theorem vertical_pair_hit (hl : 2 ≤ L) (hr : r < L) (ha : A r j) :
    along L 1 A r j ∨ along L 0 (vertical L 1 A) r j := by
  obtain ⟨i,h⟩ : ∃ i, edge L 1 r i ∨ edge L 0 r i := by
    by_cases h : r+1 < L
    · exact ⟨r+1,by unfold edge; omega⟩
    exact ⟨r-1,by unfold edge; omega⟩
  rcases h with h | h
  · exact Or.inl ⟨i,h,Or.inl ha⟩
  · exact Or.inr ⟨i,h,Or.inl (Or.inl ha)⟩

/-- A neighboring pair of vertical matchings visits every active wire
at least once. Thus these layers discharge any outstanding move. -/
theorem vertical_pair (hl : 2 ≤ L) (hr : r < L) (hk : valid A r j k) (ts : List ℕ) :
    trace L c r j A k (3 :: 2 :: ts) =
      cost c k j + trace L c r j (beforePair L true A) j ts := by
  have h₁ (B : Active) (i : ℕ) : destination L 3 B r j i =
      if along L 1 B r j then j else i := by simp [destination]
  have h₂ (B : Active) (i : ℕ) : destination L 2 B r j i =
      if along L 0 B r j then j else i := by simp [destination]
  simp only [trace,h₁,h₂,show evolve L 3 A = vertical L 1 A from rfl,
    show evolve L 2 (vertical L 1 A) = beforePair L true A from rfl]
  by_cases h : k = j
  · simp [h,cost_self]
  rcases vertical_pair_hit hl hr (hk.2 h) with h₁ | h₂
  · simp [h₁,cost_self]
  · by_cases g : along L 1 A r j <;> simp [g,h₂,cost_self]

end
end Paper.Empirical.Cuts.Routing
