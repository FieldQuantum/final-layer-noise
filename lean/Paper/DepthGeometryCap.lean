import Paper.DepthGeometryCore

/-!
# The cap leaves a monochromatic row and column in the trimmed core
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical
variable {L N K ℓ d j : ℕ} {P : Partition L (N*K) ℓ} {v : Point}

def faceCount (L : ℕ) (V : Box) (b : Bool) : ℕ :=
  (if 0 < V.lo b then 1 else 0) + (if V.hi b + 1 < L then 1 else 0)

theorem perimeter_eq (L : ℕ) (V : Box) :
    perimeter L V = faceCount L V true * (V.axis false).card +
      faceCount L V false * (V.axis true).card := by
  have hn₁ : (⟨true,false⟩ : Face) ∉
      ({⟨true,true⟩,⟨false,false⟩,⟨false,true⟩} : Finset Face) := by decide
  have hn₂ : (⟨true,true⟩ : Face) ∉ ({⟨false,false⟩,⟨false,true⟩} : Finset Face) := by decide
  have hn₃ : (⟨false,false⟩ : Face) ∉ ({⟨false,true⟩} : Finset Face) := by decide
  rw [perimeter,faces,sum_insert hn₁,sum_insert hn₂,sum_insert hn₃,sum_singleton]
  simp only [Face.artificial, Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false,
    faceCount,add_mul,ite_mul,one_mul,zero_mul,add_assoc]

theorem count_cell (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (j : ℕ) (b : Bool) :
    faceCount L (region P v j) b = faceCount (N*K) (window N K v j) b := by
  have h₁ : 0 < (region P v j).lo b ↔ 0 < (window N K v j).lo b :=
    artificial_iff P hℓ hK hv ⟨b,false⟩ j
  have h₂ : (region P v j).hi b + 1 < L ↔ (window N K v j).hi b + 1 < N*K :=
    artificial_iff P hℓ hK hv ⟨b,true⟩ j
  simp only [faceCount,h₁,h₂]

theorem count_eq_two (L : ℕ) (V : Box) (b : Bool) :
    faceCount L V b = 2 ↔ 0 < V.lo b ∧ V.hi b + 1 < L := by
  unfold faceCount
  split_ifs <;> omega


theorem all_artificial (L : ℕ) (V : Box) :
    (∀ f : Face, f.artificial L V) ↔ faceCount L V true = 2 ∧ faceCount L V false = 2 := by
  rw [count_eq_two,count_eq_two]
  constructor
  · intro h
    exact ⟨⟨h ⟨true,false⟩,h ⟨true,true⟩⟩,h ⟨false,false⟩,h ⟨false,true⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨b,c⟩
    cases b <;> cases c
    · exact h₃
    · exact h₄
    · exact h₁
    · exact h₂

theorem cell_count_axis (hK : 0 < K) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) (b : Bool) :
    let R := window N K v j
    (faceCount (N*K) R b = 1 ∧ (R.axis b).card = K+j) ∨
    (faceCount (N*K) R b = 2 ∧ (R.axis b).card = K+2*j) := by
  let w := coord b v
  have hw : w < N := coord_lt b hv
  have hlo : w*K = 0 ∨ K ≤ w*K := by
    rcases Nat.eq_zero_or_pos w with h | h
    · left; rw [h,zero_mul]
    · right; simpa using Nat.mul_le_mul_right K (show 1 ≤ w from h)
  have hhi : (w+1)*K = N*K ∨ (w+1)*K+K ≤ N*K := by
    rcases (show w+1 ≤ N from hw).eq_or_lt with h | h
    · left; rw [h]
    · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K h
  have hsize := Nat.mul_le_mul_right K hN
  simp only [Nat.succ_mul] at hhi
  simp only [faceCount,window,lowerCell,upperCell,Box.card_axis,Nat.succ_mul]
  unfold w at *
  split_ifs <;> omega



def commonPad (L : ℕ) (V : Box) (j : ℕ) : ℕ :=
  if ∀ f : Face, f.artificial L V then 2*j else j

theorem region_axis_cases (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hN : 3 ≤ N) (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) (b : Bool) :
    let V := region P v j
    let z := (V.axis b).card
    (faceCount L V b = 1 ∧ (K+j)*ℓ ≤ z ∧ z ≤ (K+j)*(ℓ+3)) ∨
    (faceCount L V b = 2 ∧ (K+2*j)*ℓ ≤ z ∧ z ≤ (K+2*j)*(ℓ+3)) := by
  have h := region_width P hℓ hK hv j b
  dsimp only
  rw [count_cell P hℓ hK hv]
  rcases cell_count_axis hK hN hv hj hu b with ⟨hn,hw⟩ | ⟨hn,hw⟩
  · rw [hw] at h; exact Or.inl ⟨hn,h⟩
  · rw [hw] at h; exact Or.inr ⟨hn,h⟩

theorem perimeter_bounds (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hN : 3 ≤ N) (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    let V := region P v j
    let k := K + commonPad L V j
    2*(K*ℓ) ≤ perimeter L V ∧ perimeter L V ≤ 4*(k*(ℓ+3)) ∧
    ∀ b, k*ℓ ≤ (V.axis b).card := by
  have h₁ := region_axis_cases P hℓ hK hN hv hj hu true
  have h₂ := region_axis_cases P hℓ hK hN hv hj hu false
  dsimp only at h₁ h₂ ⊢
  rw [perimeter_eq,commonPad,all_artificial]
  rcases h₁ with ⟨h₁,hl₁,hu₁⟩ | ⟨h₁,hl₁,hu₁⟩ <;>
    rcases h₂ with ⟨h₂,hl₂,hu₂⟩ | ⟨h₂,hl₂,hu₂⟩ <;>
    simp only [h₁,h₂,(show (1 : ℕ) ≠ 2 by decide), true_and, and_true, false_and,and_false,and_self,↓reduceIte,
      Bool.forall_bool, add_mul, mul_assoc] at * <;> omega



theorem ceilingCost {V : Box} {k : ℕ} (hℓ : 73 ≤ ℓ) (hk : 50*d ≤ k)
    (hp : perimeter L V ≤ 4*(k*(ℓ+3))) :
    ceilingCap L V + 2*d ≤ k*ℓ := by
  have hmul := Nat.mul_le_mul_left k hℓ
  rw [Nat.mul_add k ℓ] at hp
  have hineq : 6*perimeter L V ≤ 25*(k*ℓ - 2*d) := by omega
  have hceil : ceilingCap L V ≤ k*ℓ - 2*d := by
    rw [ceilingCap,Nat.ceil_le,cap]
    have hh : 6*(perimeter L V : ℝ) ≤ 25*((k*ℓ - 2*d : ℕ) : ℝ) := by
      exact_mod_cast hineq
    linarith
  omega

theorem cap_core (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    let V := region P v j
    let U := ceilingCap L V
    (∀ b, U ≤ ((core L d V).axis b).card) ∧ U ≤ 2*(K*ℓ) ∧
    U ≤ K*ℓ+2*(j*ℓ-d) ∧ U ≤ K*ℓ+(j*ℓ-d)+outerBuffer L d ℓ j V := by
  let V := region P v j
  obtain ⟨_,hper,hw⟩ := perimeter_bounds P (by omega) (by omega) hN hv hj hu
  have hh := ceilingCost (d := d) (by omega : 73 ≤ ℓ) (by omega) hper
  change ceilingCap L V + 2*d ≤ (K+commonPad L V j)*ℓ at hh
  change (∀ b, ceilingCap L V ≤ ((core L d V).axis b).card) ∧ _
  constructor
  · intro b
    have h : ceilingCap L V + 2*d ≤ (V.axis b).card := hh.trans (hw b)
    rw [Box.card_axis] at h ⊢
    have hlo := core_lo L d V b
    have hhi := core_hi L d V b
    omega
  · have hmul := Nat.mul_le_mul_right ℓ (by omega : 2*j ≤ K)
    rw [Nat.mul_assoc] at hmul
    rw [Nat.add_mul] at hh
    unfold commonPad at hh
    unfold outerBuffer
    unfold V at *
    split_ifs at hh ⊢ <;> (try rw [Nat.mul_assoc] at hh) <;> omega


end

end Paper.DepthGeometry
