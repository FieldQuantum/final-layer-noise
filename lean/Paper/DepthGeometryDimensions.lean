import Paper.DepthGeometryFailures

/-!
# Perimeter and core dimensions by number of physical sides
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

variable {L N K ℓ d j : ℕ} {v : Point}

/-- Number of physical sides after clipping to the square. -/
def physicalSides (L : ℕ) (V : Box) : ℕ :=
  4 - (faceCount L V true + faceCount L V false)

theorem core_axis_loss (L d : ℕ) (V : Box) (b : Bool) :
    (V.axis b).card ≤ ((core L d V).axis b).card + faceCount L V b * d := by
  simp only [Box.card_axis,core,faceCount,add_mul,ite_mul,one_mul,zero_mul]
  split_ifs <;> omega

theorem relative_width (hℓ : 1320 ≤ ℓ) : ((ℓ:ℝ)+3)/ℓ < 1003/1000 := by
  have hl : (1320:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < ℓ)]
  linarith

private theorem axis_bounds (P : Partition L (N*K) ℓ) (hℓ : 1320 ≤ ℓ)
    (hK : 0 < K) (hN : 3 ≤ N) (hv : v ∈ grid N)
    (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) (b : Bool) (d : ℕ) :
    let V := region P v j
    let a := faceCount L V b
    let S := (K:ℝ)*ℓ
    let T := (j:ℝ)*ℓ
    (a = 1 ∨ a = 2) ∧
      ((V.axis b).card:ℝ) ≤ 1003/1000 * (S + a*T) ∧
      S + a*(T-d) ≤ (((core L d V).axis b).card:ℝ) := by
  let V := region P v j
  let a := faceCount L V b
  have ha : (a = 1 ∨ a = 2) ∧
      (K+a*j)*ℓ ≤ (V.axis b).card ∧ (V.axis b).card ≤ (K+a*j)*(ℓ+3) := by
    rcases region_axis_cases P (by omega) hK hN hv hj hu b with ⟨h,h'⟩|⟨h,h'⟩
    · refine ⟨Or.inl h,?_⟩
      rw [show a = 1 from h,one_mul]
      exact h'
    · refine ⟨Or.inr h,?_⟩
      rw [show a = 2 from h]
      exact h'
  have hl : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hw := (div_lt_iff₀ hl).mp (relative_width hℓ)
  have h₁ : ((V.axis b).card:ℝ) ≤ ((K:ℝ)+a*j)*(ℓ+3) := by exact_mod_cast ha.2.2
  have h₂ : ((K:ℝ)+a*j)*ℓ ≤ (((core L d V).axis b).card:ℝ) + a*d := by
    exact_mod_cast (ha.2.1.trans (core_axis_loss L d V b))
  refine ⟨ha.1,?_,?_⟩
  · exact h₁.trans ((mul_le_mul_of_nonneg_left hw.le (by positivity)).trans_eq (by
      dsimp only [a,V]
      ring))
  · dsimp only [a,V] at h₂ ⊢
    linarith only [h₂]

private theorem physical_scales (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hj : 12003 ≤ j) :
    100*(d:ℝ) < K*(ℓ:ℝ) ∧ (d:ℝ) < j*(ℓ:ℝ) := by
  have h₁ := Nat.le_mul_of_pos_right K (by omega : 0 < ℓ)
  have h₂ := Nat.le_mul_of_pos_left ℓ (by omega : 0 < j)
  exact_mod_cast (show 100*d < K*ℓ ∧ d < j*ℓ by omega)

/-- The three perimeter estimates use the actual number of physical sides.
In particular, a clipped axis contributes just one artificial side. -/
theorem perimeter_three (P : Partition L (N*K) ℓ) (hℓ : 1320 ≤ ℓ)
    (hK : 0 < K) (hN : 3 ≤ N) (hv : v ∈ grid N)
    (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    let V := region P v j
    let n := physicalSides L V
    let R := (perimeter L V:ℝ)/4
    let S := (K:ℝ)*ℓ
    let T := (j:ℝ)*ℓ
    (n = 0 ∧ R ≤ 1003/1000*(S + 2*T)) ∨
    (n = 1 ∧ R ≤ 1003/1000*(3*S/4 + T)) ∨
    (n = 2 ∧ R ≤ 1003/1000*((S + T)/2)) := by
  obtain ⟨h₁,hw₁,_⟩ := axis_bounds P hℓ hK hN hv hj hu true 0
  obtain ⟨h₂,hw₂,_⟩ := axis_bounds P hℓ hK hN hv hj hu false 0
  dsimp only [physicalSides]
  rw [perimeter_eq]
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    simp only [h₁,h₂,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,one_mul] at hw₁ hw₂ ⊢
  · exact Or.inr <| Or.inr ⟨trivial,by linarith only [hw₁,hw₂]⟩
  · exact Or.inr <| Or.inl ⟨trivial,by linarith only [hw₁,hw₂]⟩
  · exact Or.inr <| Or.inl ⟨trivial,by linarith only [hw₁,hw₂]⟩
  · exact Or.inl ⟨trivial,by linarith only [hw₁,hw₂]⟩


theorem core_minimum (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    let V := region P v j
    let S := (K:ℝ)*ℓ
    let T := (j:ℝ)*ℓ
    let M := if physicalSides L V = 0 then S+2*T-2*d else S+T-d
    cap L V < M ∧ ∀ b, M ≤ (((core L d V).axis b).card:ℝ) := by
  have hℓ' : 1320 ≤ ℓ := by omega
  have hK' : 0 < K := by omega
  obtain ⟨hS,hT⟩ := physical_scales hd hℓ hK hj
  have hd' := Nat.cast_nonneg (α := ℝ) d
  dsimp only
  constructor
  · unfold cap
    rcases perimeter_three P hℓ' hK' hN hv hj hu with ⟨hn,h⟩|⟨hn,h⟩|⟨hn,h⟩ <;>
      rw [hn] <;> norm_num <;> linarith only [h,hS,hT,hd']
  · intro b
    obtain ⟨ha,_,hb⟩ := axis_bounds P hℓ' hK' hN hv hj hu b d
    split
    · next hn =>
      have h₁ := (axis_bounds P hℓ' hK' hN hv hj hu true d).1
      have h₂ := (axis_bounds P hℓ' hK' hN hv hj hu false d).1
      unfold physicalSides at hn
      have he : faceCount L (region P v j) b = 2 := by cases b <;> omega
      rw [he,Nat.cast_ofNat] at hb
      linarith only [hb]
    · rcases ha with h|h <;> rw [h] at hb <;> push_cast at hb <;>
        linarith only [hb,hT]


/-- Quantitative inequalities that make a saturated cap pass the last row. -/
theorem cap_threshold (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    let V := region P v j
    let S := (K:ℝ)*ℓ
    let x := (d:ℝ)/550
    100000000*x^2 < 48/100*S ∧ 48/100*S ≤ cap L V ∧
      (perimeter L V:ℝ) ≤ 420/100 * cap L V := by
  obtain ⟨h,_,_⟩ := perimeter_bounds P (by omega) (by omega) hN hv hj hu
  have hp : (2:ℝ)*(K*(ℓ:ℝ)) ≤ perimeter L (region P v j) := by exact_mod_cast h
  obtain ⟨hx,hlo,_⟩ := scale_widths hd hℓ
  have hs := pow_le_pow_left₀ (by positivity) hlo 2
  have he : (K:ℝ) = 140*ℓ := by exact_mod_cast hK
  dsimp only [cap]
  refine ⟨?_,by linarith only [hp],?_⟩
  · rw [he]
    linarith only [hs,one_le_pow₀ hx (n := 2)]
  · linarith only [Nat.cast_nonneg (α := ℝ) (perimeter L (region P v j))]

end

end Paper.DepthGeometry
