import Paper.DepthGeometryEndpoint
import Paper.DepthGeometryExamples

/-!
# Numerical clearances and intermediate estimates for the shell argument
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

open Real Paper.DepthProof Paper.DepthNumbers Paper.ShellJoint.Stopping

variable {L N K ℓ d j : ℕ} {P : Partition L (N*K) ℓ} {v : Point}

theorem shell_three_layers (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hj : 12003 ≤ j) {a : ℕ} (ha : a ≤ 6000) {p : Point} (hp : p ∈ grid L)
    (hs : blockDist K v (P.cell p) = 2*a) :
    p ∈ (region P v (j-3)).sites ∧ ∀ f : Face,
      f.artificial (N*K) (window N K v j) →
        3 ≤ f.depth (window N K v j) (P.cell p) := by
  refine ⟨(mem_region P hℓ hK hv).mpr ⟨hp,by omega⟩,?_⟩
  intro f hf
  have hm := Box.mem_axis.mp (Box.mem_sites.mp
    ((mem_window hK hv (j := j-3)).mpr ⟨P.cell_mem hp,by omega⟩) f.normal)
  simp only [Face.artificial,Face.depth,window,lowerCell,upperCell] at hf hm ⊢
  have : 0 < (coord f.normal v + 1)*K := Nat.mul_pos (Nat.succ_pos _) hK
  split_ifs at hf ⊢ <;> omega

theorem side_estimate (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hv : v ∈ grid N)
    (hu : j ≤ 49*K/100) (b : Bool) :
    let x := (d:ℝ)/550
    let M := 198/100 * (K:ℝ)*(ℓ+3)
    (((region P v j).axis b).card:ℝ) ≤ M ∧ M ≤ 487872000*x^2 := by
  have hk : 0 < K := by omega
  obtain ⟨hx,_,hl⟩ := scale_widths hd hℓ
  have hj : (K:ℝ)+2*j ≤ 198/100*K := by
    have h : 100*(j:ℝ) ≤ 49*K := by exact_mod_cast (by omega : 100*j ≤ 49*K)
    linarith
  constructor
  · have ht : (((region P v j).axis b).card:ℝ) ≤ ((K:ℝ)+2*j)*(ℓ+3) := by
      exact_mod_cast (region_width P (by omega) hk hv j b).2.trans
        (Nat.mul_le_mul_right _ (window_width hk hv j b).2)
    exact ht.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  · have h₁ : (K:ℝ) = 140*ℓ := by exact_mod_cast hK
    have h₂ : (198:ℝ)/100*K ≤ 198/100*140*1321*((d:ℝ)/550) := by linarith
    have h₃ : (ℓ:ℝ)+3 ≤ 1324*((d:ℝ)/550) := by linarith
    apply (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans
    linarith only [sq_nonneg ((d:ℝ)/550)]


theorem normal_hit_clearance {w i a : ℕ} (hK : 12000 < K)
    (hw : w < N) (hi : i < N*K) (ha : a ∈ Icc 1 6000)
    (hs : axisDist K w i = 2*a) :
    (w + 1 = i/K ∨ i/K + 1 = w) ∧ K-12000 ≤ i ∧ i+1+(K-12000) ≤ N*K := by
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  have hk : 0 < K := by omega
  have hclose := ShellTransfer.axis_near hk (hs.trans_lt (by omega))
  have hne : w ≠ i/K := by
    intro he
    have h := ShellTransfer.parent_interval hk i
    rw [← he] at h
    unfold axisDist at hs
    omega
  have h₁ : w*K = 0 ∨ K ≤ w*K := by
    rcases Nat.eq_zero_or_pos w with h|h
    · left; simp [h]
    · right; exact Nat.le_mul_of_pos_left K h
  have h₂ : (w+1)*K = N*K ∨ (w+1)*K+K ≤ N*K := by
    rcases (show w+1 ≤ N from hw).eq_or_lt with h|h
    · left; rw [h]
    · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K h
  unfold axisDist at hs
  rw [Nat.succ_mul] at hs h₂
  omega

theorem clearances (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) :
    d/2+1 < ℓ/2 ∧ d < ℓ-d-2 ∧ 2*(d+7) < ℓ ∧ 2*(d+2+100) < ℓ ∧
      (49*K/100)*ℓ < (K-2*6000)*ℓ := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem added_cell_count (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ)
    (hK : 2 ≤ K) (hv : v ∈ grid N) (X : Finset Point) (j : ℕ) :
    let D := occupied P v X (j+1)
    let b := (boundaryCells N K v (j+1) D).card
    let δ := D.card - (occupied P v X j).card
    let B := (record P v X (j+1)).I.card
    b ≤ δ ∧ B-b ≤ min 4 δ ∧ (0 < B → 0 < δ) := by
  have h := occupied_growth P hℓ (by omega) hv X j
  have hh := signs_cost P hK hv (j+1) (occupied P v X (j+1))
  dsimp only [record]
  omega

theorem idle_log_bound {J B : ℕ} (hJ : J ≤ 4*B) (hℓ : 1320 ≤ ℓ) :
    (J:ℝ)*log 2 ≤ 3/1000*B*ℓ := by
  have h := Paper.DepthProof.idle_bound (B := (B:ℝ)) (ℓ := (ℓ:ℝ)) (J := J)
    (by exact_mod_cast hJ) (Nat.cast_nonneg _) (by exact_mod_cast hℓ)
  rwa [← exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul,exp_le_exp] at h


theorem inverse_at_zero {w : ℝ} (hw : 3 < w) : inverse w 0 = 0 := by
  rw [inverse,add_zero,sqrt_sq (by linarith : 0 ≤ w-3),sub_self,mul_zero]

theorem inverse_lower_fraction {k b : ℕ} (hℓ : 3 < ℓ) (hb : 250*b ≤ k) :
    996/1000 * inverseCount ℓ k ≤ inverseCount ℓ (k-b) := by
  have hw : (3:ℝ) < ℓ := by exact_mod_cast hℓ
  have hx : (k:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg _)
  have hy := (inverse_strictConcave hw).concaveOn.2 hx (Set.left_mem_Ici)
    (by norm_num : (0:ℝ) ≤ 996/1000) (by norm_num : (0:ℝ) ≤ 4/1000) (by norm_num)
  simp only [smul_eq_mul,inverse_at_zero hw,mul_zero,add_zero] at hy
  rw [← inverse_nat,← inverse_nat]
  refine hy.trans ((inverse_strictMono hw).monotoneOn
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) ?_)
  rw [Nat.cast_sub (by omega : b ≤ k)]
  have h : 250*(b:ℝ) ≤ k := by exact_mod_cast hb
  linarith

theorem inverse_cell_chain {k b u : ℕ} (hℓ : 3 < ℓ) (hb : 250*b ≤ k)
    (hu : 4*((k-b)*(ℓ-3)^2) ≤ 4*(u*(ℓ-3)^2) + u^2) :
    996/1000 * inverseCount ℓ k ≤ inverseCount ℓ (k-b) ∧
    inverseCount ℓ (k-b) ≤ (u:ℝ) := by
  refine ⟨inverse_lower_fraction hℓ hb,?_⟩
  have h₁ : (4:ℝ)*(((k-b:ℕ):ℝ)*((ℓ-3:ℕ):ℝ)^2) ≤
      4*((u:ℝ)*((ℓ-3:ℕ):ℝ)^2)+(u:ℝ)^2 := by exact_mod_cast hu
  rw [Nat.cast_sub hℓ.le,Nat.cast_ofNat] at h₁
  have hpos : 0 < (ℓ:ℝ)-3 := sub_pos.mpr (by exact_mod_cast hℓ)
  have hr : 0 < 4*((ℓ:ℝ)-3)^2 := by positivity
  let t := inverseCount ℓ (k-b)
  have he : ((k-b:ℕ):ℝ)*(4*((ℓ:ℝ)-3)^2) = t*(4*((ℓ:ℝ)-3)^2) + t^2 := by
    rw [inverse_equation hℓ (k-b),add_mul,div_mul_cancel₀ _ hr.ne']
  by_contra! hh
  have hlt : (u:ℝ) < t := hh
  linarith only [h₁,he,mul_lt_mul_of_pos_right hlt hr,
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 2]

end

end Paper.DepthGeometry
