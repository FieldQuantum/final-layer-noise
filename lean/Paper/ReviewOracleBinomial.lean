import Paper.LossCount

/-!
# The count conditioning calculation of S6

This gives the displayed adjacent ratio, the Markov argument and the
original conditioning factor. The executable algorithm uses the sharper
first-moment bound in Paper.LossCount.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset Real FinalLayer Paper.FixedCount Paper.LossCount
variable {n k i j : ℕ} {p : ℝ}

theorem mass_ratio (hk : 0 < k) (hkn : k < n) (hj : j < n) :
    let p := (k:ℝ)/n
    countMass n p (j+1) / countMass n p j =
      ((n:ℝ)-j)/(j+1) * ((k:ℝ)/(n-k)) := by
  intro p
  have hk' : (k:ℝ) < n := by exact_mod_cast hkn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < 1-p := sub_pos.mpr ((div_lt_one hn').mpr hk')
  have hc : (n.choose (j+1) : ℝ) * (↑j+1) = (n.choose j : ℝ) * (↑n-↑j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  have hs : (1-p)^(n-j) = (1-p)^(n-(j+1))*(1-p) := by
    rw [← pow_succ,show n-(j+1)+1 = n-j by omega]
  have he : p / (1-p) = (k:ℝ)/(n-k) := by
    rw [div_eq_div_iff hq.ne' (sub_pos.mpr hk').ne']
    unfold p
    field_simp
  have hm : 0 < countMass n p j :=
    mul_pos (mul_pos (pow_pos hp _) (pow_pos hq _)) (Nat.cast_pos.mpr (Nat.choose_pos hj.le))
  rw [← he, div_mul_div_comm, div_eq_div_iff hm.ne' (by positivity)]
  unfold countMass
  rw [hs,pow_succ]
  linear_combination p^j * p * (1-p)^(n-(j+1)) * (1-p) * hc

theorem ratio_decreases (hk : 0 < k) (hkn : k < n) (hij : i < j) (hj : j < n) :
    let prob := countMass n ((k:ℝ)/n)
    prob (j+1) / prob j < prob (i+1) / prob i := by
  have hkn' : (k:ℝ) < n := by exact_mod_cast hkn
  have h : (i:ℝ) < j := by exact_mod_cast hij
  dsimp only
  rw [mass_ratio hk hkn hj,mass_ratio hk hkn (hij.trans hj)]
  apply mul_lt_mul_of_pos_right _ (div_pos (by positivity) (sub_pos.mpr hkn'))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h (by linarith : (0:ℝ) < n)]

theorem peak_ratios (hk : 0 < k) (hkn : k < n) :
    let prob := countMass n ((k:ℝ)/n)
    prob k / prob (k-1) = ((n:ℝ)-k+1)/(n-k) ∧
      1 < prob k / prob (k-1) ∧ prob (k+1) / prob k = (k:ℝ)/(k+1) ∧ prob (k+1) / prob k < 1 := by
  have hkn' : (k:ℝ) < n := by exact_mod_cast hkn
  have hn := sub_pos.mpr hkn'
  have h0 := mass_ratio hk hkn (show k-1 < n by omega)
  dsimp only at h0 ⊢
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one] at h0
  rw [h0,mass_ratio hk hkn hkn,sub_add_cancel,show (n:ℝ) - ((k:ℝ)-1) = n-k+1 by ring]
  have h1 : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have a : ((n:ℝ)-k+1)/k * (k/(n-k)) = (n-k+1)/(n-k) := by field_simp
  have b : ((n:ℝ)-k)/(k+1) * (k/(n-k)) = (k:ℝ)/(k+1) := by field_simp; ring
  rw [a,b]
  exact ⟨rfl,(one_lt_div hn).mpr (by linarith),rfl,(div_lt_one (by positivity)).mpr
    (by linarith)⟩

theorem markov_count (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n)
    (hm : (n:ℝ)*p = k) :
    let s := ∑ j ∈ range (min (2*k) n+1), countMass n p j
    1/2 ≤ s ∧ s ≤ (2*(k:ℝ)+1)*countMass n p k ∧
      1/(4*(k:ℝ)+2) ≤ countMass n p k := by
  intro s
  have hh : s = ∑ j ∈ range (n+1), if j ≤ 2*k then countMass n p j else 0 := by
    rw [← sum_filter]
    have hs : (range (n+1)).filter (fun j => j ≤ 2*k) = range (min (2*k) n+1) := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [hs]
  have hn (j : ℕ) : 0 ≤ countMass n p j :=
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) (by positivity)
  have hs : ∑ j ∈ range (n+1), countMass n p j = 1 := by
    calc
      _ = (p + (1-p)) ^ n := (add_pow _ _ _).symm
      _ = 1 := by simp
  have hmark : (2*(k:ℝ)+1)*1 ≤ k+(2*(k:ℝ)+1)*s := by
    have ht : (2*(k:ℝ)+1)*(∑ j ∈ range (n+1), countMass n p j) ≤
        (∑ j ∈ range (n+1), (j:ℝ)*countMass n p j) + (2*(k:ℝ)+1)*s := by
      rw [hh,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hn j))
      · rw [mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 2*k+1 ≤ j by omega)) (hn j)
    rwa [hs,first_moment,hm] at ht
  have hl : 1/2 ≤ s := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(k:ℝ)+1)
    linarith
  have hu : s ≤ (2*(k:ℝ)+1)*countMass n p k := by
    apply (sum_le_sum (s := range (min (2*k) n+1))
      (fun j hj => mode hp hp' hk hm j (by have := mem_range.mp hj; omega))).trans
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show min (2*k) n+1 ≤ 2*k+1 by omega)) (hn k)
  refine ⟨hl,hu,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Conditioning on a cardinality class is exact for any mask function,
including a mask-specific quantity already averaged over the circuits. -/
theorem conditioned (hn : Fintype.card V = n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n) (hm : (n:ℝ)*p = k) (f : Finset V → ℝ) :
    uniformMean k f =
      (∑ S ∈ powersetCard k univ, maskWeight p S * f S) / countMass n p k := by
  have hpos : 0 < countMass n p k :=
    lt_of_lt_of_le (by positivity) (markov_count hp hp' hk hm).2.2
  rw [eq_div_iff hpos.ne',mul_comm]
  have hc : (0:ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  unfold countMass uniformMean
  rw [hn,mul_assoc,mul_div_cancel₀ _ hc.ne',mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [maskWeight,card_sdiff (subset_univ S),card_univ,hn,(mem_powersetCard.mp hS).2]

theorem all_lost (S : Finset V) (hs : S.card = Fintype.card V) :
    univ \ S = ∅ ∧ Fintype.card (↥(univ \ S) → Bool) = 1 := by
  have hu : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,hs])
  simp [hu]

end Paper.ReviewOracle
