import BandNoiseAudit

/-!
Scalar closure of the revised S1 estimate. Constants are chosen before the
grid, window, mask probability and error. The physical and geometric inputs
are stated in `Inputs` and are needed only in the nontrivial regime.
-/
set_option autoImplicit false
namespace Paper.BandClosure
open Finset Real FinalLayer BandAudit
noncomputable section

/-- At fixed depth, D bounds each block side, A is the row constant,
B is the whole-block constant and v discounts an unread row or column. -/
structure Parameters where
  D : ℕ
  A : ℝ
  B : ℝ
  lam : ℝ
  v : ℝ
  ξ : ℝ
  η : ℝ
  r : ℝ
  side : 1 ≤ D
  row_nn : 0 ≤ A
  leaf_nn : 0 ≤ B
  decay : 0 < lam
  discount : 0 ≤ v
  discount_le : v ≤ ξ
  window : exp (-lam/2) ≤ ξ
  mix : 0 < η
  mix_le : η ≤ 1
  gap : ξ < r
  strict : r < 1

abbrev sites (L : ℕ) : ℝ := ((L^2 : ℕ) : ℝ)
def alpha (P : Parameters) := 1-P.η+P.η/P.r*P.ξ
def blockFactor (P : Parameters) : ℝ := ((P.D^2 : ℕ) : ℝ) * (2*P.B)
def corner (P : Parameters) : ℝ := (1/(1-exp (-(1-alpha P)/2)))^2

/-- The block costs are padded by zeros to D² sites. The decomposition,
the row estimate before absorbing n, the reduction to iid trials, and the
whole-block and one-loss estimates in the tree are external hypotheses.
No exponential bound on the total error or the summed block costs is assumed. -/
structure Inputs (P : Parameters) (L w : ℕ) (γ error : ℝ) where
  N : ℕ
  b : ℕ → ℕ
  grid : 0 < N
  grid_le : N ≤ L
  width : (L : ℝ) ≤ P.D * (N : ℝ)
  cover : ∀ f < N, (L : ℝ) ≤ P.D * ((f + b f : ℕ) : ℝ) + w + 3 * (P.D : ℝ)
  row : Fin (L^2) → ℝ
  block : ℕ → ℕ → Fin (P.D^2) → ℝ
  x : ℕ → ℕ → Fin (P.D^2) → ℕ → ℝ
  decomposition : error ≤ (∑ i, row i) +
    ∑ f ∈ range N, ∑ t ∈ range N, ∑ i, block f t i
  sliding : ∀ i, row i ≤ P.A * (sites L * exp (-P.lam * w))
  iid : ∀ f < N, ∀ t < N, ∀ i, block f t i ≤ trials (1-(1-γ)^N) (b f) (x f t i)
  tree : ∀ f < N, ∀ t < N, ∀ i, ∀ k ≤ b f, ∃ j u, j+u = min w (f+t+k) ∧
    LossTree P.B (sites L * exp (-P.lam * w)) P.v P.η P.r j u (x f t i k)

variable {P : Parameters} {L w : ℕ} {γ error c : ℝ}

theorem alpha_bounds (P : Parameters) : 0 < alpha P ∧ alpha P < 1 := by
  have hx := (exp_pos _).trans_le P.window
  obtain ⟨ha, hb⟩ := contraction P.mix P.mix_le hx P.gap P.strict
  exact ⟨hx.trans_le ha, hb⟩

theorem block_nonneg (P : Parameters) : 0 ≤ blockFactor P :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) P.leaf_nn)

theorem target_sum (I : Inputs P L w γ error)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (f : ℕ) (hf : f < I.N) (t : ℕ) (ht : t < I.N) :
    (∑ i, I.block f t i) ≤
      blockFactor P * capMean (alpha P) (1-(1-γ)^I.N) (I.b f) f t w := by
  obtain ⟨hp,hp1⟩ := success_bounds hg hg1 I.N
  have step (i : Fin (P.D^2)) := (I.iid f hf t ht i).trans
    (one_target (I.x f t i) (I.tree f hf t ht i) P.leaf_nn P.discount P.discount_le
      ((exp_pos _).trans_le P.window) P.mix P.mix_le P.gap P.strict
      (window_budget w hwin P.window) hp hp1)
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, blockFactor, alpha,
    mul_assoc] using h

theorem row_sum (I : Inputs P L w γ error)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hc : c ≤ P.lam/2) :
    (∑ i, I.row i) ≤ P.A * sites L * exp (-c*w) := by
  have hd : sites L * exp (-P.lam*w) ≤ exp (-c*w) := by
    calc
      _ = sites L * exp (-P.lam/2*w) * exp (-P.lam/2*w) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring
      _ ≤ 1 * exp (-P.lam/2*w) := mul_le_mul_of_nonneg_right hwin (exp_pos _).le
      _ ≤ _ := by
        rw [one_mul, exp_le_exp, neg_div]
        exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)
  have step (i) := (I.sliding i).trans (mul_le_mul_of_nonneg_left hd P.row_nn)
  refine (sum_le_sum (s := univ) (fun i _ => step i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_comm (sites L) P.A]

/-- Rate constraints involve only the fixed parameters. -/
structure Rate (P : Parameters) (c : ℝ) : Prop where
  pos : 0 < c
  sliding : c ≤ P.lam/2
  loss : c ≤ 1-alpha P
  shape : 2*c * (P.D:ℝ)^2 ≤ (1-alpha P) * (1/(2*(P.D:ℝ)))/2

theorem rate_exists (P : Parameters) : ∃ c, Rate P c := by
  obtain ⟨u,hu,hr⟩ := choose_c (show (1 : ℝ) ≤ P.D by exact_mod_cast P.side)
    (alpha_bounds P).2
  let c := min u (min (P.lam/2) (1-alpha P))
  have hm := min_le_right u (min (P.lam/2) (1-alpha P))
  refine ⟨c, lt_min hu (lt_min (half_pos P.decay) (sub_pos.mpr (alpha_bounds P).2)),
    hm.trans (min_le_left _ _), hm.trans (min_le_right _ _), ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left u _) (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg _)).trans hr

theorem block_sum (I : Inputs P L w γ error) (R : Rate P c)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hw : 4*w ≤ L) (hbig : 12*(P.D : ℝ) ≤ L) :
    (∑ f ∈ range I.N, ∑ t ∈ range I.N, ∑ i, I.block f t i) ≤
      blockFactor P * ((I.N : ℝ)^2 * exp (-c*w) +
        (exp (-c*w) + exp (-c*(sites L*γ))) * corner P) := by
  have hD : (1 : ℝ) ≤ P.D := by exact_mod_cast P.side
  have hn : (I.N : ℝ) ≤ L := by exact_mod_cast I.grid_le
  have hw' : 4*(w : ℝ) ≤ L := by exact_mod_cast hw
  have shape (f : ℕ) (hf : f < I.N) :=
    physical_rows hD (Nat.cast_nonneg I.N) hn I.width hw' hbig (I.cover f hf)
  obtain ⟨hn2,hL,_⟩ := shape 0 I.grid
  have hn' : sites L ≤ (P.D:ℝ)^2 * (I.N:ℝ)^2 := by
    simpa only [sites, Nat.cast_pow] using hn2
  have hr : 0 ≤ 1 / (2*(P.D:ℝ)) := by positivity
  have h := sum_target_bounds I.b (fun f t => ∑ i, I.block f t i) hg hg1
    (alpha_bounds P).1.le (alpha_bounds P).2 hr R.pos R.shape hL hn' (by omega : w ≤ L)
    (fun f hf => (shape f hf).2.2) (block_nonneg P) (target_sum I hg hg1 hwin)
  have he : alpha P ≤ exp (-c) := by linarith [R.loss, add_one_le_exp (-c)]
  have hp : alpha P ^ w ≤ exp (-c*w) := by
    rw [mul_comm (-c), exp_nat_mul]
    exact pow_le_pow_left₀ (alpha_bounds P).1.le he _
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) le_rfl) (block_nonneg P))

def coefficient (P : Parameters) : ℝ :=
  P.A + blockFactor P + blockFactor P * corner P

def tail (c : ℝ) (L w : ℕ) (γ : ℝ) : ℝ :=
  sites L * exp (-c*w) + exp (-c*(sites L*γ))

theorem large_grid (I : Inputs P L w γ error) (R : Rate P c)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hw : 4*w ≤ L) (hbig : 12*(P.D : ℝ) ≤ L) (hn : 1 ≤ sites L) :
    error ≤ coefficient P * tail c L w γ := by
  have hN : (I.N:ℝ)^2 ≤ sites L := by
    rw [sites, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast I.grid_le) 2
  exact combine hn hN P.row_nn (block_nonneg P) (sq_nonneg _)
    (I.decomposition.trans (add_le_add (row_sum I hwin R.sliding)
      (block_sum I R hg hg1 hwin hw hbig)))

/-- Small grids and short windows require only the unit bound on TV. -/
structure Applicable (P : Parameters) (L w : ℕ) (γ error : ℝ) : Prop where
  size : 1 ≤ L
  window : 4*w ≤ L
  prob : 0 ≤ γ
  prob_le : γ ≤ 1
  tv : error ≤ 1
  physical : 12 * (P.D : ℝ) ≤ L → sites L * exp (-P.lam/2*w) ≤ 1 →
    Nonempty (Inputs P L w γ error)

theorem sites_one (hL : 1 ≤ L) : 1 ≤ sites L := by
  unfold sites
  exact_mod_cast (one_le_pow₀ hL : 1 ≤ L^2)

/-- The revised S1 scalar estimate with two distinct exponents. The parameters
do not depend on any grid or error. The admissible range includes w = 0. -/
theorem strong_S1 (P : Parameters) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (L w : ℕ) (γ error : ℝ), Applicable P L w γ error →
      error ≤ C * (sites L * exp (-c*w) + exp (-c*(sites L*γ))) := by
  obtain ⟨c,R⟩ := rate_exists P
  let C := max 1 (max (coefficient P) (exp (c*(12*(P.D:ℝ)))))
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : max (coefficient P) (exp (c*(12*(P.D:ℝ)))) ≤ C := le_max_right _ _
  refine ⟨C, c, hC, R.pos, ?_⟩
  intro L w γ error H
  have hn := sites_one H.size
  have hn0 := zero_le_one.trans hn
  have htail : sites L * exp (-c*w) ≤ tail c L w γ :=
    le_add_of_nonneg_right (exp_pos _).le
  have ht0 := (mul_nonneg hn0 (exp_pos _).le).trans htail
  rcases le_total 1 (sites L * exp (-P.lam/2*w)) with hshort | hwin
  · exact (short_window (Nat.cast_nonneg w) hn0 R.sliding hshort H.tv).trans
      (htail.trans (le_mul_of_one_le_left ht0 hC))
  rcases le_total (12*(P.D:ℝ)) (L:ℝ) with hbig | hsmall
  · obtain ⟨I⟩ := H.physical hbig hwin
    exact (large_grid I R H.prob H.prob_le hwin H.window hbig hn).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC') ht0)
  · have hw : (w:ℝ) ≤ L := by
      exact_mod_cast (show w ≤ L by have := H.window; omega)
    have h1 : 1 ≤ exp (c*(12*(P.D:ℝ))) * exp (-c*w) := by
      rw [← exp_add, one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left (hw.trans hsmall) R.pos.le]
    exact H.tv.trans (h1.trans (mul_le_mul ((le_max_right _ _).trans hC')
      ((le_mul_of_one_le_left (exp_pos _).le hn).trans htail)
      (exp_pos _).le (zero_le_one.trans hC)))

/-- At fixed precision the sufficient mean loss count is independent of L.
This controls the truncation contribution only. -/
theorem strong_S1_precision (P : Parameters) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (L w : ℕ) (γ error ε : ℝ),
      Applicable P L w γ error → 0 < ε →
      log (4*C*sites L/ε)/c ≤ w → log (4*C/ε)/c ≤ sites L*γ → error ≤ ε/2 := by
  obtain ⟨C,c,hC,hc,h⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro L w γ error ε H he hw hμ
  exact (h L w γ error H).trans (precision (zero_lt_one.trans_le (sites_one H.size))
    hc (zero_lt_one.trans_le hC) he hw hμ)

/-- A finite scalar witness in the large-grid regime, with a nonzero
contribution from each block. The last corner at positive k uses an erase
node. This witness makes no claim of circuit realizability. -/
theorem finite_witness :
    ∃ P : Parameters, 12*(P.D:ℝ) ≤ 12 ∧ sites 12 * exp (-P.lam/2*1) ≤ 1 ∧
      Nonempty (Inputs P 12 1 (1/2) (1/2)) := by
  have he : exp (-(300:ℝ)/2) ≤ 1/151 := by
    rw [neg_div, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (300/2)])
  let p : Parameters := ⟨1, 1, 1, 300, 1/2, 1/2, 1/2, 3/4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    le_rfl, he.trans (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨p, by norm_num [p], ?_, ⟨{
    N := 12
    b := fun f => 10-f
    grid := by norm_num
    grid_le := le_rfl
    width := by norm_num [p]
    cover := ?_
    row := fun _ => 0
    block := fun _ _ _ => 1/288
    x := fun _ _ _ _ => 1/288
    decomposition := ?_
    sliding := ?_
    iid := ?_
    tree := ?_
  }⟩⟩
  · change sites 12 * exp (-(300:ℝ)/2*1) ≤ 1
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (by norm_num [sites])
  · intro f _
    have hf : (10:ℝ) ≤ ((f+(10-f) : ℕ) : ℝ) := by
      exact_mod_cast (show 10 ≤ f+(10-f) by omega)
    simp only [p, Nat.cast_one, Nat.cast_ofNat]
    linarith
  · simp only [sum_const_zero, zero_add, sum_const, card_univ, Fintype.card_fin, card_range,
      nsmul_eq_mul]
    norm_num [p]
  · intro _
    exact mul_nonneg p.row_nn (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
  · intro f _ t _ i
    simpa using (trials_geometric (1-(1-(1/2:ℝ))^12) (1/288) 0 1 (10-f)).symm.le
  · intro f _ t _ i k _
    let W := sites 12 * exp (-p.lam * (↑(1:ℕ) : ℝ))
    have hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
    have leaf (u : ℕ) (hu : u ≤ 1) :
        LossTree p.B W p.v p.η p.r 0 u (1/2) := by
      apply LossTree.whole
      change (1:ℝ)/2 ≤ 1 * (W + (1/2)^u)
      interval_cases u <;> norm_num <;> linarith
    by_cases cornerCase : f+t = 0 ∧ 0 < k
    · refine ⟨1,0,by omega, LossTree.erase (leaf 0 (by decide)) (leaf 1 le_rfl) ?_⟩
      norm_num [p]
    · refine ⟨0,min 1 (f+t+k), Nat.zero_add _, LossTree.whole ?_⟩
      have hu := (min_le_left 1 (f+t+k))
      have hu' := leaf (min 1 (f+t+k)) hu
      cases hu' with
      | whole h => exact le_trans (by norm_num : (1:ℝ)/288 ≤ 1/2) h

end
end Paper.BandClosure
