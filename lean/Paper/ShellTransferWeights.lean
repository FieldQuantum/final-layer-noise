import FinalLayer.JointPair

/-!
# The explicit shell activity in the planar estimates

At x ≥ 1 the activity z is small enough to pay the requested exponential
rate while retaining the summable weight exp(-12) on each occupied block.
The connected-set sums use the rooted probability estimate and arc
anchoring from FinalLayer, which work without an infinite-volume limit.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open Real Finset FinalLayer
noncomputable section

/-- The exponent from the shell test at x = d / 550. -/
def beta (x : ℝ) : ℝ := (50*x - log 2) / 24

/-- The square-root activity for the product of two defect families. -/
def weight (x : ℝ) : ℝ := exp (-12 * beta x)

variable {x : ℝ}

theorem beta_ge (hx : 1 ≤ x) : 2 ≤ beta x := by
  have h : log 2 ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [add_one_le_exp (1 : ℝ)])
  unfold beta
  linarith

theorem beta_pos (hx : 1 ≤ x) : 0 < beta x := lt_of_lt_of_le (by norm_num) (beta_ge hx)

theorem weight_pos (x : ℝ) : 0 < weight x := exp_pos _

theorem weight_sq (x : ℝ) : weight x ^ 2 = 2 * exp (-50*x) := by
  rw [weight, sq, ← exp_add, show -12 * beta x + -12 * beta x = log 2 + -50*x by
    unfold beta; ring, exp_add, exp_log (by norm_num : (0:ℝ) < 2)]

theorem weight_eq (x : ℝ) : weight x = √(2 * exp (-50*x)) := by
  rw [← weight_sq, Real.sqrt_sq (weight_pos x).le]

theorem beta_eq (hx : 1 ≤ x) : beta x = |log (weight x)| / 12 := by
  rw [weight, log_exp, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (beta_pos hx).le)]
  ring

/-- Quantitative slack after retaining the connected-set counting weight. -/
theorem weight_tail (hx : 1 ≤ x) {r n : ℕ} (hr : r ≤ n) :
    weight x ^ n ≤ exp (-(beta x+1) * r) * activity ^ n := by
  rw [weight, activity, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  have h₁ : (r : ℝ) ≤ n := by exact_mod_cast hr
  have h₂ := beta_ge hx
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ beta x + 1 by linarith)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem root_weight (D : Finset Point) (L : Finset (Finset Point))
    (hl : ∀ C ∈ L, C ⊆ D ∧ island touch C) :
    (∑ C ∈ L, activity ^ C.card) ≤ (D.card : ℝ) := by
  have h := sum_cover L D (fun C => activity^C.card) (fun C p => p ∈ C)
    (fun _ _ => pow_nonneg activity_pos.le _) (by
      intro C hc
      obtain ⟨p,hp⟩ := (hl C hc).2.1
      exact ⟨p,(hl C hc).1 hp,hp⟩)
  refine h.trans (le_trans (b := ∑ _p ∈ D, (1:ℝ)) ?_ (by simp))
  refine sum_le_sum fun p _ => ?_
  have hr := rooted_mass D p (L.filter fun C => p ∈ C) (by
    intro C hc
    obtain ⟨h,hp⟩ := mem_filter.mp hc
    exact ⟨(hl C h).1, (hl C h).2, hp⟩)
  exact (sum_le_sum fun C _ =>
    pow_le_pow_left₀ activity_pos.le (activity_small.trans
      (by norm_num : (1:ℝ)/4096 ≤ 1/512)) C.card).trans hr

theorem large_estimate (hx : 1 ≤ x) (N R : ℕ) :
    partitionZ (grid N) (truth (largeEvent R)) (weight x) ≤
      exp (2*((N:ℝ)^2 * exp (-beta x * R))) - 1 := by
  let F := family (grid N) (truth (largeEvent R))
  let Q := fun C : Finset Point => R ≤ C.card
  let L := animals (grid N) Q
  have hn : ∅ ∉ F := fun h => by simpa using (large_support h).1
  have hh := family_mass (grid N) Q (fun _ _ h h' => le_trans h' (card_le_card h))
    (insert ∅ F) (by
      intro W hw
      rcases mem_insert.mp hw with rfl | h
      · simp [blanket]
      · exact ⟨mem_powerset.mp (mem_filter.mp h).1,(large_support h).2⟩)
    (weight_pos x).le
  rw [sum_insert hn,card_empty,pow_zero,add_comm] at hh
  rw [le_sub_iff_add_le]
  refine hh.trans (exp_le_exp.mpr ?_)
  have hs := root_weight (grid N) L fun _ h =>
    ⟨(animals_mem.mp h).1, (animals_mem.mp h).2.1⟩
  rw [show (grid N).card = N^2 by simp [grid,sq], Nat.cast_pow] at hs
  calc
    _ ≤ ∑ C ∈ L, exp (-(beta x+1)*R) * activity^C.card :=
      sum_le_sum fun _ h => weight_tail hx (animals_mem.mp h).2.2
    _ ≤ exp (-(beta x+1)*R) * (N:ℝ)^2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (exp_pos _).le
    _ ≤ exp (-beta x*R) * (N:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_comm]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- A nonzero coefficient visits every distinct marked row or column. -/
theorem holes_support_axis {D P W : Finset Point} {b : Bool}
    (hw : W ∈ family D (truth (holesEvent P)))
    (hP : Set.InjOn (coord b) (↑P : Set Point)) :
    P.card ≤ W.card ∧ blanket touch W (fun C => ∃ p ∈ P, meets p C) := by
  have hmono : ∀ X Y, X ⊆ Y → holesEvent P X → holesEvent P Y := by
    intro X Y h h₀ p hp
    obtain ⟨C,hc,hh⟩ := h₀ p hp
    exact ⟨C,hc.trans h,hh⟩
  have hw' : holesEvent P W := by
    by_contra hn
    apply (mem_filter.mp hw).2
    apply sum_eq_zero
    intro T ht
    have ht' : ¬holesEvent P T := fun h => hn (hmono T W (mem_powerset.mp ht) h)
    simp [truth,ht']
  constructor
  · have hh : P.image (coord b) ⊆ W.image (coord b) := by
      intro r hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨C,hc,_,h⟩ := hw' p hp
      apply (show C.image (coord b) ⊆ W.image (coord b) from image_mono (coord b) hc)
      cases b
      · exact h.2
      · exact h.1
    rw [← card_image_of_injOn hP]
    exact (card_le_card hh).trans card_image_le
  · intro x hx
    obtain ⟨T,ht,ht',hn⟩ := essential hw hmono hx
    unfold holesEvent at hn
    push_neg at hn
    obtain ⟨p,hp,hp'⟩ := hn
    obtain ⟨C,hc,hi,hm⟩ := ht' p hp
    refine ⟨C,hc.trans ht,?_,hi,p,hp,hm⟩
    apply Classical.byContradiction
    intro hmiss
    exact hp' ⟨C,fun y hy => mem_erase.mpr ⟨fun e => hmiss (e ▸ hy),hc hy⟩,hi,hm⟩


theorem holes_estimate (hx : 1 ≤ x) (D P : Finset Point) {b : Bool}
    (hP : Set.InjOn (coord b) (↑P : Set Point)) :
    partitionZ D (truth (holesEvent P)) (weight x) ≤ exp (-beta x * P.card) := by
  classical
  let F := family D (truth (holesEvent P))
  let Q := fun C : Finset Point => ∃ p ∈ P, meets p C
  let L := animals D Q
  have hm : ∀ A B : Finset Point, A ⊆ B → Q A → Q B := by
    rintro A B h ⟨p,hp,ha,hb⟩
    exact ⟨p,hp,image_mono Prod.fst h ha,image_mono Prod.snd h hb⟩
  have hsum := family_mass D Q hm F (fun _ h =>
    ⟨mem_powerset.mp (mem_filter.mp h).1,(holes_support_axis h hP).2⟩) activity_pos.le
  have ht : (∑ C ∈ L, activity^C.card) ≤ (P.card:ℝ) := by
    refine (sum_cover L P (fun C => activity^C.card) (fun C p => meets p C)
      (fun _ _ => pow_nonneg activity_pos.le _) (fun _ h => (animals_mem.mp h).2.2)).trans ?_
    have h₁ (p : Point) : (∑ C ∈ L with meets p C, activity^C.card) ≤ 1 := by
      apply anchor_mass D p
      intro C hc
      obtain ⟨h,hc'⟩ := mem_filter.mp hc
      exact ⟨(animals_mem.mp h).1,(animals_mem.mp h).2.1,hc'⟩
    exact (sum_le_sum (fun p _ => h₁ p)).trans (by simp)
  calc
    _ ≤ ∑ W ∈ F, exp (-(beta x+1)*P.card) * activity^W.card :=
      sum_le_sum fun _ h => weight_tail hx (holes_support_axis h hP).1
    _ ≤ exp (-(beta x+1)*P.card) * exp (P.card : ℝ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.trans (exp_le_exp.mpr ht)) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end
end Paper.ShellTransfer
