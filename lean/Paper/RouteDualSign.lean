import Paper.RouteDualSides

/-!
# SM 1366. One transverse intersection distinguishes the two sides

Put the endpoints a and b on the real axis. A purely imaginary square
root of the relative quotient forces the curve onto their segment. At
the single crossing the imaginary part of the square root is nonzero,
so the change of side forces its real part to change sign. A continuous
real function on a loop cannot do that with just one zero.
-/

set_option autoImplicit false
namespace Paper.RouteDual.Sides
open Filter Topology unitInterval
noncomputable section

variable {u v s : I} {w a b z : ℂ}

private theorem interval_sign {f : I → ℝ} (hf : Continuous f) (h : u ≤ v)
    (hn : ∀ t ∈ Set.Icc u v, f t ≠ 0) : 0 < f u * f v := by
  let F := Set.IccExtend (zero_le_one : (0:ℝ) ≤ 1) f
  have hF : Continuous F := hf.Icc_extend'
  have hval (t : I) : F t.val = f t := Set.IccExtend_val _ _ t
  have hn' (t : ℝ) (ht : t ∈ Set.Icc u.val v.val) : F t ≠ 0 := by
    let t' : I := ⟨t,u.2.1.trans ht.1,ht.2.trans v.2.2⟩
    exact (hval t').symm ▸ hn t' ⟨ht.1,ht.2⟩
  have hle : u.val ≤ v.val := h
  have h₁ := hn u (Set.left_mem_Icc.mpr h)
  have h₂ := hn v (Set.right_mem_Icc.mpr h)
  rcases lt_or_gt_of_ne h₁ with hu|hu <;> rcases lt_or_gt_of_ne h₂ with hv|hv
  · exact mul_pos_of_neg_of_neg hu hv
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hle hF.continuousOn
      (show (0:ℝ) ∈ Set.Icc (F u.val) (F v.val) by rw [hval,hval]; exact ⟨hu.le,hv.le⟩)
    exact (hn' t ht he).elim
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hle hF.continuousOn
      (show (0:ℝ) ∈ Set.Icc (F v.val) (F u.val) by rw [hval,hval]; exact ⟨hv.le,hu.le⟩)
    exact (hn' t ht he).elim
  · exact mul_pos hu hv

private theorem same_sign {a b c : ℝ} (h : 0 < a*b) (k : 0 < a*c) : 0 < b*c := by
  rcases mul_pos_iff.mp h with h|h <;> rcases mul_pos_iff.mp k with k|k
  · exact mul_pos h.2 k.2
  · exact (not_lt.mpr h.1.le k.1).elim
  · exact (not_lt.mpr k.1.le h.1).elim
  · exact mul_pos_of_neg_of_neg h.2 k.2

theorem loop_sign {f : I → ℝ} (hf : Continuous f) (hloop : f 0 = f 1)
    (hzero : ∀ t, f t = 0 → t = s) (hu : u < s) (hv : s < v) :
    0 < f u * f v := by
  have h₁ := interval_sign hf (show (0:I) ≤ u from u.2.1) (by
    intro t ht he
    exact (ht.2.trans_lt hu).ne (hzero t he))
  have h₂ := interval_sign hf (show v ≤ (1:I) from v.2.2) (by
    intro t ht he
    exact (hv.trans_le ht.1).ne (hzero t he).symm)
  rw [hloop] at h₁
  exact same_sign h₁ (by rwa [mul_comm])

theorem root_zero_segment (h : w^2 * (z-b) = z-a) (hh : w.re = 0) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, z = (1-(r:ℂ))*a + (r:ℂ)*b := by
  let d := w.im ^ 2
  have hd : 0 ≤ d := sq_nonneg _
  have hp : 0 < 1+d := by linarith
  have hsq : w^2 = -(d:ℂ) := by
    apply Complex.ext <;> simp [d,pow_two,hh]
  rw [hsq] at h
  have he : a = z - (-(d:ℂ))*(z-b) := by rw [h]; ring
  refine ⟨d/(1+d),⟨div_nonneg hd hp.le,(div_le_one hp).mpr (by linarith)⟩,?_⟩
  have hn : (1:ℂ) + d ≠ 0 := by exact_mod_cast hp.ne'
  rw [he]
  push_cast
  field_simp
  ring

theorem root_mid_im (h : w^2 * (z-b) = z-a) (hz : z = (a+b)/2)
    (hb : z ≠ b) : w.im ≠ 0 := by
  have hs : w^2 = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hb)
    rw [h,hz]
    ring
  intro he
  have hr := congrArg Complex.re hs
  simp only [pow_two,Complex.mul_re,he,Complex.neg_re,Complex.one_re] at hr
  nlinarith [sq_nonneg w.re]

private theorem quotient_im (ha : a.im = 0) (hb : b.im = 0)
    (h : w^2 * (z-b) = z-a) (hn : z ≠ b) :
    (a.re-b.re)*z.im = 2*w.re*w.im*Complex.normSq (z-b) := by
  have he := congrArg Complex.im ((eq_div_iff (sub_ne_zero.mpr hn)).mpr h)
  simp only [Complex.div_im,Complex.sub_re,Complex.sub_im,ha,hb,sub_zero,← sub_div,
    pow_two,Complex.mul_im] at he
  have he' := (eq_div_iff (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn)).ne').mp he
  linarith only [he']

private theorem quotient_sign {w' z' : ℂ} (ha : a.im = 0) (hb : b.im = 0)
    (h : w^2 * (z-b) = z-a) (h' : w'^2 * (z'-b) = z'-a)
    (hn : z ≠ b) (hn' : z' ≠ b) (hr : 0 < w.re*w'.re) (hi : 0 < w.im*w'.im)
    (hz : z.im*z'.im < 0) : False := by
  have hneg : ((a.re-b.re)*z.im)*((a.re-b.re)*z'.im) ≤ 0 := by
    rw [mul_mul_mul_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hz.le
  rw [quotient_im ha hb h hn,quotient_im ha hb h' hn'] at hneg
  have hp := mul_pos (mul_pos hr hi) (mul_pos
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn)) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn')))
  linarith only [hneg,hp]

private theorem two_near {f : I → ℝ} (hf : Continuous f)
    (hs : 0 < s.val) (hs' : s.val < 1) (h : f s ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u v : I, s.val-δ < u.val ∧ u < s ∧ s < v ∧ v.val < s.val+δ ∧ 0 < f u * f v := by
  have hc : Continuous (fun t => f s * f t) := continuous_const.mul hf
  have he : ∀ᶠ t in 𝓝 s, 0 < f s * f t :=
    hc.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr h))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨d,hd,hu⟩ := exists_between
    (lt_min (lt_min hδ hε) (lt_min hs (sub_pos.mpr hs')))
  obtain ⟨hδ',hε'⟩ := lt_min_iff.mp (lt_min_iff.mp hu).1
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp (lt_min_iff.mp hu).2
  let a : I := ⟨s.val-d,by linarith,by linarith⟩
  let b : I := ⟨s.val+d,by linarith,by linarith⟩
  have ha : dist a s < ε := by
    change dist (s.val-d) s.val < ε
    rw [Real.dist_eq,show s.val-d-s.val = -d by ring,abs_neg,abs_of_pos hd]
    exact hε'
  have hb : dist b s < ε := by
    change dist (s.val+d) s.val < ε
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]
    exact hε'
  exact ⟨a,b,by dsimp [a]; linarith,show s.val-d < s.val by linarith,
    show s.val < s.val+d by linarith,by dsimp [b]; linarith,same_sign (he ha) (he hb)⟩

/-- A single transverse crossing of the real segment forbids a
continuous closed square root of the relative quotient. -/
theorem incompatible {q : I → ℂ} (ha : a.im = 0) (hb : b.im = 0)
    (hn : ∀ t, q t ≠ b) (hs : 0 < s.val) (hs' : s.val < 1) (hm : q s = (a+b)/2)
    (hu : ∀ t, ∀ r ∈ Set.Icc (0 : ℝ) 1, q t = (1-(r:ℂ))*a + (r:ℂ)*b → t = s)
    (hc : ∃ δ : ℝ, 0 < δ ∧ ∀ u v : I, s.val-δ < u.val → u < s → s < v →
      v.val < s.val+δ → (q u).im * (q v).im < 0) : ¬Compatible q a b := by
  rintro ⟨g,hg,hloop,h⟩
  have h₀ : ∀ t, (g t).re = 0 → t = s := by
    intro t ht
    obtain ⟨r,hr,he⟩ := root_zero_segment (h t) ht
    exact hu t r hr he
  obtain ⟨δ,hδ,hcross⟩ := hc
  obtain ⟨u,v,h₁,h₂,h₃,h₄,hi⟩ :=
    two_near (Complex.continuous_im.comp hg) hs hs' (root_mid_im (h s) hm (hn s)) hδ
  have hr := loop_sign (Complex.continuous_re.comp hg) (congrArg Complex.re hloop) h₀ h₂ h₃
  exact quotient_sign ha hb (h u) (h v) (hn u) (hn v) hr hi (hcross u v h₁ h₂ h₃ h₄)

end
end Paper.RouteDual.Sides
