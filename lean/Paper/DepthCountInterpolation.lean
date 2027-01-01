import Paper.DepthCountMoments
import Paper.DepthCountExtract

/-!
# From the probe data to the actual loop counts

Padding a length 2 n walk by the monomial (a b)^(52-n) preserves its
tangential displacement and makes every term homogeneous of degree 104.
Projection and summation can therefore be exchanged for all six phases.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Kernel Kernel.Cert Pack Finset

theorem linear_congr {f g : Probe → ℕ} (h : ∀ s ∈ probes, f s = g s) :
    linear f = linear g := by
  unfold linear
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [h s hs]

private theorem linear_sum {ι : Type*} (S : Finset ι) (f : ι → Probe → ℕ) :
    linear (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, linear (f i) := by
  unfold linear
  induction probes with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_sum,mul_sum,sum_add_distrib] at ih ⊢
    rw [ih]

private theorem linear_mul (k : ℕ) (f : Probe → ℕ) :
    linear (fun s => k * f s) = k * linear f := by
  unfold linear
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [Nat.cast_mul]
  ring

theorem project_mono {n c : ℕ} (hn : n ≤ 52) {w : Path} (hw : w ∈ candidates c n) :
    linear (fun s => (s.a*s.b)^(52-n)*mono s.a s.b w) =
      if x w = 0 then (denominator:ℤ) else 0 := by
  obtain ⟨hw,_⟩ := mem_filter.mp hw
  obtain ⟨hw,hy⟩ := mem_filter.mp hw
  have hl := length_path (List.mem_toFinset.mp hw)
  have hi := index_le w
  have hx := index_eq w
  have he : 52-n+index w = 52 ↔ x w = 0 := by omega
  have h : linear (fun s => (s.a*s.b)^(52-n)*mono s.a s.b w) =
      linear (term (52-n+index w)) := by
    apply linear_congr
    intro s _
    rw [mono,mul_pow,mul_mul_mul_comm,← pow_add,← pow_add,term,
      show 52-n+(w.length-index w) = 104-(52-n+index w) by omega]
  rw [h,moment _ (by omega)]
  simp only [he]

theorem project_count (n c : ℕ) (hn : n ≤ 52) :
    linear (fun s => (s.a*s.b)^(52-n)*loopAt s.a s.b n c) =
      (denominator:ℤ) * loopCount c (2*n) := by
  have hx : loopSet c (2*n) = (candidates c n).filter (fun w => x w = 0) := by
    ext w
    simp [candidates,axis]
    tauto
  have he : linear (fun s => (s.a*s.b)^(52-n)*loopAt s.a s.b n c) =
      linear (fun s => ∑ w ∈ candidates c n, (s.a*s.b)^(52-n)*mono s.a s.b w) := by
    apply linear_congr
    intro s hs
    obtain ⟨ha,ha',_,hb,_⟩ := probes_correct s hs
    rw [loopAt_eq ha ha' hb n c hn,Finset.mul_sum]
  rw [he,linear_sum (candidates c n)
    (fun w s => (s.a*s.b)^(52-n)*mono s.a s.b w)]
  calc
    _ = ∑ w ∈ candidates c n, if x w = 0 then (denominator:ℤ) else 0 :=
      Finset.sum_congr rfl fun _ hw => project_mono hn hw
    _ = _ := by
      rw [← Finset.sum_filter,← hx,Finset.sum_const,nsmul_eq_mul,loopCount,mul_comm]

private theorem probe_value {c : ℕ} (hc : Scheduled c) (s : Probe) (hs : s ∈ probes) :
    s.value c = weighted s.a s.b c := by
  obtain ⟨_,_,_,_,_,h1,h2,h3,h4,h5,h6⟩ := probes_correct s hs
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Probe.value,h1,h2,h3,h4,h5,h6]

theorem weighted_sum (c : ℕ) (hc : Scheduled c) :
    ∑ i ∈ range 52, coeff c (i+1) * loopCount c (2*(i+1)) = aggregate c := by
  have he := value_eval c hc
  rw [linear_congr (g := fun s => weighted s.a s.b c) (probe_value hc)] at he
  unfold weighted at he
  simp_rw [accum_eq,mul_assoc (coeff _ _)] at he
  rw [linear_sum (range 52) (fun i s => coeff c (i+1) *
    ((s.a*s.b)^(52-(i+1))*loopAt s.a s.b (i+1) c))] at he
  have hi : (denominator:ℤ) * ↑(∑ i ∈ range 52, coeff c (i+1) * loopCount c (2*(i+1))) =
      (denominator:ℤ)*aggregate c := by
    rw [← he,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [linear_mul,project_count _ _ (by have := mem_range.mp hi; omega),Nat.cast_mul]
    ring
  exact Nat.cast_injective (R := ℤ)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr denominator_pos.ne') hi)

theorem short_sum : (∑ i ∈ range 10, loopCount 867 (2*(i+1))) = 0 := by
  have he := small_eval
  rw [linear_congr (g := fun s => early s.a s.b)
    (fun s hs => (probes_correct s hs).2.2.2.2.1.symm)] at he
  unfold early at he
  simp_rw [accum_eq] at he
  rw [linear_sum (range 10) (fun i s => (s.a*s.b)^(52-(i+1))*loopAt s.a s.b (i+1) 867)] at he
  have hi : (denominator:ℤ) * ↑(∑ i ∈ range 10, loopCount 867 (2*(i+1))) = 0 := by
    rw [← he,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (project_count _ _ (by have := mem_range.mp hi; omega)).symm
  exact Nat.cast_eq_zero.mp
    ((mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr denominator_pos.ne'))

theorem loopCount_short {c : ℕ} (hc : Scheduled c) {m : ℕ} (hm : m < 22) :
    loopCount c m = 0 := by
  have he : loopSet c m ⊆ loopSet 867 m := by
    intro w hw
    obtain ⟨hw,hx,hy,ha⟩ := mem_loopSet.mp hw
    have hu : cut 867 m ≤ cut c m :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (code_ge hc)))
    exact mem_loopSet.mpr ⟨hw,hx,hy,by omega⟩
  have hx : loopCount 867 m = 0 := by
    by_cases ht : ∃ i ∈ range 10, m = 2*(i+1)
    · obtain ⟨i,hi,rfl⟩ := ht
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp short_sum i hi
    unfold loopCount
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem]
    intro w hw
    obtain ⟨hw,hx,hy,ha⟩ := mem_loopSet.mp hw
    have hp := x_parity hw
    by_cases h₀ : m = 0
    · subst m
      simp [paths] at hw
      simp [hw,area] at ha
      omega
    exact ht ⟨m/2-1,mem_range.mpr (by omega),by omega⟩
  exact Nat.eq_zero_of_le_zero ((Finset.card_le_card he).trans_eq hx)

end Paper.DepthCount.Walk
