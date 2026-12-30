import Paper.ReviewWholeSupport
import Paper.ReviewWholeWalk
import FinalLayer.Families

/-! # SM S3, counting connected shapes with possible overlaps of their coverage -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer
open Paper.CoarseGrid (natDist)
open Paper.CycleCircuit (blockGap separate)
open scoped Classical
noncomputable section

variable {D W C P L : Finset Point} {s R : ℕ}

/-- Any allowed nonempty family of distinct components has weight at
most the unrestricted distinct-family sum, bounded by the exponential. -/
theorem nonempty_families {X : Type*} [DecidableEq X] (S : Finset X)
    (w : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (F : Finset (Finset X)) (hf : ∀ A ∈ F, A.Nonempty ∧ A ⊆ S) :
    (∑ A ∈ F, ∏ x ∈ A, w x) ≤ exp (∑ x ∈ S, w x) - 1 := by
  have hs : insert ∅ F ⊆ S.powerset := by
    intro A hA
    rcases mem_insert.mp hA with rfl | h
    · exact mem_powerset.mpr (empty_subset _)
    exact mem_powerset.mpr (hf A h).2
  have hn : ∅ ∉ F := fun h => (hf _ h).1.ne_empty rfl
  rw [le_sub_iff_add_le,add_comm,← prod_empty (f := w),← sum_insert (f := fun A => ∏ x ∈ A, w x) hn]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun A h _ =>
    prod_nonneg (fun x hx => hw x (mem_powerset.mp h hx)))).trans ?_
  rw [← prod_one_add,exp_sum]
  exact prod_le_prod (fun x hx => add_nonneg zero_le_one (hw x hx))
    (fun x _ => by rw [add_comm]; exact add_one_le_exp _)

/-- Assigning a root in T is sufficient. The same shape may use several
roots, which can only increase the resulting upper bound. -/
theorem rooted_in (T : Finset Point) (F : Finset (Finset Point))
    (hf : ∀ C ∈ F, island touch C ∧ C.card = s ∧ ∃ x ∈ T, x ∈ C) :
    F.card ≤ T.card * 64^s := by
  let f := fun x => F.filter (fun C => x ∈ C)
  have he : F ⊆ T.biUnion f := by
    intro C hc
    obtain ⟨x,hx,hx'⟩ := (hf C hc).2.2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hc,hx'⟩⟩
  have hx (x : Point) : (f x).card ≤ 64^s := by
    have h := rooted (x := x) (s := s) (L := f x) (by
      intro C hc
      obtain ⟨h,hx⟩ := mem_filter.mp hc
      exact ⟨(hf _ h).1,hx,(hf _ h).2.1⟩)
    exact h.1.trans h.2
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun x _ => hx x)).trans_eq (by rw [sum_const,smul_eq_mul])

def squareAt (p : Point) (s : ℕ) : Finset Point :=
  Icc (p.1-s) (p.1+s) ×ˢ Icc (p.2-s) (p.2+s)

theorem squareAt_bound (p : Point) (s : ℕ) : (squareAt p s).card ≤ (2*s+1)^2 := by
  rw [squareAt,card_product,Nat.card_Icc,Nat.card_Icc,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem shapes_at (p : Point) (F : Finset (Finset Point))
    (hf : ∀ C ∈ F, island touch C ∧ C.card = s ∧ near p C) :
    F.card ≤ (2*s+1)^2 * 64^s := by
  refine (rooted_in (s := s) (squareAt p s) F ?_).trans
    (Nat.mul_le_mul_right _ (squareAt_bound _ _))
  intro C hc
  obtain ⟨hi,he,x,hx,hx'⟩ := hf C hc
  refine ⟨hi,he,x,?_,hx⟩
  unfold blockGap natDist at hx'
  simp only [squareAt,mem_product,mem_Icc]
  omega

def targets (P C : Finset Point) := P.filter fun p => near p C

def firstTarget (P C : Finset Point) : Point :=
  if h : (targets P C).Nonempty then
    Classical.choose (exists_min_image (targets P C) (fun p => Nat.pair p.1 p.2) h)
  else (0,0)

theorem firstTarget_spec (h : ∃ p ∈ P, near p C) :
    firstTarget P C ∈ P ∧ near (firstTarget P C) C ∧
      ∀ q ∈ P, near q C →
        Nat.pair (firstTarget P C).1 (firstTarget P C).2 ≤ Nat.pair q.1 q.2 := by
  obtain ⟨p,hp,hp'⟩ := h
  have hh : (targets P C).Nonempty := ⟨p,mem_filter.mpr ⟨hp,hp'⟩⟩
  have he := Classical.choose_spec (exists_min_image (targets P C) (fun p => Nat.pair p.1 p.2) hh)
  rw [firstTarget,dif_pos hh]
  exact ⟨(mem_filter.mp he.1).1,(mem_filter.mp he.1).2,
    fun q hq hq' => he.2 q (mem_filter.mpr ⟨hq,hq'⟩)⟩

/-- Reindex the finite connected-component sum by assigned point and size.
No injectivity of the assignment is required. -/
theorem assigned_shape_sum (D P : Finset Point) (z : ℝ) :
    let F := animals D (fun C => ∃ p ∈ P, near p C)
    let G := fun p n => (F.filter fun C => firstTarget P C = p).filter fun C => C.card-1 = n
    (∑ C ∈ F, z^C.card) =
      ∑ p ∈ P, ∑ n ∈ range D.card, ((G p n).card:ℝ) * z^(n+1) ∧
    ∀ p n, (G p n).card ≤ (2*(n+1)+1)^2 * 64^(n+1) := by
  intro F G
  have props (C : Finset Point) (hc : C ∈ F) :
      C ⊆ D ∧ island touch C ∧ ∃ p ∈ P, near p C := animals_mem.mp hc
  have he (p : Point) (n : ℕ) (C : Finset Point) (hc : C ∈ G p n) :
      island touch C ∧ C.card = n+1 ∧ near p C := by
    have hm : (C ∈ F ∧ firstTarget P C = p) ∧ C.card-1 = n := by
      simp only [G,mem_filter] at hc
      exact hc
    obtain ⟨⟨hC,hp⟩,hc'⟩ := hm
    obtain ⟨_,hi,h⟩ := props C hC
    have := card_pos.mpr hi.1
    exact ⟨hi,by omega,hp ▸ (firstTarget_spec h).2.1⟩
  refine ⟨?_,fun p n => shapes_at p (G p n) (he p n)⟩
  have hm : ∀ C ∈ F, firstTarget P C ∈ P := fun _ hc =>
    (firstTarget_spec (props _ hc).2.2).1
  rw [← sum_fiberwise_of_maps_to (g := firstTarget P) hm]
  refine sum_congr rfl fun p _ => ?_
  have hn : ∀ C ∈ F.filter (fun C => firstTarget P C = p), C.card-1 ∈ range D.card := by
    intro C hc
    obtain ⟨hD,hi,_⟩ := props _ (mem_filter.mp hc).1
    have := card_pos.mpr hi.1
    have := card_le_card hD
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun C => C.card-1) hn]
  refine sum_congr rfl fun n _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun C hc => congrArg (z ^ ·) (he p n C hc).2.1

end
end Paper.ReviewWhole
