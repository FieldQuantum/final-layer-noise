import Paper.ContourShapeLocal
import Mathlib.Data.Int.Interval

/-!
# Perimeter and exceptional-start budgets

Use the four original sides and the two enlarged endpoints of each
incidence as indices. Some indices represent no exposed edge. Counting
all of them suffices without choosing a decomposition into indentations.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Finset Paper.DepthGeometry Paper.ContourSplit
noncomputable section

variable {ℓ k : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {f : Face} {j t d : ℤ} {u x : Vertex}
  {X : Type} [DecidableEq X]

def four (A : Face → Finset X) :=
  (A ⟨true,false⟩ ∪ A ⟨true,true⟩) ∪ (A ⟨false,false⟩ ∪ A ⟨false,true⟩)

theorem mem_four {A : Face → Finset X} {w : X} (hw : w ∈ A f) : w ∈ four A := by
  obtain ⟨b,e⟩ := f
  cases b <;> cases e <;> simp only [four,mem_union] <;> tauto

theorem four_card (A : Face → Finset X) (m : Bool → ℕ)
    (h : ∀ f, (A f).card ≤ m (!f.normal)) :
    (four A).card ≤ 2*(m true + m false) := by
  have ht := (card_union_le _ _).trans (Nat.add_le_add (h ⟨true,false⟩) (h ⟨true,true⟩))
  have hf := (card_union_le _ _).trans (Nat.add_le_add (h ⟨false,false⟩) (h ⟨false,true⟩))
  refine ((card_union_le _ _).trans (Nat.add_le_add ht hf)).trans ?_
  simp only [Bool.not_true,Bool.not_false]
  omega

theorem mark_union_le (I : Finset Incidence) (a : Bool → ℕ) (A : Face × ℤ → Finset X)
    (m : ℕ) (h : ∀ p, (A p).card ≤ m) :
    ((marks I a).biUnion A).card ≤ 2*I.card*m := by
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => m) (fun p _ => h p)).trans ?_)
  simpa only [sum_const,smul_eq_mul] using Nat.mul_le_mul_right m (marks_card I a)

/-- The same bound will be used for perimeter edges and for directed starts. -/
def cover (V : Box) (I : Finset Incidence) (a : Bool → ℕ)
    (A : Face → ℤ → X) (B : Face → ℤ → ℤ → X) : Finset X :=
  four (fun f => (Ico (foot V (!f.normal)) (top V (!f.normal))).image (A f)) ∪
    (marks I a).biUnion (fun p =>
      (Icc 1 (depth a p.1.normal)).image (B p.1 p.2))

theorem cover_face (A : Face → ℤ → X) (B : Face → ℤ → ℤ → X)
    (ht : foot V (!f.normal) ≤ t ∧ t < top V (!f.normal)) :
    A f t ∈ cover V I a A B := by
  apply mem_union_left
  apply mem_four (f:=f)
  exact mem_image_of_mem _ (mem_Ico.mpr ht)

theorem cover_jump (A : Face → ℤ → X) (B : Face → ℤ → ℤ → X)
    (hj : Jump V I a f j) (hd : 1 ≤ d ∧ d ≤ depth a f.normal) :
    B f j d ∈ cover V I a A B :=
  mem_union_right _ (mem_biUnion.mpr ⟨(f,j),hj.mem,mem_image_of_mem _ (mem_Icc.mpr hd)⟩)

theorem Slice.cover_card (h : Slice ℓ V I a) (A : Face → ℤ → X) (B : Face → ℤ → ℤ → X) :
    (cover V I a A B).card ≤ 2*((V.axis true).card + (V.axis false).card) + I.card*ℓ := by
  refine (card_union_le _ _).trans (Nat.add_le_add
    (four_card _ (fun b => (V.axis b).card) ?_) ((mark_union_le I a _ (ℓ/2) ?_).trans ?_))
  · intro f
    refine card_image_le.trans ?_
    simp only [Int.card_Ico,Box.card_axis]
    unfold foot top
    omega
  · intro p
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    have := h.deep p.1.normal
    unfold depth
    omega
  · rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

open scoped Classical in
def starts (V : Box) (I : Finset Incidence) (a : Bool → ℕ) :=
  (cover V I a (faceRay V I a) (jumpRay V I a)).filter (Arm (active V I a))

theorem Slice.starts_card (h : Slice ℓ V I a) :
    (starts V I a).card ≤ 2*((V.axis true).card + (V.axis false).card) + I.card*ℓ := by
  classical
  exact (card_filter_le _ _).trans (h.cover_card _ _)

theorem Slice.mem_starts (h : Slice ℓ V I a) :
    (u,x) ∈ starts V I a ↔ Arm (active V I a) (u,x) := by
  classical
  refine ⟨fun hp => (mem_filter.mp hp).2, ?_⟩
  intro ha
  refine mem_filter.mpr ⟨?_,ha⟩
  rcases h.arm_cases ha with ⟨f,t,ht,he⟩ | ⟨f,j,d,hj,hl,hu,he⟩
  · rw [he]
    exact cover_face _ _ ⟨ht.bounds.1.le,ht.bounds.2⟩
  · rw [he]
    exact cover_jump _ _ hj ⟨hl,hu⟩

/-- At each translated corner there are at most `k` ordinary side
indices near the corner on each incident face. -/
def corners (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) (f : Face) :=
  let l := endpoint V I a f false
  let r := endpoint V I a f true
  (Icc (l+1) (l+k)).image (faceRay V I a f) ∪
    (Icc (r-k) (r-1)).image (faceRay V I a f)

/-- The padded count at a jump includes the central long-face index,
both adjacent `k`-ranges, and the two ends of the connector. -/
def nearJump (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) (p : Face × ℤ) :=
  let D := depth a p.1.normal
  (Icc (p.2-k) (p.2+k)).image (faceRay V I a p.1) ∪
    ((Icc 1 (k:ℤ)).image (jumpRay V I a p.1 p.2) ∪
     (Icc (D-k) D).image (jumpRay V I a p.1 p.2))

def exceptional (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) :=
  four (corners V I a k) ∪ (marks I a).biUnion (nearJump V I a k)

theorem corners_card (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) (f : Face) :
    (corners V I a k f).card ≤ 2*k := by
  rw [two_mul]
  refine (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)) <;>
    rw [Int.card_Icc] <;> omega

theorem nearJump_card (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ)
    (p : Face × ℤ) : (nearJump V I a k p).card ≤ 4*(1+k) := by
  refine (card_union_le _ _).trans
    (le_trans (b:=(2*k+1)+(k+(k+1))) (Nat.add_le_add (card_image_le.trans ?_)
      ((card_union_le _ _).trans
       (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)))) (by omega))
    <;> rw [Int.card_Icc] <;> omega

theorem exceptional_card (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ) :
    (exceptional V I a k).card ≤ 2*(4+4*I.card)*(1+k) := by
  refine (card_union_le _ _).trans ((Nat.add_le_add
    (four_card _ (fun _ => 2*k) (corners_card V I a k))
    (mark_union_le I a _ _ (nearJump_card V I a k))).trans ?_)
  simp only
  nlinarith

theorem clear_or_exceptional (ht : SideRange V I a f t) (k : ℕ) :
    Clear V I a f t k ∨ faceRay V I a f t ∈ exceptional V I a k := by
  by_cases hl : endpoint V I a f false + k < t
  · by_cases hr : t + k < endpoint V I a f true
    · by_cases hj : ∃ j, Jump V I a f j ∧ t-k ≤ j ∧ j ≤ t+k
      · obtain ⟨j,hj,hl',hr'⟩ := hj
        right
        apply mem_union_right
        refine mem_biUnion.mpr ⟨(f,j),hj.mem,mem_union_left _ ?_⟩
        apply mem_image_of_mem
        rw [mem_Icc]
        dsimp
        omega
      · exact Or.inl ⟨hl,hr,fun j h h' => hj ⟨j,h,h'⟩⟩
    · have := ht.2
      exact Or.inr (mem_union_left _ (mem_four (f:=f) (mem_union_right _
        (mem_image_of_mem _ (mem_Icc.mpr (by omega))))))
  · have := ht.1
    exact Or.inr (mem_union_left _ (mem_four (f:=f) (mem_union_left _
      (mem_image_of_mem _ (mem_Icc.mpr (by omega))))))

theorem deep_or_exceptional (hj : Jump V I a f j)
    (hd : 1 ≤ d ∧ d ≤ depth a f.normal) (k : ℕ) :
    ((k:ℤ) < d ∧ d + k < depth a f.normal) ∨
      jumpRay V I a f j d ∈ exceptional V I a k := by
  by_cases hc : (k:ℤ) < d ∧ d + k < depth a f.normal
  · exact Or.inl hc
  right
  apply mem_union_right
  refine mem_biUnion.mpr ⟨(f,j),hj.mem,mem_union_right _ ?_⟩
  by_cases hl : d ≤ k
  · exact mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hd.1,hl⟩))
  · apply mem_union_right
    apply mem_image_of_mem
    rw [mem_Icc]
    dsimp
    omega

theorem Slice.flat_or_exceptional (h : Slice ℓ V I a) (hk : k ≤ 56)
    (ha : Arm (active V I a) (u,x)) :
    Flat (active V I a) k u ∨ (u,x) ∈ exceptional V I a k := by
  rcases h.arm_cases ha with ⟨f,t,ht,he⟩ | ⟨f,j,d,hj,hl,hu,he⟩
  · rcases clear_or_exceptional ht k with hc | hb
    · exact Or.inl (Eq.mpr (congrArg (fun p => Flat (active V I a) k p.1) he) (h.face_flat hk hc))
    · exact Or.inr (he.symm ▸ hb)
  · rcases deep_or_exceptional hj ⟨hl,hu⟩ k with hc | hb
    · exact Or.inl (Eq.mpr (congrArg (fun p => Flat (active V I a) k p.1) he) (h.jump_flat hk hj hc))
    · exact Or.inr (he.symm ▸ hb)

end
end Paper.ContourShape
