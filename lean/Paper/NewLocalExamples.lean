import Paper.ReviewSlidePaths
import Paper.ReviewSlideCharge
import Paper.ShellCutCoefficient

/-!
# The cut, path, swap and disagreement examples in SM S3

Two disjoint four-edge chains model the two tracked paths. Their
neighborhoods stay separated. Only the specified paths are evaluated
in the full nonnegative coefficient sums. The cut and corner tests
use the geometric predicates of the general proof.
-/
set_option autoImplicit false
namespace Paper.NewLocal.Example
open Finset FinalLayer Paper.ReviewSlide.Paths
noncomputable section

abbrev Wire := Bool × Fin 5

def matching (t : ℕ) : Matching Wire :=
  let t : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  {((false, t), (false, t+1)), ((true, t), (true, t+1))}

def word (both : Bool) (t : Fin 5) (a : PLabel) : Word Wire :=
  fun x => if (x.1 = false ∨ both = true) ∧ x.2 = t then a else 0

/-- The routes are stored in reverse chronological order. -/
def route (both : Bool) : Route Wire 4 :=
  ![word both 3 1, word both 2 2, word both 1 1, word both 0 3]

theorem valid_route (both : Bool) :
    valid matching 4 (route both) (word both 4 3) := by
  cases both <;> simp only [valid,allowed,idleWire,matching,forall_mem_insert,
    mem_singleton,forall_eq,Prod.forall] <;> repeat' first | apply And.intro | decide

theorem count_route (both : Bool) :
    count matching 4 (route both) = if both then 8 else 4 := by
  cases both <;> decide

def starts : Finset Wire := {(false,0), (true,0)}

theorem start_route (both : Bool) :
    start 4 (route both) (word both 4 3) = word both 0 3 := by rfl

theorem tracked_support (both : Bool) (t : Fin 5) :
    wordSupport (word both t 3) =
      if both then {(false,t), (true,t)} else {(false,t)} := by
  ext ⟨b,j⟩
  cases both <;> cases b <;> simp [wordSupport,word]

theorem cone_row (b : Bool) (t : ℕ) (x : Wire)
    (hx : x ∈ cone matching {(b,0)} t) : x.1 = b := by
  induction t generalizing x with
  | zero =>
    have he : x = (b,0) := hx
    exact congrArg Prod.fst he
  | succ t ih =>
    obtain ⟨y,hy,hxy⟩ := hx
    have he := ih y hy
    rcases hxy with rfl|hp|hp
    · exact he
    · simp only [matching,mem_insert,mem_singleton,Prod.mk.injEq] at hp
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact he
    · simp only [matching,mem_insert,mem_singleton,Prod.mk.injEq] at hp
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact he

theorem disjoint_cones (t : ℕ) :
    Disjoint (cone matching {(false,0)} t) (cone matching {(true,0)} t) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact Bool.false_ne_true ((cone_row _ _ x hx).symm.trans (cone_row _ _ x hy))

theorem term_bound {V : Type} [DecidableEq V] [Fintype V] (E : ℕ → Matching V)
    (A : Finset (Finset V)) (q : Word V) (p : Route V 4)
    (hv : valid E 4 p q) (h : wordSupport (start 4 p q) ∈ A)
    (hz : ∀ x, start 4 p q x = 0 ∨ start 4 p q x = 3) :
    p ∈ paths E (zWords A) 4 q ∧
    (1/15:ℝ)^count E 4 p ≤ evolve E (initial (zWords A)) 4 q := by
  classical
  have ha : p ∈ paths E (zWords A) 4 q := by
    rw [paths,mem_filter,and_iff_right (mem_univ _)]
    refine ⟨hv,?_⟩
    rw [zWords,mem_filter,and_iff_right (mem_univ _)]
    exact ⟨h,hz⟩
  rw [unit_path_sum]
  exact ⟨ha,single_le_sum (f := fun w => (1/15:ℝ)^count E 4 w) (fun _ _ => by positivity) ha⟩

/-- A single displayed summand and the whole sum with its remaining
nonnegative terms. The two starting sets correspond to requiring both
cells and allowing any subset, respectively. -/
theorem contribution (both : Bool) :
    let A := if both then ({starts} : Finset (Finset Wire)) else starts.powerset
    let q := word both 4 3
    let p := route both
    p ∈ paths matching (zWords A) 4 q ∧
    (1/15:ℝ)^count matching 4 p ≤ evolve matching (initial (zWords A)) 4 q := by
  intro A q p
  have hs : wordSupport (start 4 p q) ∈ A := by
    unfold p q
    rw [start_route,tracked_support]
    cases both <;> simp [A,starts]
  have hz : ∀ x, start 4 p q x = 0 ∨ start 4 p q x = 3 := by
    intro x
    unfold p q
    rw [start_route,word]
    split <;> simp
  exact term_bound matching A q p (valid_route both) hs hz

theorem route_weight (both : Bool) :
    (1/15:ℝ)^count matching 4 (route both) =
      (if both then 1/(15:ℝ)^8 else 1/(15:ℝ)^4) := by
  rw [count_route]
  cases both <;> norm_num

/-- The relaxed one-chain endpoint misses the second required cone.
Its coefficient in the restricted evolution vanishes. -/
theorem restricted_zero :
    evolve matching (initial (zWords {starts})) 4 (word false 4 3) = 0 := by
  have h : ∀ p, 0 < initial (zWords {starts}) p → ∃ x ∈ ({(true,0)} : Set Wire), p x ≠ 0 := by
    intro p hp
    have hs : p ∈ zWords {starts} := by
      by_contra hn
      simp [initial,hn] at hp
    have hw : wordSupport p = starts := mem_singleton.mp (mem_filter.mp hs).2.1
    have hx : (true,0) ∈ wordSupport p := by rw [hw]; simp [starts]
    exact ⟨_,rfl,(mem_filter.mp hx).2⟩
  refine le_antisymm (le_of_not_gt ?_)
    (evolve_nonneg _ (fun _ => by unfold initial; split <;> norm_num) _ _)
  intro hp
  obtain ⟨x,hx,hn⟩ := trace_support matching _ h 4 _ hp
  simp [word, cone_row _ _ _ hx] at hn

/-- A witness for each of the four individual swap coefficients. -/
def setA : Finset Wire := {(false,0), (true,0), (false,4), (true,4)}
def setB : Finset Wire := {(false,0), (true,0), (false,3), (true,4)}
def setC : Finset Wire := {(false,0), (false,4)}

def meets (H : Finset Wire) := ∀ b : Bool, ∃ x ∈ cone matching {(b,0)} 4, x ∈ H

theorem swap_sets :
    setA.card = 4 ∧ setB.card = 4 ∧ setC.card = 2 ∧
    meets setA ∧ meets setB ∧ ¬meets setC := by
  have h (b : Bool) (t : ℕ) : (b,0) ∈ cone matching {(b,0)} t := by
    induction t with
    | zero => exact rfl
    | succ t ih => exact ⟨_,ih,Or.inl rfl⟩
  refine ⟨by decide,by decide,by decide,fun b => ⟨_,h b 4,?_⟩,fun b => ⟨_,h b 4,?_⟩,?_⟩
  · cases b <;> decide
  · cases b <;> decide
  intro hm
  obtain ⟨x,hx,hc⟩ := hm true
  have he := cone_row _ _ _ hx
  simp only [setC,mem_insert,mem_singleton] at hc
  rcases hc with rfl | rfl <;> contradiction

theorem swap_values (w : Finset Wire → ℝ) :
    let P := word true 4 3
    let Q := word false 4 3
    swapCoeff setA P = 1/16 ∧ swapCoeff setB P = 0 ∧
    swapCoeff setC P = 0 ∧ swapCoeff setC Q = 1/4 ∧
    w setC * swapCoeff setC Q = w setC / 4 := by
  dsimp only
  have ha : ({(false,4),(true,4)} : Finset Wire) ⊆ setA := by decide
  have hb : ¬ ({(false,4),(true,4)} : Finset Wire) ⊆ setB := by decide
  have hc : ¬ ({(false,4),(true,4)} : Finset Wire) ⊆ setC := by decide
  have hq : ({(false,4)} : Finset Wire) ⊆ setC := by decide
  simp only [ShellCut.coeff_indicator,tracked_support,Bool.false_eq_true,if_true,if_false,
    if_pos ha,if_neg hb,if_neg hc,if_pos hq,swap_sets.1,swap_sets.2.2.1]
  norm_num
  ring

open Paper.LocalGeometry Paper.Circuit Paper.SwapScheduleConcrete

/-- SM 561. The rectangle starts at physical column zero. Only the
occupied cell in its last column has an exterior grid neighbor. -/
theorem cut_layout {M : ℕ} (hM : 6 ≤ M) :
    let V : Labels := Icc 1 4 ×ˢ Icc 0 4
    let R : Labels := {(2,0),(3,2),(2,4)}
    R ⊆ V ∧ R.card = 3 ∧ R ∩ CoarseGrid.artificialCells M V = {(2,4)} ∧
    (R ∩ CoarseGrid.artificialCells M V).card = 1 := by
  classical
  intro V R
  have he : R ∩ CoarseGrid.artificialCells M V = {(2,4)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hr,hb⟩ := mem_inter.mp hp
      obtain ⟨_,w,hw,hs⟩ := mem_filter.mp hb
      have hn := (mem_sdiff.mp hw).2
      simp only [V,mem_product,mem_Icc] at hn
      have hd := (FixedInterfaces.strictSide_iff p w).mp hs
      simp only [R,mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> simp only [mem_singleton] at * <;> omega
    intro hp
    rw [mem_singleton.mp hp]
    refine mem_inter.mpr ⟨by unfold R; decide,mem_filter.mpr ⟨by unfold V; decide,(2,5),
      mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩,by unfold V; decide⟩,?_⟩⟩
    exact (FixedInterfaces.strictSide_iff _ _).mpr (by decide)
  exact ⟨by unfold R V; decide,by unfold R; decide,he,by rw [he,card_singleton]⟩

/-- SM 562. The two orange pairs are exactly at the excluded
threshold on their nearer endpoint. The two green pairs clear it. -/
theorem staircase :
    let keep := fun (t : ℕ) (x y : Fin 6) =>
      farFrom ({(0,0)} : Finset (Site 6)) (4-t) (x,0) ∧
      farFrom ({(0,0)} : Finset (Site 6)) (4-t) (y,0)
    ¬keep 1 3 4 ∧ keep 2 3 4 ∧ ¬keep 3 1 2 ∧ keep 4 1 2 := by
  dsimp only
  simp only [farFrom,mem_singleton,forall_eq]
  decide

/-- SM 813. Each addition contributes two terms of coefficient 2/3. -/
theorem one_addition (x : Point) (f : TestFn) (S : Labels) :
    newSite x f S = 2/3*f S + 2/3*f (insert x S) ∧ newSite x (fun _ => 1) S = 4/3 := by
  unfold newSite
  constructor <;> ring

/-- SM 814. In the history 010 → 000 → 000 both initial
disagreements charge the first gate. The second gate costs nothing. -/
theorem two_charges :
    let xy : Edge := ((0,0),(1,0))
    let yz : Edge := ((1,0),(2,0))
    let E := ({xy,yz} : Finset Edge)
    let e := fun t : ℕ => if t = 0 then xy else yz
    let S := fun t : ℕ => if t = 0 then ({(1,0)} : Labels) else ∅
    badEdges E (S 0) = E ∧ badEdges E (S 1) = ∅ ∧ active 2 e S = {0} ∧
    ReviewSlide.alters S xy 0 ∧ ReviewSlide.alters S yz 0 ∧
    labelWeightPts xy (S 0) (S 1) = 2/5 ∧ labelWeightPts yz (S 1) (S 2) = 1 := by
  intro xy yz E e S
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +revert
  · decide +revert
  · decide +revert
  · unfold ReviewSlide.alters
    decide +revert
  · unfold ReviewSlide.alters
    decide +revert
  · have hp : (0:Point) ≠ (1,0) := by decide
    have he : ({(1,0)} : Labels).erase 0 = {(1,0)} := by decide
    simp [labelWeightPts,gateStep,S,xy,white,black,hp,he]
  simp [labelWeightPts,gateStep,S,yz]

/-- SM 962. At a physical corner each axis has exactly six sites. -/
theorem corner {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (b : Bool) :
    ((clippedWitnessBox 0 m 0 n 5 (0,0)).image (coord b)).card = 6 := by
  have he : (clippedWitnessBox 0 m 0 n 5 (0,0)).image (coord b) = Icc 0 5 := by
    ext j
    rw [mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simp [clippedWitnessBox,min_eq_right hm,min_eq_right hn] at hx
      cases b <;> simp [coord,hx.1,hx.2]
    intro hj
    exact ⟨(j,j),by simp [clippedWitnessBox,min_eq_right hm,min_eq_right hn,hj],
      by simp [coord]⟩
  rw [he]
  decide

end
end Paper.NewLocal.Example
