import Paper.ShellCutPaths
import Paper.LocalEstimateConcrete

/-!
# Transfer of a restricted swap sum to physical lattice labels
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.SwapScheduleConcrete Paper.LocalEstimateConcrete
open scoped Classical
noncomputable section

variable {W : Type} [DecidableEq W] [Fintype W] {d r : ℕ}

def localList (tag : W → Fin r) (φ : W → Point)
    (e : ℕ → W × W) (t : ℕ) (i : Fin r) : List Edge :=
  (List.range t).filterMap fun j =>
    if tag (e j).1 = i then some (φ (e j).1, φ (e j).2) else none

def imagePart (tag : W → Fin r) (φ : W → Point) (S : Finset W)
    (i : Fin r) : Labels := (S.filter fun x => tag x = i).image φ

omit [DecidableEq W] in
theorem localList_inside (tag : W → Fin r) (φ : W → Point)
    (e : ℕ → W × W) (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (i : Fin r) (g : Edge) (hg : g ∈ localList tag φ e t i) :
    g.1 ∈ imagePart tag φ univ i ∧ g.2 ∈ imagePart tag φ univ i := by
  obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hg
  split_ifs at he with hi
  · cases Option.some.inj he
    exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩),
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(inside j (List.mem_range.mp hj)).symm.trans hi⟩)⟩

theorem local_mass_bound (tag : W → Fin r) (φ : W → Point)
    (hφ : Function.Injective φ) (U : Finset W)
    (e : ℕ → W × W) (t : ℕ) (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
    (J : Fin r → Labels) (allow : Fin r → Labels → Prop) (i : Fin r)
    (V A : Labels) (es : List Edge)
    (hV : imagePart tag φ univ i ⊆ V) (hA : imagePart tag φ U i = A \ J i)
    (hes : localList tag φ e t i = es) :
    (∑ H ∈ pieces d tag φ J allow i, localWeight tag U e t i H) ≤
    mass d V A (J i) es (allow i) := by
  subst es
  let B := imagePart tag φ univ i
  have hU : A \ J i ⊆ B := by
    rw [← hA]
    exact image_subset_image (filter_subset_filter _ (subset_univ _))
  let f : Piece tag i → Labels := fun H => H.val.image φ
  have hinj : Function.Injective f := by
    intro H H' heq
    apply Subtype.ext
    ext x
    have h : φ x ∈ f H ↔ φ x ∈ f H' := by rw [heq]
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_image.mp (h.mp (mem_image_of_mem _ hx))
      exact hφ hyx ▸ hy
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_image.mp (h.mpr (mem_image_of_mem _ hx))
      exact hφ hyx ▸ hy
  have hsub : (pieces d tag φ J allow i).image f ⊆
      V.powerset.filter (Good d (J i) (allow i)) := by
    intro S hS
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨mem_powerset.mpr
      ((image_subset_image (mem_powerset.mp H.2)).trans hV),(mem_filter.mp hH).2⟩
  let w := flowList V (localList tag φ e t i) (seedPts V (A \ J i))
  have heq (H : Piece tag i) : localWeight tag U e t i H = w (f H) := by
    rw [localWeight_eq_flowList tag U e t inside i φ (fun _ _ _ _ => @hφ _ _)]
    change flowList B (localList tag φ e t i) (seedPts B (imagePart tag φ U i)) (f H) = _
    rw [hA, flowList_subset_eq hU hV _ (localList_inside tag φ e t inside i)]
  calc
    _ = ∑ H ∈ (pieces d tag φ J allow i).image f, w H := by
      rw [sum_image hinj.injOn]
      exact sum_congr rfl (fun H _ => heq H)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun H hH _ =>
      flowList_nonneg _ (fun S _ => seedPts_nonneg _ _ S) H (mem_filter.mp hH).1

end
end Paper.ShellCut
