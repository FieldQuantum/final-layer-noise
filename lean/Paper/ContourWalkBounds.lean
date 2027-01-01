import Paper.ContourWalkArc
import Paper.ContourPressureDefs

/-!
# Fixed-length counting estimates for the pressure calculation

These are estimates on finite sets of unoriented edge sets. The numerical
growth factor is used only for long loops, long arcs, and exceptional arcs.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk Finset

abbrev Family := Finset (Finset Edge)

def atLength (S : Family) (k : ℕ) : Family := S.filter fun C => C.card = k

variable {m : Fin 4} {S : Family} {k c A P J : ℕ}
    {V F : Finset Vertex} {E : Finset Dart} {f : Axis}

theorem mem_atLength {C : Finset Edge} : C ∈ atLength S k ↔ C ∈ S ∧ C.card = k :=
  mem_filter

theorem short_bound (hA : V.card ≤ A)
    (h : ∀ C ∈ S, ∃ l, Tour m V C l ∧ above c C.card (integral false l)) (k : ℕ) :
    ((atLength S k).card : ℝ) * k ≤ 2 * A * loopCount c k := by
  have hn : (atLength S k).card * k ≤ 2 * (shortLoops V c k).card := by
    apply codes_count (m := m) (f := frame m)
    intro C hC
    obtain ⟨hC,hk⟩ := mem_atLength.mp hC
    obtain ⟨l,hl,hs⟩ := h C hC
    exact hl.short_codes hk hs
  rw [shortLoops_card,← Nat.mul_assoc] at hn
  have hh := hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA))
  exact_mod_cast hh

theorem long_bound (hA : V.card ≤ A) (h : ∀ C ∈ S, ∃ l, Tour m V C l) (k : ℕ) :
    ((atLength S k).card : ℝ) * 2 * k ≤ 4 * A * (214/100 : ℝ)^k := by
  have hn : (atLength S k).card * (2*k) ≤ 1 * (longLoops m V k).card := by
    apply codes_count (m := m) (f := frame m)
    intro C hC
    obtain ⟨hC,hk⟩ := mem_atLength.mp hC
    obtain ⟨l,hl⟩ := h C hC
    rw [one_mul]
    exact hl.long_codes hk
  rw [one_mul,← Nat.mul_assoc] at hn
  refine le_trans ?_ ((longLoops_card m V k).trans ?_)
  · exact_mod_cast hn
  · gcongr

theorem flat_bound (hP : F.card ≤ P) (h : ∀ C ∈ S, Flat m f F c C) (k : ℕ) :
    ((atLength S k).card : ℝ) ≤ P * maxArcCount c k := by
  have hn : (atLength S k).card * 1 ≤ 1 * (ordinary m f F c k).card := by
    apply codes_count (m := m) (f := f)
    intro C hC
    obtain ⟨hC,hk⟩ := mem_atLength.mp hC
    obtain ⟨p,q,e,d,l,ha,hp,hy,hx,hs⟩ := h C hC
    rw [one_mul]
    exact ha.short_codes hk hp hy hx hs
  rw [one_mul,mul_one] at hn
  have hh := hn.trans ((ordinary_card m f F c k).trans (Nat.mul_le_mul_right _ hP))
  exact_mod_cast hh

theorem both_bound (h : ∀ C ∈ atLength S k, Both m E C) :
    ((atLength S k).card : ℝ) * 2 ≤ E.card * (214/100 : ℝ)^k := by
  have hn : (atLength S k).card * 2 ≤ 1 * (fromEdges m E k).card := by
    apply codes_count (m := m) (f := frame m)
    intro C hC
    obtain ⟨p,q,e,d,l,ha,he,hd⟩ := h C hC
    rw [one_mul]
    exact ha.both_codes (mem_atLength.mp hC).2 he hd
  rw [one_mul] at hn
  exact le_trans (by exact_mod_cast hn) (fromEdges_card m E k)

theorem arc_bound (hP : E.card ≤ P) (h : ∀ C ∈ S, Both m E C) (k : ℕ) :
    ((atLength S k).card : ℝ) * 2 ≤ P * (214/100 : ℝ)^k := by
  refine (both_bound (m := m) (E := E) (fun C hC => h C (mem_atLength.mp hC).1)).trans ?_
  gcongr

theorem exceptional_bound {B : ℕ → Finset Dart} (hJ : ∀ k, (B k).card ≤ 2*J*(1+k))
    (h : ∀ C ∈ S, Both m (B C.card) C) (k : ℕ) :
    ((atLength S k).card : ℝ) ≤ J * (1 + (k : ℝ)) * (214/100 : ℝ)^k := by
  have hh : ∀ C ∈ atLength S k, Both m (B k) C := by
    intro C hC
    obtain ⟨hC,hk⟩ := mem_atLength.mp hC
    rw [← hk]
    exact h C hC
  have hu : ((B k).card : ℝ) ≤ 2 * J * (1 + (k : ℝ)) := by exact_mod_cast hJ k
  have hb := (both_bound hh).trans
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (214/100 : ℝ)^k))
  linarith only [hb]

end Paper.ContourWalk
