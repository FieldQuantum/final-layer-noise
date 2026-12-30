import Paper.ReviewIterateSweep
import Mathlib.Data.Finset.Max

/-!
# Replacing a transfer index by its exposed coordinates

Suppose column j sees the next column only through a projection onto
some coordinates. Sum over the current column word locally, fixing its
own exposed coordinates. This produces a transfer kernel acting on the
smaller vectors. The argument permits unused codes and proves that the
entries of the projected forward environment suffice at every cut.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Compress
open Paper.ReviewIterate.Sweep Paper.TensorChain Finset

variable {R : Type} [CommSemiring R] {D K : ℕ}

abbrev Projection (D K : ℕ) := ℕ → Fin D → Fin K

def fiber (f : Fin D → Fin K) (u : Fin K) := univ.filter fun a => f a = u

/-- Pick the first consistent word, with an arbitrary default on
unreachable codes. This local definition needs no choice operator. -/
def lift (hD : 0 < D) (f : Fin D → Fin K) (u : Fin K) : Fin D :=
  if h : (fiber f u).Nonempty then (fiber f u).min' h else ⟨0,hD⟩

theorem lift_apply (hD : 0 < D) (f : Fin D → Fin K) (a : Fin D) :
    f (lift hD f (f a)) = f a := by
  have h : (fiber f (f a)).Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [lift,dif_pos h]
  exact (mem_filter.mp (min'_mem _ h)).2

variable (hD : 0 < D) (P : Projection D K)

def pack (j : ℕ) (M : Kernel D R) : Kernel K R := fun u v =>
  ∑ a, if P j a = u then M a (lift hD (P (j+1)) v) else 0

def Factors (j : ℕ) (M : Kernel D R) :=
  ∀ a b b', P (j+1) b = P (j+1) b' → M a b = M a b'

theorem step_preserved {j : ℕ} (M : Kernel D R) (hf : Factors P j M)
    (x : Env D R) (y : Env K R) (hxy : ∀ a : Fin D, x[a.val] = y[(P j a).val])
    (b : Fin D) :
    (step x M)[b.val] = (step y (pack hD P j M))[(P (j+1) b).val] := by
  simp only [step,pack,Vector.getElem_ofFn, mul_sum,mul_ite,mul_zero]
  conv_rhs => rw [sum_comm]
  have ht (a : Fin D) := hf a _ b (lift_apply hD (P (j+1)) b)
  simp [ht,hxy]

def forward (M : ℕ → Kernel D R) (k : ℕ) : Env D R :=
  ((List.range k).map M).foldl step (one D R)

theorem forward_preserved (M : ℕ → Kernel D R) (hf : ∀ j, Factors P j (M j)) (k : ℕ)
    (a : Fin D) :
    (forward M k)[a.val] =
      (forward (fun j => pack hD P j (M j)) k)[(P k a).val] := by
  induction k generalizing a with
  | zero => simp [forward,one]
  | succ k ih =>
    simp only [forward,List.range_succ,List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    exact step_preserved hD P (M k) (hf k) _ _ ih a

private theorem take_pin (h : 0 < D) (v : Env D R) :
    pair v (pin D R) = v[0] := by
  rw [pair,sum_eq_single (⟨0,h⟩ : Fin D)]
  · simp [pin]
  · intro i _ hi
    have hn : i.val ≠ 0 := fun h' => hi (Fin.ext h')
    simp [pin,hn]
  · exact fun h' => (h' (mem_univ _)).elim

theorem transfer_preserved (hK : 0 < K) (L : ℕ) (M : ℕ → Kernel D R)
    (hf : ∀ j, Factors P j (M j)) (hp : P L ⟨0,hD⟩ = ⟨0,hK⟩) :
    (transfer K L (fun j => pack hD P j (M j))).1 = (transfer D L M).1 := by
  rw [← transfer_eq, ← transfer_eq,take_pin hK,take_pin hD]
  have he := forward_preserved hD P M hf L ⟨0,hD⟩
  simp only [hp] at he
  exact he.symm

end Paper.ReviewIterate.Compress
