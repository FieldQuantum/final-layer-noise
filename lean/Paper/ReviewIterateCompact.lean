import Paper.ReviewIterateLocal

/-!
# Exact compact row scan from one common physical network

The argument uses a common cone covering every query in a given row.
The column alphabet now has 2^χ entries, where χ bounds the number of
exposed binary legs. The width of the intermediate full-column sums is
irrelevant to the length of the running environment.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Compact

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.TensorChain
open Paper.CycleColumns
open Paper.FinitePrecision (joint)
open Paper.ReviewIterate.Row (last first past_iff write normalize)
noncomputable section

variable {σ : ℕ → Fin 4} {L d χ : ℕ}

/-- Local matching, support and common-cone correctness required of the
physical network. Only the output projectors depend on the record. -/
structure Valid (U : Gates σ L d) (w : ℕ) (r : Fin L) (ls : Exact.Physical L d) : Prop where
  matching : Ports.Matching ls
  near : Ports.Near ls
  support : Ports.Support ls w (r,last r)
  joint_eq : ∀ (T : Finset (Site L)) (x : Site L → Bool) (j : Fin L) (s : Bool),
    joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) x s =
      joint (bornProb (applyGateList (List.ofFn ls).flatten (ketZero (Site L))))
        (retainedWindow T w (r,j)) (r,j) x s

variable {U : Gates σ L d} {ls : Exact.Physical L d} (h : Ports.Fits ls χ)
  (T : Finset (Site L)) (w : ℕ) (r : Fin L) (x : Site L → Bool)

def test (j : Fin L) (s : Bool) (k : ℕ) : Sweep.Kernel (2^χ) ℂ :=
  Ports.reduce ls w (r,last r) h k
    (Exact.matrix ls Exact.actual (retainedWindow T w (r,j)) w (r,j) x s k)

private theorem labels_eq (j : Fin L) :
    Ports.code ls w (r,last r) h = Ports.code ls w (r,j) h := by
  funext k b
  cases k <;> rfl

private theorem test_eq (j : Fin L) (s : Bool) :
    test h T w r x j s = fun k => Ports.reduce ls w (r,j) h k
      (Exact.matrix ls Exact.actual (retainedWindow T w (r,j)) w (r,j) x s k) := by
  funext k
  unfold test Ports.reduce
  rw [labels_eq h w r j]

theorem test_joint (hv : Valid U w r ls) (j : Fin L) (s : Bool) :
    (transfer (2^χ) L (test h T w r x j s)).1 =
      (joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) x s : ℂ) := by
  rw [hv.joint_eq,test_eq]
  exact Ports.exact ls w (r,j) h hv.matching hv.near hv.support _ x s

theorem agree (y : Site L → Bool) (i j k : Fin L) (a b : Bool)
    (ha : ∀ z p, TensorCost.accept (retainedWindow T w (r,i)) (r,i) x a (z,k) p ↔
      TensorCost.accept (retainedWindow T w (r,j)) (r,j) y b (z,k) p) :
    test h T w r x i a k.val = test h T w r y j b k.val := by
  unfold test
  apply congrArg (Ports.reduce ls w (r,last r) h k.val)
  funext p q
  simp only [Exact.matrix,column,dif_pos k.isLt]
  refine congrArg (· * _) (prod_congr rfl fun z _ => ?_)
  simp only [Exact.boundary,TensorCost.wire,ha]
  rfl

theorem test_same (i j k : Fin L) (a b : Bool) (hi : k ≠ i) (hj : k ≠ j)
    (he : k < i ↔ k < j) : test h T w r x i a k.val = test h T w r x j b k.val := by
  apply agree
  intro z p
  have hmem : (z,k) ∈ retainedWindow T w (r,i) ↔ (z,k) ∈ retainedWindow T w (r,j) := by
    simp only [retainedWindow,mem_inter,windowOf,mem_filter,past_iff,he]
  simp [TensorCost.accept,hmem,hi,hj]

theorem test_congr (y : Site L → Bool) (i k : Fin L) (b : Bool)
    (he : ∀ t, (t,k) ∈ retainedWindow T w (r,i) → x (t,k) = y (t,k)) :
    test h T w r x i b k.val = test h T w r y i b k.val := by
  apply agree
  intro z p
  by_cases hz : (z,k) ∈ retainedWindow T w (r,i)
  · simp only [TensorCost.accept,he z hz]
  · simp [TensorCost.accept,hz]

theorem test_later (z : ℕ → Bool) (i k : Fin L) (hik : i ≤ k) (b : Bool) :
    test h T w r (write r x z) i b k.val = test h T w r x i b k.val := by
  apply test_congr
  intro t ht
  have hne : t ≠ r := by
    rintro rfl
    have hp := windowOf_subset_pastOf w (t,i) (mem_inter.mp ht).2
    simp [past_iff,not_lt.mpr hik] at hp
  simp [write,hne]

def columns (k : ℕ) : Sweep.Column (2^χ) ℂ :=
  ⟨test h T w r x (last r) false k,
    test h T w r x (first r) false k,
    fun b => test h T w r x (if hk : k < L then ⟨k,hk⟩ else r) b k⟩

def scan : List (Bool → ℂ) × ℕ :=
  Sweep.run (Sweep.one _ _) (Sweep.pin _ _) ((List.range L).map (columns h T w r x))

theorem scan_joint (hv : Valid U w r ls) (j : Fin L) :
    (scan h T w r x).1[j.val]? = some
      (fun s => (joint (born σ L d U) (retainedWindow T w (r,j)) (r,j) x s : ℂ)) := by
  simp_rw [← test_joint h T w r x hv j]
  refine Sweep.occurrence j.isLt (columns h T w r x) (test h T w r x j) ?_ ?_ ?_
  · intro b k hk
    let q : Fin L := ⟨k,by omega⟩
    have hq : q < j := hk
    have ht : j ≤ last r := show j.val ≤ L - 1 by omega
    exact test_same h T w r x (last r) j q false b (hq.trans_le ht).ne hq.ne
      (iff_of_true (hq.trans_le ht) hq)
  · intro b
    simp only [columns,dif_pos j.isLt]
  · intro b k hk hL
    let q : Fin L := ⟨k,hL⟩
    have hq : j < q := hk
    have ht : first r ≤ j := Nat.zero_le _
    exact test_same h T w r x (first r) j q false b (ht.trans_lt hq).ne' hq.ne'
      (iff_of_false (not_lt.mpr (ht.trans_lt hq).le) (not_lt.mpr hq.le))

theorem scan_cond (hv : Valid U w r ls) (j : Fin L) :
    ((scan h T w r x).1[j.val]?).map normalize =
      some (condBitOn (born σ L d U) (retainedWindow T w (r,j)) (r,j) x) := by
  rw [scan_joint h T w r x hv]
  simp only [Option.map]
  congr 1
  funext b
  rw [← exactTransition_eq U T w (r,j) x b]
  simp only [Row.normalize,exactTransition, fun s => (exactEvent_spec U T w (r,j) x s).1]

end
end Paper.ReviewIterate.Compact
