import Paper.AllToAllEnsemble

/-! # The local second-moment update for a fixed matching

A test supported on a single matching edge is unaffected by all the other
gates in that layer. This holds for an arbitrary table of input moments.
-/
set_option autoImplicit false
namespace Paper.ShallowMoment
open Finset FinalLayer Paper.AllToAll
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V]

def marked (i : V) (a : PLabel) : Word V := fun j => if j = i then a else 0

omit [Fintype V] in
theorem marked_supported {i : V} {e : V × V} (ht : touches e i) (a : PLabel) :
    ∀ j, ¬ touches e j → marked i a j = 0 := by
  intro j hj
  exact if_neg (fun h : j = i => hj (h.symm ▸ ht))

omit [Fintype V] in
theorem marked_active {i : V} {e : V × V} (ht : touches e i) {a : PLabel} (ha : a ≠ 0) :
    readPair (marked i a) e ≠ (0,0) := by
  rcases ht with rfl | rfl <;> simp [readPair,marked,ha]

theorem run_nonneg (es : List (V × V)) {f : Word V → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∀ p, 0 ≤ pauliRun es f p := by
  induction es generalizing f with
  | nil => exact hf
  | cons e es ih =>
    exact ih (f := pauliUpdate f e) (fun _ =>
      sum_nonneg fun q _ => mul_nonneg (layer_positive _ _ _) (hf q))

theorem run_idle (es : List (V × V)) (f : Word V → ℝ) (p : Word V)
    (hp : ∀ e ∈ es, e.1 ≠ e.2 ∧ readPair p e = (0,0)) :
    pauliRun es f p = f p := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,hr⟩ := hp e List.mem_cons_self
    have hw : writePair p e 0 = p := by
      change writePair p e (0,0) = p
      rw [← hr]
      exact write_read p p e (by simp)
    change pauliRun es (pauliUpdate f e) p = _
    rw [ih _ (fun k hk => hp k (List.mem_cons_of_mem _ hk)),pauliUpdate_local _ he,hr]
    simp [pairKernel,ite_mul,hw]

/-- The same edge is used for all nonzero labels on either endpoint.
The moment table f can depend on any fixed earlier matching schedule. -/
theorem matching_local (M : Layer V) {e : V × V} (he : e ∈ M.val) (f : Word V → ℝ)
    (p : Word V) (hs : ∀ j, ¬ touches e j → p j = 0) :
    pauliRun M.val.toList f p = pauliUpdate f e p := by
  have hm := layer_perfect M
  obtain ⟨xs,ys,hxy⟩ := List.append_of_mem (mem_toList.mpr he)
  have hn := nodup_toList M.val
  rw [hxy] at hn
  obtain ⟨_,hy,hd⟩ := List.nodup_append.mp hn
  have hx : e ∉ xs := fun h => hd h List.mem_cons_self
  have hy' := (List.nodup_cons.mp hy).1
  have hi (r : Word V) (hr : ∀ j, ¬ touches e j → r j = 0)
      (k : V × V) (hk : k ∈ xs ∨ k ∈ ys) : k.1 ≠ k.2 ∧ readPair r k = (0,0) := by
    have hkm : k ∈ M.val := by
      rw [← mem_toList,hxy,List.mem_append,List.mem_cons]
      exact hk.imp id Or.inr
    have hne : k ≠ e := by rintro rfl; exact hk.elim hx hy'
    refine ⟨(hm.proper k hkm).1.ne, Prod.ext (hr _ ?_) (hr _ ?_)⟩
    · exact fun ht => hne (hm.unique _ k e hkm he (Or.inl rfl) ht)
    · exact fun ht => hne (hm.unique _ k e hkm he (Or.inr rfl) ht)
  rw [hxy,pauliRun,List.foldl_append,List.foldl_cons]
  change pauliRun ys (pauliUpdate (pauliRun xs f) e) p = _
  rw [run_idle _ _ _ (fun k hk => hi p hs k (Or.inr hk)),
    pauliUpdate_local _ (hm.proper e he).1.ne,pauliUpdate_local _ (hm.proper e he).1.ne]
  refine sum_congr rfl fun a _ => congrArg _ (run_idle xs f _ ?_)
  intro k hk
  refine hi (writePair p e a) ?_ k (Or.inl hk)
  intro j hj
  rw [writePair,if_neg (fun h => hj (Or.inl h)),if_neg (fun h => hj (Or.inr h)),hs j hj]

end
end Paper.ShallowMoment
