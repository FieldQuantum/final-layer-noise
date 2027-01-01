import Paper.AllToAllSwap

/-! S8 product input. At the first perfect matching one can use identical
Pauli second moments for a zero input and for independently twirled input sites.
This is derived by evaluating the Haar pair kernel, so the proof needs no extra
randomness in the physical circuit. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer
noncomputable section

/-- Squared Pauli expectations of a qubit in the zero state. -/
def zeroSite (a : PLabel) : ℝ := if a = 0 ∨ a = 3 then 1 else 0

/-- Haar-twirled two-qubit value of the squared expectation. -/
def pairValue (a : PairLabel) : ℝ := if a = (0,0) then 1 else 1/5

theorem twirl_pair (f : PLabel → ℝ) (h₀ : f 0 = 1) (hs : ∑ a, f a = 2) (p : PairLabel) :
    (∑ a, pairKernel p a * (f a.1 * f a.2)) = pairValue p := by
  by_cases hp : p = (0,0)
  · simp [pairKernel,pairValue,hp,h₀,ite_mul]
  have hh (a : PairLabel) : pairKernel p a * (f a.1 * f a.2) =
      (1/15) * (f a.1 * f a.2) - (if a = (0,0) then 1/15 else 0) := by
    by_cases ha : a = (0,0)
    · subst a
      simp only [pairKernel, if_neg hp, if_true,h₀]; ring
    · rw [pairKernel, if_neg hp, if_neg ha, if_neg ha,sub_zero]
  have hmass : (∑ a : PairLabel, f a.1 * f a.2) = 2*2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, hs, ← sum_mul, hs]
  simp_rw [hh]
  rw [sum_sub_distrib,← mul_sum,hmass,pairValue,if_neg hp]
  norm_num

variable {V : Type} [LinearOrder V] [Fintype V]

def productOn (W : Finset V) (f : PLabel → ℝ) (p : Word V) : ℝ :=
  ∏ i ∈ W, f (p i)

omit [Fintype V] in
theorem product_write {W : Finset V} {e : V × V}
    (he : e.1 ≠ e.2) (hx : e.1 ∈ W) (hy : e.2 ∈ W)
    (f : PLabel → ℝ) (p : Word V) (a : PairLabel) :
    productOn W f (writePair p e a) =
      f a.1 * f a.2 * productOn (rest W e.1 e.2) f p := by
  have hy' : e.2 ∈ W.erase e.1 := mem_erase.mpr ⟨he.symm,hy⟩
  have hr : productOn (rest W e.1 e.2) f (writePair p e a) =
      productOn (rest W e.1 e.2) f p := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨_,h₁,h₂⟩ := mem_rest.mp hi
    simp [writePair,h₁,h₂]
  unfold productOn rest at hr ⊢
  rw [← prod_erase_mul _ _ hx,← prod_erase_mul _ _ hy',hr]
  simp only [writePair, if_true, if_neg he.symm]
  ring

theorem pauliUpdate_product {W : Finset V} {e : V × V}
    (he : e.1 ≠ e.2) (hx : e.1 ∈ W) (hy : e.2 ∈ W)
    (f : PLabel → ℝ) (h₀ : f 0 = 1) (hs : ∑ a, f a = 2) :
    pauliUpdate (productOn W f) e =
      fun p => pairValue (readPair p e) * productOn (rest W e.1 e.2) f p := by
  funext p
  rw [pauliUpdate_local _ he, ← twirl_pair f h₀ hs, sum_mul]
  exact sum_congr rfl fun a _ => by rw [product_write he hx hy,← mul_assoc]

theorem pauliRun_factor (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2)
    (g : Word V → ℝ) (hg : ∀ e ∈ es, ∀ p a, g (writePair p e a) = g p)
    (f : Word V → ℝ) (p : Word V) :
    pauliRun es (fun q => g q * f q) p = g p * pauliRun es f p := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    have he : pauliUpdate (fun q => g q * f q) e = fun q => g q * pauliUpdate f e q := by
      funext q
      rw [pauliUpdate_local _ (hp e (by simp)),pauliUpdate_local _ (hp e (by simp)),mul_sum]
      exact sum_congr rfl fun a _ => by rw [hg e (by simp) q a,mul_left_comm]
    change pauliRun es (pauliUpdate _ e) p = g p * pauliRun es (pauliUpdate f e) p
    rw [he]
    exact ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      (fun a ha => hg a (List.mem_cons_of_mem _ ha)) _


/-- After a single complete matching, only f(0) and the sum of f over the
four Pauli labels enter the answer. -/
theorem first_matching {W : Finset V} {es : List (V × V)}
    (h : Perfect W es.toFinset) (hd : es.Nodup) (f : PLabel → ℝ)
    (h₀ : f 0 = 1) (hs : ∑ a, f a = 2) (p : Word V) :
    pauliRun es (productOn W f) p = ∏ e ∈ es.toFinset, pairValue (readPair p e) := by
  induction es generalizing W with
  | nil =>
    have hw : W = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro x hx
      obtain ⟨e,he,_⟩ := h.covers x hx
      simp at he
    simp [hw,pauliRun,productOn]
  | cons e es ih =>
    obtain ⟨he,hx,hy⟩ := h.proper e (by simp)
    have ht := perfect_tail h hd
    have hp : ∀ i ∈ es, i.1 ≠ i.2 := fun i hi =>
      (ht.proper i (List.mem_toFinset.mpr hi)).1.ne
    have hg : ∀ i ∈ es, ∀ (p : Word V) (a : PairLabel),
        pairValue (readPair (writePair p i a) e) = pairValue (readPair p e) := by
      intro i hi p a
      obtain ⟨_,hu,hv⟩ := ht.proper i (List.mem_toFinset.mpr hi)
      obtain ⟨_,hu₁,hu₂⟩ := mem_rest.mp hu
      obtain ⟨_,hv₁,hv₂⟩ := mem_rest.mp hv
      simp [readPair,writePair,hu₁.symm,hu₂.symm,hv₁.symm,hv₂.symm]
    have ha : e ∉ es.toFinset := by simpa using (List.nodup_cons.mp hd).1
    change pauliRun es (pauliUpdate (productOn W f) e) p = _
    rw [pauliUpdate_product he.ne hx hy f h₀ hs,
      pauliRun_factor es hp (fun p => pairValue (readPair p e)) hg, ih ht (List.nodup_cons.mp hd).2,
      List.toFinset_cons, prod_insert ha]

theorem first_layer_twirl (M : Layer V) :
    pauliRun M.val.toList (productOn univ zeroSite) =
      pauliRun M.val.toList (relaxed univ) := by
  have hp : Perfect univ M.val.toList.toFinset := by
    rw [toList_toFinset]
    exact layer_perfect M
  have hr : relaxed (univ : Finset V) = productOn univ (relaxedSite true) := by
    funext p
    simp [relaxed,productOn,color]
  funext p
  rw [hr, first_matching hp (nodup_toList _) zeroSite
        (by norm_num [zeroSite]) (by
          rw [Fin.sum_univ_four]
          norm_num [zeroSite,show (1:PLabel) ≠ 3 by decide,show (2:PLabel) ≠ 0 by decide,
            show (2:PLabel) ≠ 3 by decide]),
      first_matching hp (nodup_toList _) (relaxedSite true)
        (by norm_num [relaxedSite]) (by
          rw [Fin.sum_univ_four]
          norm_num [relaxedSite,show (2:PLabel) ≠ 0 by decide,show (3:PLabel) ≠ 0 by decide])]

/-- The swap representation is exact on the zero-state input as soon as one
complete matching is present. -/
theorem zero_expand {d : ℕ} (hd : 0 < d) (σ : Schedule V d) :
    pauliRun (edges σ) (productOn univ zeroSite) = expand (coeffs (edges σ)) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [← coeffs_expand _ (proper_edges σ), edges_succ]
    unfold pauliRun
    rw [List.foldl_append,List.foldl_append]
    exact congrArg (fun f => (edges (fun i : Fin d => σ i.succ)).foldl pauliUpdate f)
      (first_layer_twirl (σ 0))

end
end Paper.AllToAll
