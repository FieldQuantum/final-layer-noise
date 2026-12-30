import Paper.Circuit

/-!
# A parity-preserving path witness for S11

A product of two-site unitaries can keep the zero string and the string
flipped at both ends of a path simultaneously in its support. The
construction works in any order of the physical edge occurrences.
-/

set_option autoImplicit false

namespace Paper.OperationalWitness.Path
open Finset FinalLayer Paper.Circuit
noncomputable section

private def swapBits (x : EdgeSpace) : EdgeSpace := (x.1+1,x.2+1)

private theorem twice (x : EdgeSpace) : swapBits (swapBits x) = x := by
  have h : ∀ a : Qubit, a+1+1 = a := by decide
  simp [swapBits,h]

private def X : Mat EdgeSpace := Matrix.of fun i j => if j = swapBits i then 1 else 0

private theorem hermitian : star X = X := by
  ext i j
  have he : i = swapBits j ↔ j = swapBits i :=
    ⟨fun h => by rw [h,twice],fun h => by rw [h,twice]⟩
  simp only [X,Matrix.star_apply,Matrix.of_apply,he]
  split <;> simp

private theorem involution : X * X = 1 := by
  ext i j
  simp only [Matrix.mul_apply,X,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,twice,Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

private def blend (a b : ℂ) (h : star a * a + star b * b = 1)
    (h' : star a * b + star b * a = 0) : Gate EdgeSpace :=
  ⟨a • (1 : Mat EdgeSpace) + b • X, Matrix.mem_unitaryGroup_iff'.mpr (by
    simp only [star_add,star_smul,star_one,hermitian,add_mul,mul_add,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,involution,smul_add,smul_smul]
    rw [mul_comm a (star a), mul_comm a (star b), mul_comm b (star a), mul_comm b (star b),
      add_comm ((star a * b) • X) ((star b * b) • (1 : Mat EdgeSpace)), add_add_add_comm,
      add_comm ((star b * a) • X) ((star a * b) • X),
      ← add_smul, ← add_smul, h, h', one_smul,zero_smul,add_zero])⟩

variable {V : Type} [DecidableEq V]

def toggle (e : V × V) : Config V := fun v =>
  (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)

omit [DecidableEq V] in
theorem cancel (x : Config V) : x+x = 0 := by
  have h : ∀ a : Qubit, a+a = 0 := by decide
  exact funext fun v => h (x v)

private theorem blend_apply {e : V × V} (he : e.1 ≠ e.2) (a b : ℂ)
    (h : star a * a + star b * b = 1) (h' : star a * b + star b * a = 0)
    (ψ : State V) (x : Config V) :
    applyGate e (blend a b h h') ψ x = a * ψ x + b * ψ (x + toggle e) := by
  have hx : Function.update (Function.update x e.2 (x e.2 + 1)) e.1 (x e.1 + 1) =
      x + toggle e := by
    funext v
    by_cases hv : v = e.1
    · subst v; simp [toggle,he]
    by_cases hw : v = e.2
    · subst v; simp [toggle,he.symm]
    simp [toggle,hv,hw]
  have h₁ := congrFun (applyGate_one e ψ) x
  unfold applyGate at h₁ ⊢
  change ∑ y : EdgeSpace, (1 : Mat EdgeSpace) (x e.1,x e.2) y * _ = _ at h₁
  simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum,h₁]
  simp only [X,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,swapBits,hx]

def EvenOn (A : Finset V) (ψ : State V) : Prop :=
  ∀ x, ψ x ≠ 0 → ∑ v ∈ A, x v = 0

private theorem toggle_even {e : V × V} {A : Finset V} (h1 : e.1 ∈ A) (h2 : e.2 ∈ A) :
    ∑ v ∈ A, toggle e v = 0 := by
  simp only [toggle,sum_add_distrib,sum_ite_eq',h1,h2,if_true]
  decide

private theorem step {e : V × V} {A : Finset V} (he : e.1 ≠ e.2)
    (h1 : e.1 ∈ A) (h2 : e.2 ∈ A) {ψ : State V} {y : Config V}
    (hψ : EvenOn A ψ) (h0 : ψ 0 ≠ 0) (hy : ψ y ≠ 0) :
    ∃ U : Gate EdgeSpace, let φ := applyGate e U ψ
      EvenOn A φ ∧ φ 0 ≠ 0 ∧ φ (y + toggle e) ≠ 0 := by
  have keep (a b : ℂ) (h : star a * a + star b * b = 1)
      (h' : star a * b + star b * a = 0) :
      EvenOn A (applyGate e (blend a b h h') ψ) := by
    intro x hx
    rw [blend_apply he] at hx
    by_cases hz : ψ x = 0
    · have hh : ψ (x + toggle e) ≠ 0 := by
        intro hbad
        simp [hz,hbad] at hx
      have hsum := hψ _ hh
      simpa only [Pi.add_apply,sum_add_distrib,toggle_even h1 h2,add_zero] using hsum
    exact hψ x hz
  by_cases hf : ψ (y + toggle e) = 0
  · by_cases ht : ψ (toggle e) = 0
    · let a : ℂ := 3/5
      let b : ℂ := 4/5 * Complex.I
      have h : star a * a + star b * b = 1 := by
        norm_num [a,b,Complex.star_def]; ring_nf; norm_num
      have h' : star a * b + star b * a = 0 := by
        norm_num [a,b,Complex.star_def]; ring
      refine ⟨blend a b h h',keep a b h h',?_,?_⟩
      · rw [blend_apply he,zero_add,ht,mul_zero,add_zero]
        exact mul_ne_zero (by norm_num [a]) h0
      · rw [blend_apply he,add_assoc,cancel,add_zero,hf,mul_zero,zero_add]
        exact mul_ne_zero (by simp [b]) hy
    · refine ⟨blend 0 1 (by simp) (by simp),keep _ _ _ _,?_,?_⟩
      · simpa only [blend_apply he,zero_add,zero_mul,one_mul] using ht
      · simpa only [blend_apply he,add_assoc,cancel,add_zero,zero_add,zero_mul,one_mul] using hy
  · exact ⟨1,by simpa only [applyGate_one] using And.intro hψ (And.intro h0 hf)⟩

omit [DecidableEq V] in
private theorem zip_cons (e : V × V) (es : List (V × V)) (U : Gate EdgeSpace)
    (us : Fin es.length → Gate EdgeSpace) :
    zipGates (e :: es) (Fin.cons U us) = (e.1,e.2,U) :: zipGates es us := by
  simp only [zipGates,List.length_cons,List.finRange_succ_eq_map,List.map_cons,List.map_map,
    Function.comp_def,Fin.cons_zero,Fin.cons_succ,List.get_cons_zero]
  rfl

private theorem travel (A : Finset V) (es : List (V × V)) (E : Finset (V × V))
    (hE : ∀ e ∈ E, e ∈ es ∧ e.1 ≠ e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A)
    (ψ : State V) (y : Config V) (hψ : EvenOn A ψ) (h0 : ψ 0 ≠ 0) (hy : ψ y ≠ 0) :
    ∃ U : Fin es.length → Gate EdgeSpace, let φ := applyGateList (zipGates es U) ψ
      EvenOn A φ ∧ φ 0 ≠ 0 ∧ φ (y + ∑ e ∈ E, toggle e) ≠ 0 := by
  induction es generalizing E ψ y with
  | nil =>
    have he : E = ∅ := eq_empty_of_forall_not_mem fun e h => List.not_mem_nil (hE e h).1
    subst E
    exact ⟨1, by simpa only [sum_empty,add_zero] using And.intro hψ (And.intro h0 hy)⟩
  | cons e es ih =>
    by_cases he : e ∈ E
    · obtain ⟨_,hne,h₁,h₂⟩ := hE e he
      obtain ⟨U,hU,h₀,hY⟩ := step hne h₁ h₂ hψ h0 hy
      have htail : ∀ a ∈ E.erase e, a ∈ es ∧ a.1 ≠ a.2 ∧ a.1 ∈ A ∧ a.2 ∈ A := by
        intro a ha
        obtain ⟨hne',ha'⟩ := mem_erase.mp ha
        exact ⟨(List.mem_cons.mp (hE a ha').1).resolve_left hne',(hE a ha').2⟩
      obtain ⟨us,hs⟩ := ih _ htail _ _ hU h₀ hY
      refine ⟨Fin.cons U us,?_⟩
      rw [zip_cons, ← add_sum_erase _ _ he, ← add_assoc]
      exact hs
    · have htail : ∀ a ∈ E, a ∈ es ∧ a.1 ≠ a.2 ∧ a.1 ∈ A ∧ a.2 ∈ A := by
        intro a ha
        have hne : a ≠ e := fun h => he (h ▸ ha)
        exact ⟨(List.mem_cons.mp (hE a ha).1).resolve_left hne,(hE a ha).2⟩
      obtain ⟨us,hs⟩ := ih _ htail _ _ hψ h0 hy
      refine ⟨Fin.cons 1 us,?_⟩
      rw [zip_cons]
      simp only [applyGateList,List.foldl_cons,applyGate_one]
      exact hs

/-- A prescribed set of available edges can be toggled once each, in
schedule order, while retaining a nonzero all-zero amplitude. -/
theorem reach [Fintype V] (A : Finset V) (es : List (V × V)) (E : Finset (V × V))
    (hE : ∀ e ∈ E, e ∈ es ∧ e.1 ≠ e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A) :
    ∃ U : Fin es.length → Gate EdgeSpace,
      let φ := applyGateList (zipGates es U) (ketZero V)
      EvenOn A φ ∧ φ 0 ≠ 0 ∧ φ (∑ e ∈ E, toggle e) ≠ 0 := by
  have h0 : ketZero V 0 ≠ 0 := by simp [ketZero,Pi.zero_def]
  have hp : EvenOn A (ketZero V) := by
    intro x hx
    have h : x = fun _ => 0 := by
      by_contra h
      simp [ketZero,h] at hx
    simp [h]
  simpa only [zero_add] using travel A es E hE _ 0 hp h0 h0

private theorem tandem (x y z : V) :
    toggle (x,y) + toggle (y,z) = toggle (x,z) := by
  have h : ∀ a : Qubit, a+a = 0 := by decide
  funext v
  simp only [Pi.add_apply,toggle]
  rw [add_assoc,← add_assoc (if v = y then 1 else 0),h,zero_add]

private theorem telescope (f : ℕ → V) (n : ℕ) :
    ∑ k ∈ range n, toggle (f k,f (k+1)) = toggle (f 0,f n) := by
  induction n with
  | zero =>
    have h : ∀ a : Qubit, a+a = 0 := by decide
    funext v
    simp [toggle,h]
  | succ n ih => rw [sum_range_succ,ih,tandem]

/-- Every simple path in the measured region permits a state supported
on even parity there, containing both equal-endpoint outcomes with an
all-zero interior. Extra gates in the schedule may be identities. -/
theorem connected [Fintype V] (A : Finset V) (es : List (V × V)) (f : ℕ → V) (n : ℕ)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hA : ∀ i, i ≤ n → f i ∈ A)
    (he : ∀ i, i < n → (f i,f (i+1)) ∈ es ∧ f i ≠ f (i+1)) :
    ∃ U : Fin es.length → Gate EdgeSpace,
      let φ := applyGateList (zipGates es U) (ketZero V)
      EvenOn A φ ∧ φ 0 ≠ 0 ∧ φ (toggle (f 0,f n)) ≠ 0 := by
  let hop := fun k => (f k,f (k+1))
  have hi : Set.InjOn hop ↑(range n) := by
    intro i hi j hj hij
    exact hinj i j (mem_range.mp hi) (mem_range.mp hj) (congrArg Prod.fst hij)
  rw [← telescope]
  have hE : ∀ e ∈ (range n).image hop, e ∈ es ∧ e.1 ≠ e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A := by
    intro e he'
    obtain ⟨i,hti,rfl⟩ := mem_image.mp he'
    have hti' := mem_range.mp hti
    exact ⟨(he i hti').1,(he i hti').2,hA i hti'.le,hA (i+1) hti'⟩
  have h := reach A es _ hE
  rw [sum_image hi] at h
  exact h

end
end Paper.OperationalWitness.Path
