import Paper.RouteSwapTensorTransport

/-!
# Support reindexing and the physical signed Z observable

The support bijection is independent of the integrand. In particular it
applies before squaring a weighted sum of branch observations.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset FinalLayer Paper.Circuit Paper.ShellCut Paper.LightCone Paper.CircuitDisintegration
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)
  (M : Finset (Site L)) (keep : Finset ↥(C.allowed ∩ M) → Prop)

def sites (a : C.Pattern M) (S : Finset C.Wire) : Finset (Site L) :=
  S.image Subtype.val ∪ a.image Subtype.val

private def parts (X : Finset ↥(C.allowed ∩ M)) : Σ _ : C.Pattern M, Finset C.Wire :=
  ⟨univ.filter (fun w => ⟨w.1,w.2.1⟩ ∈ X),univ.filter fun v => v.1 ∈ X.image Subtype.val⟩

private theorem active_mem (X : Finset ↥(C.allowed ∩ M)) (v : C.Wire)
    (hv : v ∈ (parts C M X).2) : v.1 ∈ C.allowed ∩ M := by
  obtain ⟨u,_,hu⟩ := mem_image.mp (mem_filter.mp hv).2
  exact hu ▸ u.2

private theorem combine_parts (X : Finset ↥(C.allowed ∩ M)) :
    C.combine M (parts C M X).2 (parts C M X).1 = X := by
  ext x
  simp only [Cut.combine,parts,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro (⟨v,⟨u,hu,hv⟩,hx⟩|⟨v,hv,hx⟩)
    · exact (Subtype.ext (hv.trans hx)) ▸ hu
    · exact (show (⟨v.1,v.2.1⟩ : ↥(C.allowed ∩ M)) = x from Subtype.ext hx) ▸ hv
  intro hx
  by_cases hv : x.1 ∈ C.touched
  · exact Or.inl ⟨⟨x.1,hv⟩,⟨x,hx,rfl⟩,rfl⟩
  exact Or.inr ⟨⟨x.1,x.2,hv⟩,hx,rfl⟩

theorem combine_image (a : C.Pattern M) (S : Finset C.Wire)
    (hs : ∀ v ∈ S, v.1 ∈ C.allowed ∩ M) :
    (C.combine M S a).image Subtype.val = sites C M a S := by
  ext v
  simp only [sites,Cut.combine,mem_image,mem_filter,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · exact ⟨⟨x.1,hs x hx⟩,Or.inl ⟨x,hx,rfl⟩,rfl⟩
  exact ⟨⟨x.1,x.2.1⟩,Or.inr ⟨x,hx,rfl⟩,rfl⟩

private theorem parts_combine (a : C.Pattern M) (S : Finset C.Wire)
    (hs : ∀ v ∈ S, v.1 ∈ C.allowed ∩ M) : parts C M (C.combine M S a) = ⟨a,S⟩ := by
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · ext w
    simp only [parts,Cut.combine,mem_filter,mem_univ,true_and]
    constructor
    · rintro (⟨v,_,hv⟩|⟨v,hv,he⟩)
      · exact (w.2.2 (hv ▸ v.2)).elim
      exact (Subtype.ext he) ▸ hv
    exact fun hw => Or.inr ⟨w,hw,rfl⟩
  · ext v
    simp only [parts,mem_filter,mem_univ,true_and,combine_image C M a S hs,sites,
      mem_union,mem_image]
    constructor
    · rintro (⟨u,hu,he⟩|⟨u,_,he⟩)
      · exact (Subtype.ext he) ▸ hu
      exact (u.2.2 (he.symm ▸ v.2)).elim
    exact fun hv => Or.inl ⟨v,hv,rfl⟩

theorem sum_supports (f : Finset (Site L) → ℝ) :
    (∑ X ∈ univ.filter keep, f (X.image Subtype.val)) =
    ∑ a : C.Pattern M, ∑ S ∈ C.family M keep a, f (sites C M a S) := by
  rw [Finset.sum_sigma']
  refine sum_bij' (fun X _ => parts C M X) (fun y _ => C.combine M y.2 y.1)
    ?_ ?_ (fun X _ => combine_parts C M X) ?_ ?_
  · intro X hX
    refine mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩⟩
    · exact fun v hv => mem_filter.mpr ⟨mem_univ _,active_mem C M X v hv⟩
    rw [combine_parts]
    exact (mem_filter.mp hX).2
  · exact fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sigma.mp hy).2).2⟩
  · rintro ⟨a,S⟩ hy
    exact parts_combine C M a S fun v hv =>
      (mem_filter.mp (mem_powerset.mp (mem_filter.mp (mem_sigma.mp hy).2).1 hv)).2
  · intro X _
    have he := combine_image C M (parts C M X).1 _ (active_mem C M X)
    rw [combine_parts] at he
    exact congrArg f he

private theorem z_entry {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (x y : Config V) :
    stringEntry (wordZ S) x y =
      if y = x then ((∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := by
  have h (v : V) (a b : Qubit) : pauli (wordZ S v) a b = if b = a then
      (if v ∈ S then ((if a = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 1) else 0 := by
    by_cases hs : v ∈ S <;> fin_cases a <;> fin_cases b <;> simp [wordZ,hs,pauli]
  simp only [stringEntry,h,Fintype.prod_ite_zero]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,prod_const_one,mul_one,Complex.ofReal_prod]
  have he : (∀ v, y v = x v) ↔ y = x := funext_iff.symm
  exact if_congr he rfl rfl

theorem product_sign (a : C.Pattern M) (S : Finset C.Wire) (x : Config C.Wire) (b : C.Aux) :
    (∏ v ∈ sites C M a S, if C.merge x b v = 1 then (-1 : ℝ) else 1) =
    (∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1) * C.sign M a b := by
  have hd : Disjoint (S.image Subtype.val) (a.image Subtype.val) := by
    apply disjoint_left.mpr
    intro v hv ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,hy⟩ := mem_image.mp ha
    exact y.2.2 (hy.symm ▸ x.2)
  rw [sites,prod_union hd,prod_image (fun _ _ _ _ h => Subtype.ext h),
    prod_image (fun _ _ _ _ h => Subtype.ext h)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun v _ => by simp [Cut.merge,v.2])
    (prod_congr rfl fun v _ => by simp [Cut.merge,v.2.2])

theorem vector_Z (a : C.Pattern M) (S : Finset C.Wire) (ψ : State (Site L)) :
    form (reduced (vector C ψ) (C.sign M a)) (wordZ S) =
      innerState ψ (applyZ (sites C M a S) ψ) := by
  unfold innerState
  rw [← Equiv.sum_comp (splitConfig C.touched).symm,Fintype.sum_prod_type]
  simp only [form,z_entry,mul_ite,mul_zero,Fintype.sum_ite_eq',reduced,
    Matrix.of_apply,Finset.sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
  change _ = star (ψ (C.merge x b)) *
    (((∏ v ∈ sites C M a S, if C.merge x b v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) *
      ψ (C.merge x b))
  rw [product_sign,Complex.ofReal_mul]
  unfold vector
  ring

end
end Paper.RouteSwapTensor.Transport
