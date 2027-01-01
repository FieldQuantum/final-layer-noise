import Paper.ShellCutTwirl
import Paper.ShellCutPaths

/-!
# Conditional first moment of an arbitrary cut

Combines physical disintegration, Parseval and the output twirl. All
sites outside the touched set are carried in the auxiliary register.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer MeasureTheory Paper.Circuit Paper.CircuitDisintegration
open Paper.CycleCircuit Paper.LocalGeometry
open scoped Classical

noncomputable section

theorem avg_square {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → Finset I → ℝ}
    (hb : FlipLaw μ b) :
    (avgNorm μ b) ^ 2 ≤ ∑ S : Finset I, ∫ u, (b u S) ^ 2 ∂μ := by
  rw [← flip_parseval hb]
  have hs := flip_stat hb
  refine first_from_second (stat_int hs) ?_
  simp_rw [sq]
  exact stat_int (stat_mul hs hs)

namespace Cut

variable {σ : ℕ → Fin 4} {L d r : ℕ} (C : Cut σ L d)

def touched : Finset (Site L) :=
  C.region.filter fun x => ∃ k ∈ C.retained, incident σ L d k x

abbrev Wire := {x : Site L // x ∈ C.touched}
abbrev Aux := Config {x : Site L // x ∉ C.touched}
abbrev Pattern (M : Finset (Site L)) :=
  Finset {x : Site L // x ∈ C.allowed ∩ M ∧ x ∉ C.touched}

def point (x : C.Wire) : Point := siteToPoint x.1

theorem point_injective : Function.Injective C.point :=
  fun _ _ h => Subtype.ext (siteToPoint_injective L h)

def indices : List (Index σ L d) :=
  (List.finRange (edges σ L d).length).filter fun k => k ∈ C.retained

theorem index_mem {k : Index σ L d} : k ∈ C.indices ↔ k ∈ C.retained := by
  simp [indices]

theorem endpoints (k : Index σ L d) (hk : k ∈ C.retained) :
    ((edges σ L d).get k).1 ∈ C.touched ∧ ((edges σ L d).get k).2 ∈ C.touched :=
  ⟨mem_filter.mpr ⟨C.inside k hk _ (Or.inl rfl),k,hk,Or.inl rfl⟩,
   mem_filter.mpr ⟨C.inside k hk _ (Or.inr rfl),k,hk,Or.inr rfl⟩⟩

def activeList : List (C.Wire × C.Wire) :=
  C.indices.attach.map fun k =>
    have hk := C.index_mem.mp k.2
    have h := C.endpoints k.1 hk
    (⟨((edges σ L d).get k.1).1,h.1⟩, ⟨((edges σ L d).get k.1).2,h.2⟩)

theorem active_length : C.activeList.length = C.indices.length := by simp [activeList]

theorem active_proper : ∀ g ∈ C.activeList, g.1 ≠ g.2 := by
  intro g hg
  simp only [activeList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
  obtain ⟨k,_,rfl⟩ := hg
  exact fun h => (edges_proper (List.get_mem (edges σ L d) k)).1 (congrArg Subtype.val h)

theorem active_touch (v : C.Wire) : (touchingIndices C.activeList v).Nonempty := by
  obtain ⟨_, k, hkG, hktouch⟩ := mem_filter.mp v.2
  obtain ⟨idx,hidx⟩ := List.get_of_mem (C.index_mem.mpr hkG)
  refine ⟨⟨idx.1,C.active_length.symm ▸ idx.2⟩, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have hget : C.activeList.get ⟨idx.1,C.active_length.symm ▸ idx.2⟩ =
      (⟨((edges σ L d).get k).1,(C.endpoints k hkG).1⟩,
       ⟨((edges σ L d).get k).2,(C.endpoints k hkG).2⟩) := by
    simp only [activeList, List.get_eq_getElem, List.getElem_map, List.getElem_attach]
    apply Prod.ext
    · apply Subtype.ext; exact congrArg (fun x => ((edges σ L d).get x).1) hidx
    · apply Subtype.ext; exact congrArg (fun x => ((edges σ L d).get x).2) hidx
  rw [hget]
  exact hktouch.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)

def merge (x : Config C.Wire) (a : C.Aux) (v : Site L) : Qubit :=
  if hv : v ∈ C.touched then x ⟨v,hv⟩ else a ⟨v,hv⟩

def relaxedSites : Finset C.Wire := univ.filter fun x => x.1 ∈ C.allowed

variable (M : Finset (Site L))

def sign (a : C.Pattern M) (x : C.Aux) : ℝ :=
  ∏ v ∈ a, if x ⟨v.1,v.2.2⟩ = 1 then (-1 : ℝ) else 1

theorem sign_bound (a : C.Pattern M) (x : C.Aux) : |C.sign M a x| ≤ 1 := by
  unfold sign
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => by split_ifs <;> norm_num

def combine (S : Finset C.Wire) (a : C.Pattern M) : Finset ↥(C.allowed ∩ M) :=
  univ.filter fun x => (∃ v ∈ S, v.1 = x.1) ∨ (∃ w ∈ a, w.1 = x.1)

variable (keep : Finset ↥(C.allowed ∩ M) → Prop)

def family (a : C.Pattern M) : Finset (Finset C.Wire) :=
  (univ.filter fun x : C.Wire => x.1 ∈ C.allowed ∩ M).powerset.filter fun S =>
    keep (C.combine M S a)

def selector (S : Finset ↥M) : ℝ :=
  if S.image Subtype.val ⊆ (M \ C.region) ∪ (C.allowed ∩ M) ∧
     keep (univ.filter fun v : ↥(C.allowed ∩ M) => ⟨v.1,(mem_inter.mp v.2).2⟩ ∈ S)
  then 1 else 0

theorem conditional_twirl (r : ℕ) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ₀ : Measure Ξ) (_ : IsProbabilityMeasure μ₀)
      (ψ : Ξ → Config C.Wire → C.Aux → ℂ),
      (∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1) ∧
      (∀ x a, Measurable (fun ξ => ψ ξ x a)) ∧
      (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep))) ^ 2 ≤
        ∑ a : C.Pattern M, ∑ p : Word C.Wire,
          selected C.relaxedSites (fun _ : Fin r => ∅) (C.family M keep a) p *
          heisAvg μ₀ ψ (C.sign M a) C.activeList 0 p := by
  obtain ⟨Ξ, _, μ₀, _, ψ₀, hn, hm, hb, havg, hs⟩ := disintegration M C keep
  let ψ : Ξ → Config C.Wire → C.Aux → ℂ := fun ξ x a => ψ₀ ξ (C.merge x a)
  refine ⟨Ξ, inferInstance, μ₀, inferInstance, ψ, ?_, fun x a => hm _, ?_⟩
  · intro ξ
    rw [← Fintype.sum_prod_type']
    let eqv : (Config C.Wire × C.Aux) ≃ Config (Site L) := {
      toFun := fun p => C.merge p.1 p.2
      invFun := fun x => (fun v => x v.1, fun w => x w.1)
      left_inv := fun ⟨a,b⟩ =>
        Prod.ext (funext fun v => by simp [merge,v.2]) (funext fun w => by simp [merge,w.2])
      right_inv := fun x => funext fun v => by
        by_cases hv : v ∈ C.touched <;> simp [merge,hv]
    }
    change ∑ p : Config C.Wire × C.Aux, ‖ψ₀ ξ (eqv p)‖ ^ 2 = 1
    rw [Equiv.sum_comp eqv (fun x => ‖ψ₀ ξ x‖ ^ 2)]
    exact hn ξ
  · have htw := layer_input_sum_eq C.retained C.touched (C.allowed ∩ M) C.relaxedSites
      (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hv).1⟩) C.endpoints keep
      (fun _ : Fin r => ∅) μ₀ ψ₀ hm C.active_touch
      (fun _ _ _ _ _ h => False.elim h)
    exact (congrArg (fun x : ℝ => x ^ 2) havg).le.trans
      ((avg_square hb).trans (hs.trans htw).le)

/-- Serialize the retained gates in Heisenberg order. The continuation
past the actual list length never enters any physical calculation. -/
def edge (h : Nonempty C.Wire) (j : ℕ) : C.Wire × C.Wire :=
  if hj : j < C.activeList.length then
    C.activeList.get ⟨C.activeList.length - 1 - j, by omega⟩
  else (Classical.choice h, Classical.choice h)

theorem edge_proper (h : Nonempty C.Wire) (j : ℕ) (hj : j < C.activeList.length) :
    (C.edge h j).1 ≠ (C.edge h j).2 := by
  rw [edge, dif_pos hj]
  exact C.active_proper _ (List.get_mem _ _)

theorem edge_val (h : Nonempty C.Wire) (j : ℕ) (hj : j < C.indices.length) :
    let k := C.indices.get ⟨C.indices.length - 1 - j, by omega⟩
    (C.edge h j).1.1 = ((edges σ L d).get k).1 ∧ (C.edge h j).2.1 = ((edges σ L d).get k).2 := by
  have hj' : j < C.activeList.length := C.active_length.symm ▸ hj
  rw [edge,dif_pos hj']
  simp only [activeList, List.get_eq_getElem, List.getElem_map,
    List.getElem_attach, List.length_map, List.length_attach]
  exact ⟨trivial,trivial⟩

theorem conditional_bound (h : Nonempty C.Wire) (tag : C.Wire → Fin r)
    (J : Fin r → Labels) (allow : Fin r → Labels → Prop)
    (hw : ∀ a, Witness tag C.point J allow (C.family M keep a))
    (inside : ∀ j < C.activeList.length, tag (C.edge h j).1 = tag (C.edge h j).2)
    (speed : ∀ x y : C.Wire, y ∈ cone (fun j => {C.edge h j}) {x} C.activeList.length → ∀ b,
      Nat.dist (coord b (C.point x)) (coord b (C.point y)) ≤ d / 2 + 1)
    (count : (Fintype.card (C.Pattern M) : ℝ) ≤ ∏ i, (2 : ℝ) ^ (J i).card) :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep))) ^ 2 ≤
      ∏ i, ((2 : ℝ) ^ (J i).card * ∑ H ∈ pieces d tag C.point J allow i,
        localWeight tag C.relaxedSites (C.edge h) C.activeList.length i H) := by
  obtain ⟨Ξ, _, μ₀, _, ψ, hn, hm, hb⟩ := C.conditional_twirl M keep r
  refine hb.trans (projected_square μ₀ ψ hn (C.sign M) (C.sign_bound M)
    (fun a => measuredSquare_integrable μ₀ ψ hn hm _ (C.sign_bound M a))
    tag C.point J allow C.relaxedSites (fun _ => ∅) _ hw (C.edge h) _
    (C.edge_proper h) inside speed (fun a => heisAvg μ₀ ψ (C.sign M a) C.activeList)
    ?_ (fun a => heisAvg_end μ₀ ψ _ _) count)
  intro a j hj
  rw [edge,dif_pos hj]
  exact heisAvg_haarPass μ₀ ψ hn hm _ (C.sign_bound M a) C.activeList C.active_proper j hj

/-- With no touched register every eligible site is idle. This case
also covers an empty family of boxes without adding a dummy wire. -/
theorem no_wire_bound (he : ¬ Nonempty C.Wire) :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep))) ^ 2 ≤
      Fintype.card (C.Pattern M) := by
  obtain ⟨Ξ, _, μ₀, _, ψ, hn, hm, hb⟩ := C.conditional_twirl M keep 0
  have hlen : C.activeList.length = 0 := by
    by_contra h
    exact he ⟨(C.activeList.get ⟨0, Nat.pos_of_ne_zero h⟩).1⟩
  have hh (a : C.Pattern M) (p : Word C.Wire) :
      heisAvg μ₀ ψ (C.sign M a) C.activeList 0 p =
      ∫ u, measuredSquare ψ (C.sign M a) p u ∂μ₀ := by
    simpa only [hlen] using heisAvg_end μ₀ ψ (C.sign M a) C.activeList p
  have hs (a : C.Pattern M) (p : Word C.Wire) :
      selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a) p ≤
      swapCoeff ∅ p := by
    refine (selected_bound _ _ _ _).2.trans ?_
    have hp : ∀ x, p x ≠ 0 → x ∈ (∅ : Finset C.Wire) :=
      fun x => (he ⟨x⟩).elim
    unfold relaxed swapCoeff
    rw [if_pos hp, card_empty, pow_zero, prod_eq_one (fun x _ => (he ⟨x⟩).elim)]
  refine hb.trans ?_
  simp_rw [hh]
  have hb' (a : C.Pattern M) := integrated_swap ψ hn (C.sign M a) (C.sign_bound M a)
    (measuredSquare_integrable μ₀ ψ hn hm _ (C.sign_bound M a)) ∅
  have ht := sum_le_sum (s := univ) (fun a _ => hb' a)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  exact le_trans (sum_le_sum fun a _ => sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (hs a p) (integral_nonneg fun _ => sq_nonneg _)) ht

end Cut

end
end Paper.ShellCut
