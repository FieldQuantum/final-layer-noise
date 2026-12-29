import Unconditional.PauliTwirl
import Unconditional.LayerBoxes

/-! Terminal subcircuit isolation, fresh-gate padding, exterior conditioning,
and reduction of multi-rectangle projected expectations to `LayerEndpoint`
and per-rectangle `BoxSchedule` records (SM Sec. III, Eqs. S9-S15). -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section

/-! ### 1. Backward lightcones and upward-closed splitting on indexed gate lists -/

def shareEdge {V : Type} (e₁ e₂ : V × V) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2

/-- Given a forward-ordered list of indexed 2-qubit gates and an output site set `S`,
computes `(ancestorSites, usedGateIds)`. -/
def backCone {α V : Type} [DecidableEq α] [DecidableEq V] :
    List (α × (V × V)) → Finset V → Finset V × Finset α
  | [], S => (S, ∅)
  | (id, e) :: rest, S =>
    let res := backCone rest S
    if e.1 ∈ res.1 ∨ e.2 ∈ res.1 then
      (insert e.1 (insert e.2 res.1), insert id res.2)
    else res

theorem backCone_subset_fst {α V : Type} [DecidableEq α] [DecidableEq V]
    (l : List (α × (V × V))) (S : Finset V) : S ⊆ (backCone l S).1 := by
  induction l with
  | nil => exact subset_rfl
  | cons g rest ih =>
    simp only [backCone]
    split_ifs
    · exact ih.trans ((subset_insert _ _).trans (subset_insert _ _))
    · exact ih

theorem backCone_mono {α V : Type} [DecidableEq α] [DecidableEq V]
    (l : List (α × (V × V))) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    (backCone l S₁).1 ⊆ (backCone l S₂).1 ∧ (backCone l S₁).2 ⊆ (backCone l S₂).2 := by
  induction l with
  | nil => exact ⟨h, subset_rfl⟩
  | cons g rest ih =>
    simp only [backCone]
    split_ifs with h1 h2 h2
    · exact ⟨insert_subset_insert _ (insert_subset_insert _ ih.1), insert_subset_insert _ ih.2⟩
    · exfalso; exact h2 (h1.elim (fun a => Or.inl (ih.1 a)) (fun a => Or.inr (ih.1 a)))
    · exact ⟨ih.1.trans ((subset_insert _ _).trans (subset_insert _ _)),
        ih.2.trans (subset_insert _ _)⟩
    · exact ih

theorem backCone_union {α V : Type} [DecidableEq α] [DecidableEq V]
    (l : List (α × (V × V))) (S₁ S₂ : Finset V) :
    (backCone l (S₁ ∪ S₂)).1 = (backCone l S₁).1 ∪ (backCone l S₂).1 ∧
    (backCone l (S₁ ∪ S₂)).2 = (backCone l S₁).2 ∪ (backCone l S₂).2 := by
  induction l with
  | nil => simp [backCone]
  | cons g rest ih =>
    simp only [backCone, ih.1, ih.2, mem_union]
    by_cases h1 : g.2.1 ∈ (backCone rest S₁).1 ∨ g.2.2 ∈ (backCone rest S₁).1 <;>
    by_cases h2 : g.2.1 ∈ (backCone rest S₂).1 ∨ g.2.2 ∈ (backCone rest S₂).1
    · have h12 : (g.2.1 ∈ (backCone rest S₁).1 ∨ g.2.1 ∈ (backCone rest S₂).1) ∨
          (g.2.2 ∈ (backCone rest S₁).1 ∨ g.2.2 ∈ (backCone rest S₂).1) := by tauto
      rw [if_pos h12, if_pos h1, if_pos h2]
      exact ⟨by ext; simp, by ext; simp⟩
    · have h12 : (g.2.1 ∈ (backCone rest S₁).1 ∨ g.2.1 ∈ (backCone rest S₂).1) ∨
          (g.2.2 ∈ (backCone rest S₁).1 ∨ g.2.2 ∈ (backCone rest S₂).1) := by tauto
      rw [if_pos h12, if_pos h1, if_neg h2]
      exact ⟨by ext; simp [ih.1], by ext; simp [ih.2]⟩
    · have h12 : (g.2.1 ∈ (backCone rest S₁).1 ∨ g.2.1 ∈ (backCone rest S₂).1) ∨
          (g.2.2 ∈ (backCone rest S₁).1 ∨ g.2.2 ∈ (backCone rest S₂).1) := by tauto
      rw [if_pos h12, if_neg h1, if_pos h2]
      exact ⟨by ext; simp [ih.1], by ext; simp [ih.2]⟩
    · have h12 : ¬ ((g.2.1 ∈ (backCone rest S₁).1 ∨ g.2.1 ∈ (backCone rest S₂).1) ∨
          (g.2.2 ∈ (backCone rest S₁).1 ∨ g.2.2 ∈ (backCone rest S₂).1)) := by tauto
      rw [if_neg h12, if_neg h1, if_neg h2]
      exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem backCone_append {α V : Type} [DecidableEq α] [DecidableEq V]
    (l₁ l₂ : List (α × (V × V))) (S : Finset V) :
    (backCone (l₁ ++ l₂) S).1 = (backCone l₁ (backCone l₂ S).1).1 ∧
    (backCone (l₁ ++ l₂) S).2 = (backCone l₁ (backCone l₂ S).1).2 ∪ (backCone l₂ S).2 := by
  induction l₁ with
  | nil => simp [backCone]
  | cons g rest ih =>
    simp only [List.cons_append, backCone, ih.1, ih.2]
    split_ifs
    · exact ⟨rfl, (insert_union _ _ _).symm⟩
    · exact ih

theorem backCone_filter_sub {α V : Type} [DecidableEq α] [DecidableEq V]
    (p : α × (V × V) → Bool) (l : List (α × (V × V))) (S : Finset V) :
    (backCone (l.filter p) S).1 ⊆ (backCone l S).1 ∧
    (backCone (l.filter p) S).2 ⊆ (backCone l S).2 := by
  induction l with
  | nil => simp [backCone]
  | cons g rest ih =>
    simp only [List.filter_cons, backCone]
    cases hpg : p g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact ⟨ih.1.trans ((subset_insert _ _).trans (subset_insert _ _)),
          ih.2.trans (subset_insert _ _)⟩
      · exact ih
    · simp only [↓reduceIte, backCone]
      split_ifs with h1 h2 h2
      · exact ⟨insert_subset_insert _ (insert_subset_insert _ ih.1), insert_subset_insert _ ih.2⟩
      · exfalso; exact h2 (h1.elim (fun a => Or.inl (ih.1 a)) (fun a => Or.inr (ih.1 a)))
      · exact ⟨ih.1.trans ((subset_insert _ _).trans (subset_insert _ _)),
          ih.2.trans (subset_insert _ _)⟩
      · exact ih

theorem backCone_snd_mem_list {α V : Type} [DecidableEq α] [DecidableEq V]
    (l : List (α × (V × V))) (S : Finset V) {id : α} (hid : id ∈ (backCone l S).2) :
    ∃ e, (id, e) ∈ l := by
  induction l with
  | nil => simp [backCone] at hid
  | cons g rest ih =>
    simp only [backCone] at hid
    split_ifs at hid
    · rcases mem_insert.mp hid with rfl | hr
      · exact ⟨g.2, List.mem_cons_self⟩
      · obtain ⟨e, he⟩ := ih hr; exact ⟨e, List.mem_cons_of_mem g he⟩
    · obtain ⟨e, he⟩ := ih hid; exact ⟨e, List.mem_cons_of_mem g he⟩

theorem backCone_disjoint_empty {α V : Type} [DecidableEq α] [DecidableEq V]
    (l : List (α × (V × V))) (T : Finset V)
    (hd : ∀ g ∈ l, g.2.1 ∉ T ∧ g.2.2 ∉ T) :
    (backCone l T).1 = T ∧ (backCone l T).2 = ∅ := by
  induction l with
  | nil => simp [backCone]
  | cons g rest ih =>
    obtain ⟨h1, h2⟩ := ih (fun g' hg' => hd g' (List.mem_cons_of_mem g hg'))
    have hgd := hd g List.mem_cons_self
    simp only [backCone, h1, h2, hgd.1, hgd.2, or_self, ↓reduceIte, and_self]

theorem conjGateList_eq_of_backCone {α V : Type} [DecidableEq α] [DecidableEq V] [Fintype V]
    (l : List (α × (V × V))) (hprop : ∀ g ∈ l, g.2.1 ≠ g.2.2)
    (u₁ u₂ : α → Gate EdgeSpace) (S : Finset V)
    (hagree : ∀ id ∈ (backCone l S).2, u₁ id = u₂ id)
    (O : Mat (Config V)) (hO : SupportedOn S O) :
    conjGateList (l.map fun g => (g.2, u₁ g.1)) O =
      conjGateList (l.map fun g => (g.2, u₂ g.1)) O ∧
    SupportedOn (backCone l S).1 (conjGateList (l.map fun g => (g.2, u₁ g.1)) O) := by
  induction l with
  | nil => exact ⟨rfl, hO⟩
  | cons g rest ih =>
    have hpg : g.2.1 ≠ g.2.2 := hprop g List.mem_cons_self
    have hpr : ∀ g' ∈ rest, g'.2.1 ≠ g'.2.2 := fun g' hg' => hprop g' (List.mem_cons_of_mem g hg')
    have hsub : (backCone rest S).2 ⊆ (backCone (g :: rest) S).2 := by
      simp only [backCone]; split_ifs
      · exact subset_insert _ _
      · exact subset_rfl
    obtain ⟨heq, hsupp⟩ := ih hpr (fun id hid => hagree id (hsub hid))
    simp only [List.map_cons, conjGateList, backCone]
    split_ifs with hhit
    · have hu : u₁ g.1 = u₂ g.1 := by
        apply hagree; simp only [backCone, if_pos hhit]; exact mem_insert_self _ _
      rw [hu, heq]
      refine ⟨rfl, ?_⟩
      rw [← heq, ← hu]
      exact conjGate2_supportedOn hsupp hpg (u₁ g.1)
        (fun x hx => mem_insert_of_mem (mem_insert_of_mem hx))
        (fun _ => ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩)
    · push_neg at hhit
      rw [← heq]
      have hd1 := conjGate2_disjoint hsupp hpg hhit.1 hhit.2 (u₁ g.1)
      have hd2 := conjGate2_disjoint hsupp hpg hhit.1 hhit.2 (u₂ g.1)
      rw [hd1, hd2]
      exact ⟨rfl, hsupp⟩

theorem applyGateList_filter_set_one {α V : Type} [DecidableEq V]
    (l : List (α × (V × V))) (p : α → Bool) (u : α → Gate EdgeSpace) (ψ : Config V → ℂ) :
    applyGateList (l.map fun g => (g.2, if p g.1 then u g.1 else 1)) ψ =
      applyGateList ((l.filter fun g => p g.1).map fun g => (g.2, u g.1)) ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, List.filter_cons, applyGateList]
    cases hpg : p g.1
    · simp only [Bool.false_eq_true, ↓reduceIte, applyGate2_one]
      exact ih ψ
    · simp only [↓reduceIte, List.map_cons, applyGateList]
      exact ih _

theorem opExpect_filter_backCone {α V : Type} [DecidableEq α] [DecidableEq V] [Fintype V]
    (l : List (α × (V × V))) (hprop : ∀ g ∈ l, g.2.1 ≠ g.2.2)
    (p : α → Bool) (u : α → Gate EdgeSpace) (S : Finset V)
    (hcover : ∀ id ∈ (backCone l S).2, p id = true)
    (ψ : Config V → ℂ) (O : Mat (Config V)) (hO : SupportedOn S O) :
    opExpect (applyGateList (l.map fun g => (g.2, u g.1)) ψ) O =
      opExpect (applyGateList ((l.filter fun g => p g.1).map fun g => (g.2, u g.1)) ψ) O := by
  rw [← applyGateList_filter_set_one l p u ψ]
  rw [opExpect_applyGateList, opExpect_applyGateList]
  · rw [(conjGateList_eq_of_backCone l hprop u (fun id => if p id then u id else 1) S
      (fun id hid => by simp [hcover id hid]) O hO).1]
  · intro q hq; simp only [List.mem_map] at hq
    obtain ⟨g, hg, rfl⟩ := hq; exact hprop g hg
  · intro q hq; simp only [List.mem_map] at hq
    obtain ⟨g, hg, rfl⟩ := hq; exact hprop g hg

/-- If `p` is upward-closed along `l` under shared qubits, all `p`-gates can be commuted
after all `¬p`-gates without changing the circuit action. -/
theorem applyGateList_split_upward {α V : Type} [DecidableEq V]
    (l : List (α × (V × V))) (hprop : ∀ g ∈ l, g.2.1 ≠ g.2.2)
    (p : α → Bool)
    (hup : l.Pairwise fun g₁ g₂ => p g₁.1 = true → shareEdge g₁.2 g₂.2 → p g₂.1 = true)
    (u : α → Gate EdgeSpace) (ψ : Config V → ℂ) :
    applyGateList (l.map fun g => (g.2, u g.1)) ψ =
      applyGateList ((l.filter fun g => p g.1).map fun g => (g.2, u g.1))
        (applyGateList ((l.filter fun g => !p g.1).map fun g => (g.2, u g.1)) ψ) := by
  have hcomm_list : ∀ (e : V × V) (U : Gate EdgeSpace) (m : List (α × (V × V))) (φ : Config V → ℂ),
      (∀ g ∈ m, ¬ shareEdge e g.2) →
      applyGateList (m.map fun g => (g.2, u g.1)) (applyGate2 e U φ) =
      applyGate2 e U (applyGateList (m.map fun g => (g.2, u g.1)) φ) := by
    intro e U m; induction m with
    | nil => intro _ _; rfl
    | cons g rs ihm =>
      intro φ hdisj
      have hd := hdisj g List.mem_cons_self
      simp only [shareEdge, not_or] at hd
      simp only [List.map_cons, applyGateList]
      rw [applyGate2_comm (Ne.symm hd.1) (Ne.symm hd.2.2.1) (Ne.symm hd.2.1) (Ne.symm hd.2.2.2)]
      exact ihm _ (fun g' hg' => hdisj g' (List.mem_cons_of_mem g hg'))
  induction l generalizing ψ with
  | nil => rfl
  | cons g rest ih =>
    rw [List.pairwise_cons] at hup
    have hpr : ∀ g' ∈ rest, g'.2.1 ≠ g'.2.2 := fun g' hg' => hprop g' (List.mem_cons_of_mem g hg')
    simp only [List.map_cons, List.filter_cons, applyGateList]
    cases hpg : p g.1
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.map_cons, applyGateList]
      exact ih hpr hup.2 (applyGate2 g.2 (u g.1) ψ)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, applyGateList]
      rw [ih hpr hup.2 (applyGate2 g.2 (u g.1) ψ)]
      refine congrArg (applyGateList ((rest.filter fun g => p g.1).map fun g => (g.2, u g.1))) ?_
      apply hcomm_list
      intro g' hg' hsh
      have hg'm := List.mem_filter.mp hg'
      have hpg' := hup.1 g' hg'm.1 hpg hsh
      simp [hpg'] at hg'm

/-! ### 2. Full circuit gate enumeration & layer lightcone bounds -/

def layerIndexed (L d : ℕ) (t : Fin d) : List (GatePos L d × (Site L × Site L)) :=
  (matchingList L (layerPhase t.1)).attach.map fun ⟨e, he⟩ =>
    (⟨t, ⟨e, (mem_matchingList_iff _ _).mp he⟩⟩, e)

def allGatesFrom (L d : ℕ) : ∀ t : ℕ, t ≤ d → List (GatePos L d × (Site L × Site L))
  | t, _ =>
    if hlt : t < d then
      layerIndexed L d ⟨t, hlt⟩ ++ allGatesFrom L d (t + 1) hlt
    else []
termination_by t => d - t

def allGates (L d : ℕ) : List (GatePos L d × (Site L × Site L)) :=
  allGatesFrom L d 0 (Nat.zero_le d)

theorem allGatesFrom_eq_nil (L d : ℕ) : allGatesFrom L d d le_rfl = [] := by
  rw [allGatesFrom, dif_neg (Nat.lt_irrefl d)]

theorem allGatesFrom_eq_cons (L d t : ℕ) (hlt : t < d) :
    allGatesFrom L d t (Nat.le_of_lt hlt) =
      layerIndexed L d ⟨t, hlt⟩ ++ allGatesFrom L d (t + 1) hlt := by
  rw [allGatesFrom, dif_pos hlt]

theorem allGatesFrom_apply {L d : ℕ} (u : CircuitSpace L d) :
    ∀ (t : ℕ) (ht : t ≤ d),
      applyGateList ((allGatesFrom L d t ht).map fun g => (g.2, u g.1))
        (circuitStateUpTo u t ht) = circuitState u
  | t, ht => by
    by_cases hlt : t < d
    · rw [allGatesFrom_eq_cons L d t hlt, List.map_append, applyGateList_append]
      have hlay : (layerIndexed L d ⟨t, hlt⟩).map (fun g => (g.2, u g.1)) =
          layerGates ⟨t, hlt⟩ u := by
        simp [layerIndexed, layerGates, List.map_map, Function.comp_def]
      rw [hlay]
      exact allGatesFrom_apply u (t + 1) hlt
    · have hte : t = d := by omega
      subst hte
      rw [allGatesFrom_eq_nil]
      rfl
termination_by t => d - t

theorem allGates_apply {L d : ℕ} (u : CircuitSpace L d) :
    applyGateList ((allGates L d).map fun g => (g.2, u g.1)) (zeroState (Site L)) =
      circuitState u :=
  allGatesFrom_apply u 0 (Nat.zero_le d)

theorem mem_allGatesFrom_iff {L d t : ℕ} (ht : t ≤ d) (g : GatePos L d) (e : Site L × Site L) :
    (g, e) ∈ allGatesFrom L d t ht ↔ t ≤ g.1.1 ∧ e = g.2.1 := by
  by_cases hlt : t < d
  · rw [allGatesFrom_eq_cons L d t hlt, List.mem_append, mem_allGatesFrom_iff hlt g e]
    simp only [layerIndexed, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      Prod.mk.injEq, mem_matchingList_iff]
    constructor
    · rintro (⟨e', he', rfl, rfl⟩ | ⟨h1, rfl⟩)
      · exact ⟨le_rfl, rfl⟩
      · exact ⟨by omega, rfl⟩
    · rintro ⟨h1, rfl⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · left; exact ⟨g.2.1, g.2.2, rfl, rfl⟩
      · right; exact ⟨hgt, rfl⟩
  · have hte : t = d := by omega
    subst hte; rw [allGatesFrom_eq_nil]
    simp
termination_by d - t

theorem allGates_mem {L d : ℕ} (g : GatePos L d) : (g, g.2.1) ∈ allGates L d :=
  (mem_allGatesFrom_iff (Nat.zero_le d) g g.2.1).mpr ⟨Nat.zero_le _, rfl⟩

theorem allGatesFrom_nodup (L d : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ d), ((allGatesFrom L d t ht).map Prod.fst).Nodup
  | t, ht => by
    by_cases hlt : t < d
    · rw [allGatesFrom_eq_cons L d t hlt, List.map_append, List.nodup_append]
      refine ⟨?_, allGatesFrom_nodup L d (t + 1) hlt, ?_⟩
      · have heq : (layerIndexed L d ⟨t, hlt⟩).map Prod.fst =
            (matchingList L (layerPhase t)).attach.map fun ⟨e, he⟩ =>
              (⟨⟨t, hlt⟩, ⟨e, (mem_matchingList_iff _ _).mp he⟩⟩ : GatePos L d) := by
          simp [layerIndexed, List.map_map, Function.comp_def]
        rw [heq]
        refine List.Nodup.map (fun ⟨e₁, _⟩ ⟨e₂, _⟩ h => ?_) (matchingList_nodup L _).attach
        have := congrArg (fun g : GatePos L d => g.2.1) h
        exact Subtype.ext this
      · intro g₁ hg₁ hg₂
        simp only [List.mem_map, layerIndexed] at hg₁
        obtain ⟨_, ⟨⟨e₁, _⟩, _, rfl⟩, rfl⟩ := hg₁
        simp only [List.mem_map] at hg₂
        obtain ⟨⟨g', e'⟩, hm, heq⟩ := hg₂
        have hge := ((mem_allGatesFrom_iff hlt g' e').mp hm).1
        have : g'.1.1 = t := congrArg (fun x : GatePos L d => x.1.1) heq
        omega
    · have hte : t = d := by omega
      subst hte; rw [allGatesFrom_eq_nil]; simp
termination_by t => d - t

theorem allGates_nodup (L d : ℕ) : ((allGates L d).map Prod.fst).Nodup :=
  allGatesFrom_nodup L d 0 (Nat.zero_le d)

theorem matchingEdge_dist_one {L : ℕ} {phase : Fin 4} {e : Site L × Site L}
    (he : e ∈ matchingSet L phase) : siteDist e.1 e.2 = 1 := by
  have ⟨hne, hs⟩ := matchingSet_proper phase he
  have hne' : e.1.1.1 ≠ e.2.1.1 ∨ e.1.2.1 ≠ e.2.2.1 := by
    by_contra h; push_neg at h
    exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  simp only [side, touch, sitePoint] at hs
  simp only [siteDist]
  omega

theorem allGates_pairwise_share {L d : ℕ} :
    ∀ (t : ℕ) (ht : t ≤ d),
      (allGatesFrom L d t ht).Pairwise fun g₁ g₂ =>
        shareEdge g₁.2 g₂.2 → g₁.1.1.1 < g₂.1.1.1
  | t, ht => by
    by_cases hlt : t < d
    · rw [allGatesFrom_eq_cons L d t hlt, List.pairwise_append]
      refine ⟨?_, allGates_pairwise_share (t + 1) hlt, ?_⟩
      · have hnd : ((layerIndexed L d ⟨t, hlt⟩).map Prod.snd).Nodup := by
          have : (layerIndexed L d ⟨t, hlt⟩).map Prod.snd = matchingList L (layerPhase t) := by
            simp [layerIndexed, List.map_map, Function.comp_def, List.attach_map_subtype_val]
          rw [this]; exact matchingList_nodup L _
        have hpw : (layerIndexed L d ⟨t, hlt⟩).Pairwise fun g₁ g₂ => g₁.2 ≠ g₂.2 :=
          List.pairwise_map.mp hnd
        refine hpw.imp_of_mem fun {g₁ g₂} hm1 hm2 hne hsh => ?_
        have hmem : ∀ g ∈ layerIndexed L d ⟨t, hlt⟩, g.2 ∈ matchingSet L (layerPhase t) := by
          intro g hg; simp only [layerIndexed, List.mem_map, List.mem_attach, true_and,
            Subtype.exists] at hg
          obtain ⟨e, he, rfl⟩ := hg; exact (mem_matchingList_iff _ _).mp he
        have hd := matchingSet_disjoint _ (hmem g₁ hm1) (hmem g₂ hm2) hne
        rcases hsh with h | h | h | h
        · exact absurd h hd.1
        · exact absurd h hd.2.1
        · exact absurd h hd.2.2.1
        · exact absurd h hd.2.2.2
      · intro g₁ hg₁ g₂ hg₂ _
        simp only [layerIndexed, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg₁
        obtain ⟨e₁, _, rfl⟩ := hg₁
        exact ((mem_allGatesFrom_iff hlt g₂.1 g₂.2).mp hg₂).1
    · have hte : t = d := by omega
      subst hte; rw [allGatesFrom_eq_nil]; simp
termination_by t => d - t

private theorem backCone_layer_step {L d : ℕ} (t : Fin d) (S : Finset (Site L)) :
    ∀ x ∈ (backCone (layerIndexed L d t) S).1,
      x ∈ S ∨ ∃ y ∈ S, siteDist x y = 1 := by
  suffices h : ∀ (m : List (GatePos L d × (Site L × Site L))),
      (m.map Prod.snd).Nodup →
      (∀ g ∈ m, g.2 ∈ matchingSet L (layerPhase t.1)) →
      ∀ x ∈ (backCone m S).1, x ∈ S ∨ ∃ y ∈ S, siteDist x y = 1 by
    apply h
    · have : (layerIndexed L d t).map Prod.snd = matchingList L (layerPhase t.1) := by
        simp [layerIndexed, List.map_map, Function.comp_def, List.attach_map_subtype_val]
      rw [this]; exact matchingList_nodup L _
    · intro g hg; simp only [layerIndexed, List.mem_map, List.mem_attach, true_and,
        Subtype.exists] at hg
      obtain ⟨e, he, rfl⟩ := hg; exact (mem_matchingList_iff _ _).mp he
  intro m; induction m with
  | nil => intro _ _ x hx; exact Or.inl hx
  | cons g rest ih =>
    intro hnd hm x hx
    rw [List.map_cons, List.nodup_cons] at hnd
    have hgm := hm g List.mem_cons_self
    have hrm := fun g' hg' => hm g' (List.mem_cons_of_mem g hg')
    have hfresh : ∀ v, (v = g.2.1 ∨ v = g.2.2) → v ∈ (backCone rest S).1 → v ∈ S := by
      intro v hv hvm
      suffices haux : ∀ (r : List (GatePos L d × (Site L × Site L))),
          (∀ g' ∈ r, v ≠ g'.2.1 ∧ v ≠ g'.2.2) → v ∈ (backCone r S).1 → v ∈ S by
        apply haux rest (fun g' hg' => ?_) hvm
        have hne : g.2 ≠ g'.2 := fun he => hnd.1 (List.mem_map.mpr ⟨g', hg', he.symm⟩)
        have hd := matchingSet_disjoint _ hgm (hrm g' hg') hne
        rcases hv with rfl | rfl
        · exact ⟨hd.1, hd.2.1⟩
        · exact ⟨hd.2.2.1, hd.2.2.2⟩
      intro r hr hvr; induction r with
      | nil => exact hvr
      | cons g' rs ihr =>
        simp only [backCone] at hvr
        have hvg := hr g' List.mem_cons_self
        split_ifs at hvr
        · simp only [mem_insert, hvg.1, hvg.2, false_or] at hvr
          exact ihr (fun g'' hg'' => hr g'' (List.mem_cons_of_mem g' hg'')) hvr
        · exact ihr (fun g'' hg'' => hr g'' (List.mem_cons_of_mem g' hg'')) hvr
    simp only [backCone] at hx
    split_ifs at hx with hhit
    · rcases mem_insert.mp hx with rfl | hx'
      · rcases hhit with h1 | h2
        · exact Or.inl (hfresh _ (Or.inl rfl) h1)
        · exact Or.inr ⟨g.2.2, hfresh _ (Or.inr rfl) h2, matchingEdge_dist_one hgm⟩
      · rcases mem_insert.mp hx' with rfl | hx''
        · rcases hhit with h1 | h2
          · exact Or.inr ⟨g.2.1, hfresh _ (Or.inl rfl) h1,
              (siteDist_symm _ _).trans (matchingEdge_dist_one hgm)⟩
          · exact Or.inl (hfresh _ (Or.inr rfl) h2)
        · exact ih hnd.2 hrm x hx''
    · exact ih hnd.2 hrm x hx

theorem backCone_allGatesFrom_dist {L d : ℕ} (S : Finset (Site L)) :
    ∀ (t : ℕ) (ht : t ≤ d) (x : Site L), x ∈ (backCone (allGatesFrom L d t ht) S).1 →
      ∃ s ∈ S, siteDist x s ≤ d - t
  | t, ht, x, hx => by
    by_cases hlt : t < d
    · rw [allGatesFrom_eq_cons L d t hlt, (backCone_append _ _ _).1] at hx
      rcases backCone_layer_step ⟨t, hlt⟩ _ x hx with h1 | ⟨y, hy, hxy⟩
      · obtain ⟨s, hs, hd⟩ := backCone_allGatesFrom_dist S (t + 1) hlt x h1
        exact ⟨s, hs, by omega⟩
      · obtain ⟨s, hs, hd⟩ := backCone_allGatesFrom_dist S (t + 1) hlt y hy
        exact ⟨s, hs, (siteDist_triangle x y s).trans (by omega)⟩
    · have hte : t = d := by omega
      subst hte; rw [allGatesFrom_eq_nil] at hx
      exact ⟨x, hx, by simp [siteDist_self]⟩
termination_by t => d - t

def artBdy {L : ℕ} (V : Finset (Site L)) : Finset (Site L) :=
  V.filter fun x => ∃ y : Site L, y ∉ V ∧ siteDist x y = 1

def nearBdy {L : ℕ} (d : ℕ) (V A : Finset (Site L)) : Finset (Site L) :=
  (artBdy V).filter fun x => ∃ a ∈ A, siteDist x a ≤ 2 * d + 1

def isTermGate {L : ℕ} (d : ℕ) (V P : Finset (Site L)) (g : GatePos L d) : Bool :=
  decide (g.2.1.1 ∈ V ∧ g.2.1.2 ∈ V ∧
    ∀ x ∈ P, d < siteDist g.2.1.1 x + g.1.1 + 1 ∧ d < siteDist g.2.1.2 x + g.1.1 + 1)

theorem backCone_exit_bdy {L d : ℕ} (V : Finset (Site L)) :
    ∀ (t : ℕ) (ht : t ≤ d) (x : Site L), x ∈ V →
      x ∈ (backCone (allGatesFrom L d t ht) Vᶜ).1 →
      ∃ w ∈ artBdy V, siteDist x w ≤ d - t
  | t, ht, x, hxV, hx => by
    by_cases hlt : t < d
    · rw [allGatesFrom_eq_cons L d t hlt, (backCone_append _ _ _).1] at hx
      rcases backCone_layer_step ⟨t, hlt⟩ _ x hx with h1 | ⟨y, hy, hxy⟩
      · obtain ⟨w, hw, hd⟩ := backCone_exit_bdy V (t + 1) hlt x hxV h1
        exact ⟨w, hw, by omega⟩
      · by_cases hyV : y ∈ V
        · obtain ⟨w, hw, hd⟩ := backCone_exit_bdy V (t + 1) hlt y hyV hy
          exact ⟨w, hw, (siteDist_triangle x y w).trans (by omega)⟩
        · exact ⟨x, mem_filter.mpr ⟨hxV, y, hyV, hxy⟩, by simp [siteDist_self]⟩
    · have hte : t = d := by omega
      subst hte; rw [allGatesFrom_eq_nil] at hx
      exact absurd hxV (mem_compl.mp hx)
termination_by t => d - t

private theorem mem_backCone_snd_imp_fst {α V : Type} [DecidableEq α] [DecidableEq V]
    (l : List (α × (V × V))) (S : Finset V) {id : α} (hid : id ∈ (backCone l S).2) :
    ∃ e, (id, e) ∈ l ∧ e.1 ∈ (backCone l S).1 ∧ e.2 ∈ (backCone l S).1 := by
  induction l with
  | nil => simp [backCone] at hid
  | cons g rest ih =>
    simp only [backCone] at hid ⊢
    split_ifs at hid ⊢
    · rcases mem_insert.mp hid with rfl | hr
      · exact ⟨g.2, List.mem_cons_self, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      · obtain ⟨e, he, h1, h2⟩ := ih hr
        exact ⟨e, List.mem_cons_of_mem g he,
          mem_insert_of_mem (mem_insert_of_mem h1), mem_insert_of_mem (mem_insert_of_mem h2)⟩
    · obtain ⟨e, he, h1, h2⟩ := ih hid
      exact ⟨e, List.mem_cons_of_mem g he, h1, h2⟩

theorem termGate_forward_closed {L d : ℕ} {V P : Finset (Site L)} {g₁ g₂ : GatePos L d}
    (ht1 : isTermGate d V P g₁ = true) (hord : g₁.1.1 < g₂.1.1)
    (hsh : shareEdge g₁.2.1 g₂.2.1) (hv1 : g₂.2.1.1 ∈ V) (hv2 : g₂.2.1.2 ∈ V) :
    isTermGate d V P g₂ = true := by
  simp only [isTermGate, decide_eq_true_eq] at ht1 ⊢
  refine ⟨hv1, hv2, fun x hx => ?_⟩
  have h1 := ht1.2.2 x hx
  have hd2 := matchingEdge_dist_one g₂.2.2
  have hd2' := (siteDist_symm _ _).trans hd2
  have haux : ∀ u v : Site L, d < siteDist u x + g₁.1.1 + 1 → siteDist u v ≤ 1 →
      d < siteDist v x + g₂.1.1 + 1 := by
    intro u v hu huv
    have htri := siteDist_triangle u v x
    omega
  rcases hsh with h | h | h | h
  · exact ⟨haux _ _ h1.1 (by rw [h, siteDist_self]; omega), haux _ _ h1.1 (by rw [h]; omega)⟩
  · exact ⟨haux _ _ h1.1 (by rw [h]; omega), haux _ _ h1.1 (by rw [h, siteDist_self]; omega)⟩
  · exact ⟨haux _ _ h1.2 (by rw [h, siteDist_self]; omega), haux _ _ h1.2 (by rw [h]; omega)⟩
  · exact ⟨haux _ _ h1.2 (by rw [h]; omega), haux _ _ h1.2 (by rw [h, siteDist_self]; omega)⟩

private theorem allGates_split_at (L d : ℕ) (t : ℕ) (ht : t ≤ d) :
    ∃ pref, allGates L d = pref ++ allGatesFrom L d t ht ∧
      ∀ g ∈ pref, g.1.1.1 < t := by
  induction t with
  | zero => exact ⟨[], rfl, fun _ h => by simp at h⟩
  | succ t ih =>
    obtain ⟨pref, heq, hlt⟩ := ih (Nat.le_of_succ_le ht)
    rw [allGatesFrom_eq_cons L d t ht] at heq
    refine ⟨pref ++ layerIndexed L d ⟨t, ht⟩, by rwa [List.append_assoc], fun g hg => ?_⟩
    rcases List.mem_append.mp hg with h1 | h2
    · exact Nat.lt_succ_of_lt (hlt g h1)
    · simp only [layerIndexed, List.mem_map, List.mem_attach, true_and, Subtype.exists] at h2
      obtain ⟨e, _, rfl⟩ := h2; exact Nat.lt_succ_self t

private theorem gate_in_allGates_imp_fst_from {L d : ℕ} (S : Finset (Site L))
    (g : GatePos L d) (hg : g ∈ (backCone (allGates L d) S).2) :
    g.2.1.1 ∈ (backCone (allGatesFrom L d g.1.1 (Nat.le_of_lt g.1.2)) S).1 ∧
    g.2.1.2 ∈ (backCone (allGatesFrom L d g.1.1 (Nat.le_of_lt g.1.2)) S).1 := by
  obtain ⟨pref, hsp, hlt⟩ := allGates_split_at L d g.1.1 (Nat.le_of_lt g.1.2)
  rw [hsp, (backCone_append _ _ _).2, mem_union] at hg
  have hnot : g ∉ (backCone pref (backCone (allGatesFrom L d g.1.1 (Nat.le_of_lt g.1.2)) S).1).2 := by
    intro hm
    obtain ⟨e, he⟩ := backCone_snd_mem_list pref _ hm
    exact Nat.lt_irrefl _ (hlt (g, e) he)
  have hg' := hg.resolve_left hnot
  obtain ⟨e, he, h1, h2⟩ := mem_backCone_snd_imp_fst _ _ hg'
  have := ((mem_allGatesFrom_iff _ g e).mp he).2
  subst this
  exact ⟨h1, h2⟩

theorem term_anc_upward_closed {L d : ℕ} (V A Ext : Finset (Site L))
    (hExt : Disjoint Ext V) :
    let P := nearBdy d V A
    let KA := (backCone (allGates L d) A).2
    let KE := (backCone (allGates L d) Ext).2
    let keep : GatePos L d → Bool := fun g => decide (g ∈ KE ∨ g ∈ KA)
    let GA : GatePos L d → Bool := fun g => isTermGate d V P g && decide (g ∈ KA)
    ∀ g₁ g₂ : GatePos L d, g₁.1.1 < g₂.1.1 → shareEdge g₁.2.1 g₂.2.1 →
      GA g₁ = true → keep g₂ = true → GA g₂ = true := by
  intro P KA KE keep GA g₁ g₂ hord hsh hg1 hk2
  simp only [GA, Bool.and_eq_true, decide_eq_true_eq] at hg1 ⊢
  obtain ⟨ht1, hka1⟩ := hg1
  have hfst1 := gate_in_allGates_imp_fst_from A g₁ hka1
  obtain ⟨a, ha, hda⟩ := backCone_allGatesFrom_dist A g₁.1.1 _ g₁.2.1.1 hfst1.1
  have ht1' := ht1
  simp only [isTermGate, decide_eq_true_eq] at ht1'
  have no_exit : ∀ v, (v = g₁.2.1.1 ∨ v = g₁.2.1.2) →
      v ∉ (backCone (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) Vᶜ).1 := by
    intro v hv hex
    have hvV : v ∈ V := hv.elim (fun h => h ▸ ht1'.1) (fun h => h ▸ ht1'.2.1)
    obtain ⟨w, hw, hdw⟩ := backCone_exit_bdy V g₂.1.1 _ v hvV hex
    have hwa : siteDist w a ≤ 2 * d + 1 := by
      have h1 := siteDist_triangle w v a
      have h2 := siteDist_triangle v g₁.2.1.1 a
      have h3 : siteDist v g₁.2.1.1 ≤ 1 := by
        rcases hv with rfl | rfl
        · simp [siteDist_self]
        · exact ((siteDist_symm _ _).trans (matchingEdge_dist_one g₁.2.2)).le
      have h4 := siteDist_symm w v
      omega
    have hwP : w ∈ P := mem_filter.mpr ⟨hw, a, ha, hwa⟩
    have hgt : d < siteDist v w + g₁.1.1 + 1 :=
      hv.elim (fun h => h ▸ (ht1'.2.2 w hwP).1) (fun h => h ▸ (ht1'.2.2 w hwP).2)
    omega
  have hg2_in_V : g₂.2.1.1 ∈ V ∧ g₂.2.1.2 ∈ V := by
    -- If either endpoint of `g₂` is outside `V`, then both endpoints are in `backCone (allGatesFrom g₂.1) Vᶜ`.
    have hadd : ∀ u, (u = g₂.2.1.1 ∨ u = g₂.2.1.2) →
        g₂.2.1.1 ∈ (backCone (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) {u}).1 ∧
        g₂.2.1.2 ∈ (backCone (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) {u}).1 := by
      intro u hu
      have hm : g₂ ∈ (backCone (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) {u}).2 := by
        rw [allGatesFrom_eq_cons L d g₂.1.1 g₂.1.2, (backCone_append _ _ _).2, mem_union]
        left
        have hu' : u ∈ (backCone (allGatesFrom L d (g₂.1.1 + 1) g₂.1.2) {u}).1 :=
          backCone_subset_fst _ _ (mem_singleton_self u)
        suffices h : ∀ (m : List (GatePos L d × (Site L × Site L))) (S : Finset (Site L)),
            (g₂, g₂.2.1) ∈ m → (g₂.2.1.1 ∈ S ∨ g₂.2.1.2 ∈ S) → g₂ ∈ (backCone m S).2 by
          apply h _ _ ?_ (hu.elim (fun h => Or.inl (h ▸ hu')) (fun h => Or.inr (h ▸ hu')))
          simp only [layerIndexed, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨g₂.2.1, (mem_matchingList_iff _ _).mpr g₂.2.2, rfl⟩
        intro m S hm hs; induction m with
        | nil => simp at hm
        | cons g rs ihm =>
          simp only [backCone]
          rcases List.mem_cons.mp hm with rfl | hr
          · have hs' : g₂.2.1.1 ∈ (backCone rs S).1 ∨ g₂.2.1.2 ∈ (backCone rs S).1 :=
              hs.elim (fun a => Or.inl (backCone_subset_fst _ _ a))
                (fun a => Or.inr (backCone_subset_fst _ _ a))
            rw [if_pos hs']; exact mem_insert_self _ _
          · split_ifs
            · exact mem_insert_of_mem (ihm hr)
            · exact ihm hr
      obtain ⟨e, he, h1, h2⟩ := mem_backCone_snd_imp_fst _ _ hm
      have := ((mem_allGatesFrom_iff _ g₂ e).mp he).2
      subst this; exact ⟨h1, h2⟩
    constructor
    · refine not_not.mp fun hout => ?_
      have hsub : ({g₂.2.1.1} : Finset (Site L)) ⊆ Vᶜ := singleton_subset_iff.mpr (mem_compl.mpr hout)
      have hm := backCone_mono (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) hsub
      have ha' := hadd g₂.2.1.1 (Or.inl rfl)
      rcases hsh with h | h | h | h
      · exact no_exit _ (Or.inl rfl) (h ▸ hm.1 ha'.1)
      · exact no_exit _ (Or.inl rfl) (h ▸ hm.1 ha'.2)
      · exact no_exit _ (Or.inr rfl) (h ▸ hm.1 ha'.1)
      · exact no_exit _ (Or.inr rfl) (h ▸ hm.1 ha'.2)
    · refine not_not.mp fun hout => ?_
      have hsub : ({g₂.2.1.2} : Finset (Site L)) ⊆ Vᶜ := singleton_subset_iff.mpr (mem_compl.mpr hout)
      have hm := backCone_mono (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) hsub
      have ha' := hadd g₂.2.1.2 (Or.inr rfl)
      rcases hsh with h | h | h | h
      · exact no_exit _ (Or.inl rfl) (h ▸ hm.1 ha'.1)
      · exact no_exit _ (Or.inl rfl) (h ▸ hm.1 ha'.2)
      · exact no_exit _ (Or.inr rfl) (h ▸ hm.1 ha'.1)
      · exact no_exit _ (Or.inr rfl) (h ▸ hm.1 ha'.2)
  refine ⟨termGate_forward_closed ht1 hord hsh hg2_in_V.1 hg2_in_V.2, ?_⟩
  simp only [keep, decide_eq_true_eq] at hk2
  refine hk2.resolve_left fun hke2 => ?_
  have hsub : Ext ⊆ Vᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hExt hx)
  have hm := backCone_mono (allGatesFrom L d g₂.1.1 (Nat.le_of_lt g₂.1.2)) hsub
  have hf2 := gate_in_allGates_imp_fst_from Ext g₂ hke2
  rcases hsh with h | h | h | h
  · exact no_exit _ (Or.inl rfl) (h ▸ hm.1 hf2.1)
  · exact no_exit _ (Or.inl rfl) (h ▸ hm.1 hf2.2)
  · exact no_exit _ (Or.inr rfl) (h ▸ hm.1 hf2.1)
  · exact no_exit _ (Or.inr rfl) (h ▸ hm.1 hf2.2)

/-! ### 3. Marginal Born probabilities, uniform bits, and partial Walsh inversion -/

/-- Uniform probability measure on Boolean configurations `I → Bool`. -/
def uniformBits (I : Type) [Fintype I] [DecidableEq I] : Measure (I → Bool) :=
  ∑ z : I → Bool, ((2 : ENNReal) ^ Fintype.card I)⁻¹ • Measure.dirac z

instance uniformBits_isProb (I : Type) [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (uniformBits I) := by
  constructor
  rw [uniformBits, Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num))

theorem integral_uniformBits {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → ℝ) :
    (∫ z, f z ∂uniformBits I) = (∑ z : I → Bool, f z) / (2 : ℝ) ^ Fintype.card I := by
  have hint : ∀ z ∈ (univ : Finset (I → Bool)),
      Integrable f (((2 : ENNReal) ^ Fintype.card I)⁻¹ • Measure.dirac z) := by
    intro z _
    exact integrable_dirac.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))
  rw [uniformBits, integral_finset_sum_measure hint]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

theorem uniformBits_invertBit_preserving {I : Type} [DecidableEq I] [Fintype I] (i : I) :
    MeasurePreserving (fun z : I → Bool => invertBit z i) (uniformBits I) (uniformBits I) := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  simp only [uniformBits, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul]
  let hbij : Equiv.Perm (I → Bool) :=
    { toFun := fun z => invertBit z i
      invFun := fun z => invertBit z i
      left_inv := fun z => by funext j; by_cases h : j = i <;> simp [invertBit, h]
      right_inv := fun z => by funext j; by_cases h : j = i <;> simp [invertBit, h] }
  have hsc := Equiv.sum_comp hbij (fun z => (2 ^ Fintype.card I)⁻¹ * Measure.dirac z ((fun w => invertBit w i) ⁻¹' s))
  rw [← hsc]
  apply sum_congr rfl; intro z _
  congr 1
  rw [Measure.dirac_apply' _ (hs.preimage (measurable_of_countable _)),
    Measure.dirac_apply' _ hs]
  have : hbij z ∈ (fun w => invertBit w i) ⁻¹' s ↔ z ∈ s := by
    simp only [Set.mem_preimage, hbij, Equiv.coe_fn_mk]
    have := hbij.left_inv z; simp [hbij] at this; rw [this]
  by_cases hz : z ∈ s <;> simp [hz, this]

/-- Marginal Born distribution of `circuitState u` on a subset `Y ⊆ Site L`. -/
def marginalBorn {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d)
    (y : ↥Y → Bool) : ℝ :=
  ∑ c : Config (Site L), if ∀ i : ↥Y, qubitToBit (c i.1) = y i then ‖circuitState u c‖ ^ 2 else 0

theorem marginalBorn_nonneg {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d)
    (y : ↥Y → Bool) : 0 ≤ marginalBorn Y u y :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem marginalBorn_sum_one {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d) :
    ∑ y : ↥Y → Bool, marginalBorn Y u y = 1 := by
  unfold marginalBorn
  rw [Finset.sum_comm]
  have h1 : ∀ c : Config (Site L),
      (∑ y : ↥Y → Bool, if ∀ i : ↥Y, qubitToBit (c i.1) = y i then ‖circuitState u c‖ ^ 2 else 0) =
      ‖circuitState u c‖ ^ 2 := by
    intro c
    rw [Finset.sum_eq_single (fun i : ↥Y => qubitToBit (c i.1))]
    · simp
    · intro y _ hy; rw [if_neg (fun h => hy (funext h).symm)]
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl (fun c _ => h1 c)]
  exact circuitState_norm_sq u

theorem marginalBorn_continuous {L d : ℕ} (Y : Finset (Site L)) (y : ↥Y → Bool) :
    Continuous (fun u : CircuitSpace L d => marginalBorn Y u y) := by
  refine continuous_finset_sum _ fun c _ => ?_
  split_ifs
  · exact (circuitState_continuous c).norm.pow 2
  · exact continuous_const

/-- Diagonal projector onto `z` on `Ext` multiplied by `Z_S`. -/
def projExtZMat {V : Type} [DecidableEq V] (Ext : Finset V) (z : ↥Ext → Bool) (S : Finset V) :
    Mat (Config V) := by
  classical
  exact Matrix.of fun x y =>
    if x = y ∧ ∀ i : ↥Ext, qubitToBit (x i.1) = z i then
      ((∏ v ∈ S, signBit (qubitToBit (x v)) : ℝ) : ℂ) else 0

theorem projExtZMat_supportedOn {V : Type} [DecidableEq V]
    (Ext : Finset V) (z : ↥Ext → Bool) (S : Finset V) :
    SupportedOn (Ext ∪ S) (projExtZMat Ext z S) := by
  constructor
  · intro x y ⟨v, _, hvne⟩
    have hne : x ≠ y := fun h => hvne (h ▸ rfl)
    simp [projExtZMat, hne]
  · intro x₁ x₂ y₁ y₂ hEq hOut
    classical
    simp only [projExtZMat, Matrix.of_apply]
    have hiff1 : x₁ = y₁ ↔ x₂ = y₂ := by
      constructor <;> intro h <;> funext v <;> by_cases hv : v ∈ Ext ∪ S
      · rw [← (hEq v hv).1, ← (hEq v hv).2, h]
      · exact (hOut v hv).2
      · rw [(hEq v hv).1, (hEq v hv).2, h]
      · exact (hOut v hv).1
    have hiff2 : (∀ i : ↥Ext, qubitToBit (x₁ i.1) = z i) ↔
        (∀ i : ↥Ext, qubitToBit (x₂ i.1) = z i) := by
      constructor <;> intro h i
      · rw [← (hEq i.1 (mem_union_left S i.2)).1]; exact h i
      · rw [(hEq i.1 (mem_union_left S i.2)).1]; exact h i
    have hprod : (∏ v ∈ S, signBit (qubitToBit (x₁ v))) =
        ∏ v ∈ S, signBit (qubitToBit (x₂ v)) :=
      prod_congr rfl fun v hv => by rw [(hEq v (mem_union_right Ext hv)).1]
    rw [hprod]
    exact if_congr (and_congr hiff1 hiff2) rfl rfl

theorem opExpect_projExtZMat {V : Type} [DecidableEq V] [Fintype V]
    (ψ : Config V → ℂ) (Ext : Finset V) (z : ↥Ext → Bool) (S : Finset V) :
    (opExpect ψ (projExtZMat Ext z S)).re =
      ∑ c : Config V, if ∀ i : ↥Ext, qubitToBit (c i.1) = z i then
        ‖ψ c‖ ^ 2 * ∏ v ∈ S, signBit (qubitToBit (c v)) else 0 := by
  simp only [opExpect, dotProduct, Pi.star_apply, Matrix.mulVec, projExtZMat, Finset.mul_sum,
    Complex.re_sum]
  apply sum_congr rfl; intro x _
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.of_apply, true_and]
    split_ifs
    · have hc : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hrearr : star (ψ x) * (↑(∏ v ∈ S, signBit (qubitToBit (x v))) * ψ x) =
          (star (ψ x) * ψ x) * ↑(∏ v ∈ S, signBit (qubitToBit (x v))) := by ring
      rw [hrearr, hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp
  · intro y _ hy; simp [Matrix.of_apply, hy.symm]
  · intro h; exact absurd (mem_univ _) h

/-- Split a Boolean configuration `I → Bool` into `Ext` and `I \ Ext`, then invert Walsh on `Ext`. -/
theorem partial_walsh_sum {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d)
    (Vall : Finset (Site L)) (Fam : Finset (Finset ↥Y))
    (hFam : ∀ S ∈ Fam, Disjoint S (univ.filter fun i : ↥Y => i.1 ∉ Vall))
    (z : ↥Y → Bool) :
    let ExtI : Finset ↥Y := univ.filter fun i : ↥Y => i.1 ∉ Vall
    let Ext : Finset (Site L) := Y.filter fun x => x ∉ Vall
    let zExt : ↥Ext → Bool := fun x => z ⟨x.1, (mem_filter.mp x.2).1⟩
    (∑ S : Finset ↥Y, if S \ ExtI ∈ Fam then
        signedWalsh (marginalBorn Y u) z S else 0) =
      (2 : ℝ) ^ ExtI.card * ∑ Sin ∈ Fam,
        (opExpect (circuitState u) (projExtZMat Ext zExt (Sin.image Subtype.val))).re *
          character z Sin := by
  intro ExtI Ext zExt
  have hwalsh : ∀ S : Finset ↥Y,
      walsh (marginalBorn Y u) S =
      ∑ c : Config (Site L), ‖circuitState u c‖ ^ 2 * ∏ i ∈ S, signBit (qubitToBit (c i.1)) := by
    intro S; unfold walsh marginalBorn
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro c _
    rw [Finset.sum_eq_single (fun i : ↥Y => qubitToBit (c i.1))]
    · simp [character]
    · intro y _ hy
      rw [ite_mul, zero_mul, if_neg (fun h => hy (funext h).symm)]
    · intro h; exact absurd (mem_univ _) h
  have hsplit : (∑ S : Finset ↥Y, if S \ ExtI ∈ Fam then
        signedWalsh (marginalBorn Y u) z S else 0) =
      ∑ Sin ∈ Fam, ∑ Se ∈ ExtI.powerset,
        signedWalsh (marginalBorn Y u) z (Se ∪ Sin) := by
    rw [← Finset.sum_filter, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun p => p.2 ∪ p.1) (fun S => (S \ ExtI, S ∩ ExtI)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨Sin, Se⟩ hp
      obtain ⟨hSin, hSe⟩ := mem_product.mp hp
      have hSe' := mem_powerset.mp hSe
      have hd := hFam Sin hSin
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hsd : (Se ∪ Sin) \ ExtI = Sin := by
        ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_left (fun hs => hx (hSe' hs)),
          fun hx => ⟨Or.inr hx, disjoint_left.mp hd hx⟩⟩
      rwa [hsd]
    · intro S hS
      exact mem_product.mpr ⟨(mem_filter.mp hS).2, mem_powerset.mpr inter_subset_right⟩
    · rintro ⟨Sin, Se⟩ hp
      obtain ⟨hSin, hSe⟩ := mem_product.mp hp
      have hSe' := mem_powerset.mp hSe
      have hd := hFam Sin hSin
      apply Prod.ext
      · ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_left (fun hs => hx (hSe' hs)),
          fun hx => ⟨Or.inr hx, disjoint_left.mp hd hx⟩⟩
      · ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h, hx⟩ => h.resolve_right (fun hs => disjoint_left.mp hd hs hx),
          fun hx => ⟨Or.inl hx, hSe' hx⟩⟩
    · intro S _; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rintro ⟨Sin, Se⟩ _; rfl
  rw [hsplit, Finset.mul_sum]
  apply sum_congr rfl; intro Sin hSin
  rw [opExpect_projExtZMat, Finset.sum_mul, Finset.mul_sum]
  have hdisj : ∀ Se ∈ ExtI.powerset, Disjoint Se Sin := fun _ hSe =>
    (disjoint_of_subset_left (mem_powerset.mp hSe) (hFam Sin hSin).symm)
  have h1 : ∀ Se ∈ ExtI.powerset,
      signedWalsh (marginalBorn Y u) z (Se ∪ Sin) =
      ∑ c : Config (Site L),
        (∏ i ∈ Se, signBit (qubitToBit (c i.1)) * signBit (z i)) *
        (‖circuitState u c‖ ^ 2 * (∏ i ∈ Sin, signBit (qubitToBit (c i.1))) * character z Sin) := by
    intro Se hSe
    have hd := hdisj Se hSe
    rw [signedWalsh, hwalsh, character, Finset.prod_union hd, Finset.sum_mul]
    apply sum_congr rfl; intro c _
    rw [Finset.prod_union hd, Finset.prod_mul_distrib, character]
    ring
  rw [sum_congr rfl h1, Finset.sum_comm]
  apply sum_congr rfl; intro c _
  rw [← Finset.sum_mul]
  have horth : (∑ Se ∈ ExtI.powerset, ∏ i ∈ Se, signBit (qubitToBit (c i.1)) * signBit (z i)) =
      if ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i then (2 : ℝ) ^ ExtI.card else 0 := by
    rw [← Finset.prod_one_add]
    by_cases hm : ∀ i : ↥Ext, qubitToBit (c i.1) = zExt i
    · rw [if_pos hm]
      have hterm : ∀ i ∈ ExtI, (1 : ℝ) + signBit (qubitToBit (c i.1)) * signBit (z i) = 2 := by
        intro i hi
        have hx : i.1 ∈ Ext := mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩
        have heq : qubitToBit (c i.1) = z i := hm ⟨i.1, hx⟩
        rw [heq]; cases z i <;> norm_num [signBit]
      rw [prod_congr rfl hterm, prod_const]
    · rw [if_neg hm]
      push_neg at hm
      obtain ⟨⟨x, hx⟩, hne⟩ := hm
      have hx' := mem_filter.mp hx
      apply Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ ⟨x, hx'.1⟩, hx'.2⟩)
      cases h1 : qubitToBit (c x) <;> cases h2 : z ⟨x, hx'.1⟩ <;> simp_all [signBit, zExt]
  rw [horth]
  have himg : (∏ v ∈ Sin.image Subtype.val, signBit (qubitToBit (c v))) =
      ∏ i ∈ Sin, signBit (qubitToBit (c i.1)) :=
    Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)
  rw [himg]
  split_ifs <;> ring

/-- Split `uniformBits ↥Y` into exterior `Ext` and interior `In` bits for the `L¹` norm. -/
theorem avgNorm_partial_walsh {L d : ℕ} (Y Vall : Finset (Site L)) (u : CircuitSpace L d)
    (FamIn : Finset (Finset ↥(Y.filter fun x => x ∈ Vall))) :
    let ExtI : Finset ↥Y := univ.filter fun i : ↥Y => i.1 ∉ Vall
    let Ext : Finset (Site L) := Y.filter fun x => x ∉ Vall
    let In : Finset (Site L) := Y.filter fun x => x ∈ Vall
    let liftIn : ↥In → ↥Y := fun i => ⟨i.1, (mem_filter.mp i.2).1⟩
    let Fam : Finset (Finset ↥Y) := FamIn.image (Finset.image liftIn)
    (∫ z : ↥Y → Bool,
      |∑ S : Finset ↥Y, if S \ ExtI ∈ Fam then
        signedWalsh (marginalBorn Y u) z S else 0| ∂uniformBits ↥Y) =
    ∑ zExt : ↥Ext → Bool, ∫ zIn : ↥In → Bool,
      |∑ Sin ∈ FamIn,
        (opExpect (circuitState u) (projExtZMat Ext zExt (Sin.image Subtype.val))).re *
          character zIn Sin| ∂uniformBits ↥In := by
  intro ExtI Ext In liftIn Fam
  have hlift_inj : Function.Injective liftIn := fun a b h =>
    Subtype.ext (by exact congrArg (fun y : ↥Y => y.1) h)
  have hFam : ∀ S ∈ Fam, Disjoint S ExtI := by
    intro S hS
    obtain ⟨Sin, _, rfl⟩ := mem_image.mp hS
    refine disjoint_left.mpr fun y hy1 hy2 => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy1
    exact (mem_filter.mp hy2).2 (mem_filter.mp a.2).2
  have hpt : ∀ z : ↥Y → Bool,
      |∑ S : Finset ↥Y, if S \ ExtI ∈ Fam then signedWalsh (marginalBorn Y u) z S else 0| =
      (2 : ℝ) ^ ExtI.card * |∑ Sin ∈ Fam,
        (opExpect (circuitState u) (projExtZMat Ext (fun x => z ⟨x.1, (mem_filter.mp x.2).1⟩)
          (Sin.image Subtype.val))).re * character z Sin| := by
    intro z
    rw [partial_walsh_sum Y u Vall Fam hFam z, abs_mul,
      abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ ExtI.card by positivity)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [integral_uniformBits, ← Finset.mul_sum]
  let eqv : (↥Y → Bool) ≃ ((↥Ext → Bool) × (↥In → Bool)) :=
    { toFun := fun z =>
        (fun x => z ⟨x.1, (mem_filter.mp x.2).1⟩, fun x => z ⟨x.1, (mem_filter.mp x.2).1⟩)
      invFun := fun p y =>
        if h : y.1 ∈ Vall then p.2 ⟨y.1, mem_filter.mpr ⟨y.2, h⟩⟩
        else p.1 ⟨y.1, mem_filter.mpr ⟨y.2, h⟩⟩
      left_inv := fun z => by funext y; by_cases h : y.1 ∈ Vall <;> simp [h]
      right_inv := fun ⟨ze, zi⟩ => by
        apply Prod.ext <;> funext ⟨x, hx⟩
        · simp [(mem_filter.mp hx).2]
        · simp [(mem_filter.mp hx).2] }
  have hcard : Fintype.card ↥Y = ExtI.card + Fintype.card ↥In := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have hE : ExtI.card = Ext.card :=
      Finset.card_bij (fun i _ => i.1) (fun i hi => mem_filter.mpr ⟨i.2, (mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (mem_filter.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩)
    rw [hE, add_comm]
    exact (Finset.filter_card_add_filter_neg_card_eq_card (s := Y) (fun x => x ∈ Vall)).symm
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [integral_uniformBits, ← Finset.sum_div, hcard, pow_add]
  have hpos : (2 : ℝ) ^ ExtI.card ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpos]
  congr 1; apply sum_congr rfl; intro zExt _
  apply sum_congr rfl; intro zIn _
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective hlift_inj h)]
  apply sum_congr rfl; intro Sin _
  have he1 : (fun x : ↥Ext => eqv.symm (zExt, zIn) ⟨x.1, (mem_filter.mp x.2).1⟩) = zExt := by
    funext ⟨x, hx⟩; simp [eqv, (mem_filter.mp hx).2]
  have he2 : (Sin.image liftIn).image Subtype.val = Sin.image Subtype.val := by
    rw [Finset.image_image]; rfl
  have he3 : character (eqv.symm (zExt, zIn)) (Sin.image liftIn) = character zIn Sin := by
    rw [character, Finset.prod_image (fun _ _ _ _ h => hlift_inj h), character]
    apply prod_congr rfl; intro ⟨x, hx⟩ _
    simp [eqv, liftIn, (mem_filter.mp hx).2]
  rw [he1, he2, he3]

theorem signedWalsh_flipLaw {L d : ℕ} (Y : Finset (Site L)) :
    FlipLaw ((circuitMeasure L d).prod (uniformBits ↥Y))
      (fun u : CircuitSpace L d × (↥Y → Bool) => signedWalsh (marginalBorn Y u.1) u.2) := by
  refine ⟨fun S => ⟨?_, (Fintype.card (↥Y → Bool) : ℝ), fun ⟨u, z⟩ => ?_⟩, fun i => ?_⟩
  · have hm1 : Measurable (fun u : CircuitSpace L d × (↥Y → Bool) =>
        walsh (marginalBorn Y u.1) S) := by
      refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ measurable_const
      exact (marginalBorn_continuous Y y).measurable.comp measurable_fst
    exact hm1.mul ((measurable_of_countable (fun z : ↥Y → Bool => character z S)).comp measurable_snd)
  · rw [signedWalsh, abs_mul]
    have hc : |character z S| = 1 := by
      rw [character, Finset.abs_prod]
      exact Finset.prod_eq_one fun j _ => by cases z j <;> simp [signBit]
    have hw : |walsh (marginalBorn Y u) S| ≤ 1 := by
      rw [walsh]
      calc |∑ y, marginalBorn Y u y * character y S|
          ≤ ∑ y, |marginalBorn Y u y * character y S| := abs_sum_le_sum_abs _ _
        _ = ∑ y, marginalBorn Y u y := sum_congr rfl fun y _ => by
            rw [abs_mul, abs_of_nonneg (marginalBorn_nonneg Y u y), character, Finset.abs_prod,
              Finset.prod_eq_one (fun j _ => by cases y j <;> simp [signBit]), mul_one]
        _ = 1 := marginalBorn_sum_one Y u
    rw [hc, mul_one]
    exact hw.trans (by exact_mod_cast Fintype.card_pos (α := ↥Y → Bool))
  · refine ⟨fun u => (u.1, invertBit u.2 i),
      (MeasurePreserving.id _).prod (uniformBits_invertBit_preserving i), fun ⟨u, z⟩ S => ?_⟩
    simp only [signedWalsh, character_flip, mul_assoc]

/-! ### 4. Weighted exterior measure and independent-padding gate splitting -/

/-- Joint probability measure on `Ω × E` with density `q u e` on each finite fiber `e : E`. -/
def weightedExtMeasure {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype E]
    (μ : Measure Ω) (q : Ω → E → ℝ) : Measure (Ω × E) :=
  ∑ e : E, (μ.withDensity fun u => ENNReal.ofReal (q u e)).map (fun u => (u, e))

theorem weightedExtMeasure_isProb {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype E] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Ω → E → ℝ}
    (hm : ∀ e, Measurable (fun u => q u e)) (hnn : ∀ u e, 0 ≤ q u e)
    (hsum : ∀ u, ∑ e, q u e = 1) :
    IsProbabilityMeasure (weightedExtMeasure μ q) := by
  constructor
  rw [weightedExtMeasure, Measure.finset_sum_apply]
  have h1 : ∀ e : E, ((μ.withDensity fun u => ENNReal.ofReal (q u e)).map (fun u => (u, e))) Set.univ =
      ∫⁻ u, ENNReal.ofReal (q u e) ∂μ := by
    intro e
    have hme : Measurable (fun u : Ω => (u, e)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hme MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [sum_congr rfl (fun e _ => h1 e), ← lintegral_finset_sum _ (fun e _ => (hm e).ennreal_ofReal)]
  have h2 : ∀ u, (∑ e : E, ENNReal.ofReal (q u e)) = 1 := by
    intro u; rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => hnn u e), hsum u, ENNReal.ofReal_one]
  simp_rw [h2, lintegral_one, measure_univ]

theorem integral_weightedExtMeasure {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype E] {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Ω → E → ℝ}
    (hm : ∀ e, Measurable (fun u => q u e)) (hnn : ∀ u e, 0 ≤ q u e)
    {f : Ω × E → ℝ} (hf : Integrable f (weightedExtMeasure μ q)) :
    (∫ ξ, f ξ ∂weightedExtMeasure μ q) = ∑ e : E, ∫ u, q u e * f (u, e) ∂μ := by
  have hint_e : ∀ e ∈ (univ : Finset E), Integrable f
      ((μ.withDensity fun u => ENNReal.ofReal (q u e)).map (fun u => (u, e))) := fun e _ =>
    hf.mono_measure (by
      rw [weightedExtMeasure]
      exact Measure.le_iff'.mpr fun s => by
        rw [Measure.finset_sum_apply]
        exact Finset.single_le_sum
          (f := fun e' : E => ((μ.withDensity fun u => ENNReal.ofReal (q u e')).map (fun u => (u, e'))) s)
          (fun _ _ => zero_le _) (mem_univ e))
  rw [weightedExtMeasure, integral_finset_sum_measure hint_e]
  apply sum_congr rfl; intro e _
  have hme : Measurable (fun u : Ω => (u, e)) := measurable_id.prodMk measurable_const
  rw [integral_map hme.aemeasurable (hint_e e (mem_univ e)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hm e).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae; filter_upwards with u
  rw [ENNReal.toReal_ofReal (hnn u e), smul_eq_mul]

/-- Combining an independent draw on `¬ P` with a fresh draw on a `Nodup` list `lQ`
covering `Q ⊇ P` recovers the exact product Haar measure `Measure.pi`. -/
theorem measurePreserving_combine_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (lQ : List ι) (hlQ_nd : lQ.Nodup)
    (hlQ_cov : ∀ g : ι, P g → g ∈ lQ)
    (idx : ∀ g : ι, P g → Fin lQ.length) (hidx : ∀ g h, lQ[(idx g h).1] = g) :
    MeasurePreserving
      (fun q : ({g : ι // ¬ P g} → Gate EdgeSpace) × (Fin lQ.length → Gate EdgeSpace) =>
        fun g : ι => if h : P g then q.2 (idx g h) else q.1 ⟨g, h⟩)
      ((Measure.pi fun _ : {g : ι // ¬ P g} => haarGate EdgeSpace).prod
        (Measure.pi fun _ : Fin lQ.length => haarGate EdgeSpace))
      (Measure.pi fun _ : ι => haarGate EdgeSpace) := by
  let ν := haarGate EdgeSpace
  let νExt : Measure ({g : ι // ¬ P g} → Gate EdgeSpace) := Measure.pi fun _ => ν
  let νP : Measure ({g : ι // P g} → Gate EdgeSpace) := Measure.pi fun _ => ν
  let νQ : Measure (Fin lQ.length → Gate EdgeSpace) := Measure.pi fun _ => ν
  let f : ({g : ι // ¬ P g} → Gate EdgeSpace) × (Fin lQ.length → Gate EdgeSpace) →
      (ι → Gate EdgeSpace) :=
    fun q g => if h : P g then q.2 (idx g h) else q.1 ⟨g, h⟩
  have hmeas : Measurable f :=
    measurable_pi_lambda _ fun g => by
      dsimp only [f]
      by_cases h : P g
      · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_snd
      · simp only [dif_neg h]; exact (measurable_pi_apply _).comp measurable_fst
  have hidx_inj : Function.Injective (fun g : {g : ι // P g} => idx g.1 g.2) := by
    intro a b hab
    apply Subtype.ext
    rw [← hidx a.1 a.2, ← hidx b.1 b.2]
    exact congrArg (fun k : Fin lQ.length => lQ[k.1]) hab
  refine ⟨hmeas, ?_⟩
  let _ := hlQ_nd; let _ := hlQ_cov
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let A : Set ({g : ι // ¬ P g} → Gate EdgeSpace) := Set.univ.pi fun g => s g.1
  let B : Set (Fin lQ.length → Gate EdgeSpace) :=
    Set.univ.pi fun k => if h : P lQ[k.1] then s lQ[k.1] else Set.univ
  have hpre : f ⁻¹' Set.univ.pi s = A ×ˢ B := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, A, B, f]
    constructor
    · intro h
      refine ⟨fun g => by have := h g.1; rwa [dif_neg g.2] at this, fun k => ?_⟩
      by_cases hk : P lQ[k.1]
      · simp only [dif_pos hk]
        have hke : idx lQ[k.1] hk = k := by
          apply Fin.ext
          exact (List.Nodup.getElem_inj_iff hlQ_nd).mp (hidx lQ[k.1] hk)
        have := h lQ[k.1]; rwa [dif_pos hk, hke] at this
      · simp [hk]
    · rintro ⟨hu, hv⟩ g
      by_cases hg : P g
      · simp only [dif_pos hg]
        have h' := hv (idx g hg)
        rwa [hidx g hg, dif_pos hg] at h'
      · simp only [dif_neg hg]; exact hu ⟨g, hg⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let imgP : Finset (Fin lQ.length) := univ.image fun g : {g : ι // P g} => idx g.1 g.2
  have hB_prod : (∏ k : Fin lQ.length, ν (if h : P lQ[k.1] then s lQ[k.1] else Set.univ)) =
      ∏ g : {g : ι // P g}, ν (s g.1) := by
    rw [← Finset.prod_subset (subset_univ imgP)]
    · rw [Finset.prod_image (fun a _ b _ h => hidx_inj h)]
      apply prod_congr rfl; intro g _
      rw [hidx g.1 g.2, dif_pos g.2]
    · intro k _ hk
      have hnot : ¬ P lQ[k.1] := fun h => by
        apply hk; refine mem_image.mpr ⟨⟨lQ[k.1], h⟩, mem_univ _, Fin.ext ?_⟩
        exact (List.Nodup.getElem_inj_iff hlQ_nd).mp (hidx lQ[k.1] h)
      simp [hnot, ν]
  rw [hB_prod]
  have h1 : (∏ g : {g : ι // P g}, ν (s g.1)) = ∏ g ∈ univ.filter P, ν (s g) :=
    (Finset.prod_subtype (univ.filter P) (p := P) (fun g => by simp) (fun g => ν (s g))).symm
  have h2 : (∏ g : {g : ι // ¬ P g}, ν (s g.1)) = ∏ g ∈ univ.filter (fun g => ¬ P g), ν (s g) :=
    (Finset.prod_subtype (univ.filter fun g => ¬ P g) (p := fun g => ¬ P g)
      (fun g => by simp) (fun g => ν (s g))).symm
  rw [h1, h2, mul_comm, Finset.prod_filter_mul_prod_filter_not]

/-! ### 5. Single-rectangle swap mass -/

def rectTermEdges (L d : ℕ) (V P : Finset (Site L)) : List (Site L × Site L) :=
  ((allGates L d).filter fun g => isTermGate d V P g.1).map Prod.snd

def rectHeisSeq (L d : ℕ) (V P : Finset (Site L)) : ℕ → Option (Site L × Site L) :=
  fun j => (rectTermEdges L d V P).reverse[j]?

def rectUntouched (L d : ℕ) (V P : Finset (Site L)) : Finset (Site L) :=
  V.filter fun x => ∀ e ∈ rectTermEdges L d V P, x ≠ e.1 ∧ x ≠ e.2

def rectSwapMass (L d : ℕ) (V P U : Finset (Site L))
    (intOcc : Finset (Finset (Site L))) : ℝ := by
  classical
  let seq := rectHeisSeq L d V P
  let t := (rectTermEdges L d V P).length
  exact ∑ S ∈ (univ.filter fun S : Finset (Site L) =>
      S ⊆ V ∧ ∀ C ∈ intOcc, ∃ x ∈ cone (fun j => optMatching (seq j)) (C : Set (Site L)) t, x ∈ S),
    swapFlow U seq t S

end
end FinalLayer.Repaired
