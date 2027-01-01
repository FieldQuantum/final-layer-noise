import Paper.ShellCutDefs
import Paper.DepthProofHistory
import Paper.ShellCutGeometry
import Paper.CycleCircuitOrder

/-!
# The backward swap history on the retained gate layers
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellCut Paper.CycleCircuit Paper.DepthProof Paper.SwapScheduleConcrete

def reverseLayers (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence)
    (t : ℕ) : List Edge :=
  (layers σ L d V I (d-1-t)).reverse

theorem through_reverseLayers (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence) :
    through (reverseLayers σ L d V I) d = backward σ L d V I := by
  rw [through,backward,List.reverse_flatMap]
  have he : (List.range d).reverse = (List.range d).map (fun t => d-1-t) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range,List.length_range]
  rw [he,List.flatMap_map]
  rfl

theorem reverseLayers_internal (σ : ℕ → Fin 4) (L d : ℕ) (V : Box) (I : Finset Incidence)
    (t : ℕ) : Internal V.sites (reverseLayers σ L d V I t) := by
  intro e he
  obtain ⟨e',_,hk,rfl⟩ := mem_layers.mp (List.mem_reverse.mp he)
  exact hk.inside

/-- Pair condition of a positive single-gate transition, together with the
unchanged labels away from that gate. -/
private theorem positive_gate {e : Edge} {f : TestFn} {S : Labels}
    (h : 0 < gateStep e f S) :
    ∃ U : Labels, 0 < f U ∧ (e.1 ∈ U ↔ e.2 ∈ U) ∧
      (e.1 ∈ U → e.1 ∈ S ∨ e.2 ∈ S) ∧
      ∀ p, p ≠ e.1 → p ≠ e.2 → (p ∈ U ↔ p ∈ S) := by
  unfold gateStep at h
  split_ifs at h with he
  · exact ⟨S,h,he,fun hp => Or.inl hp,fun _ _ _ => Iff.rfl⟩
  by_cases hw : 0 < f (white e S)
  · refine ⟨white e S,hw,by simp [white],by simp [white],?_⟩
    intro p h₁ h₂
    simp [white,h₁,h₂]
  · refine ⟨black e S,by linarith,by simp [black],?_,?_⟩
    · intro _
      by_contra! hn
      exact he (iff_of_false hn.1 hn.2)
    · intro p h₁ h₂
      simp [black,h₁,h₂]

def SeparateGates (e f : Edge) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2



theorem reverseLayers_separate (σ : ℕ → Fin 4) (L d : ℕ) (V : Box)
    (I : Finset Incidence) (t : ℕ) :
    (reverseLayers σ L d V I t).Pairwise SeparateGates := by
  have hn : (reverseLayers σ L d V I t).Nodup :=
    List.nodup_reverse.mpr (layers_nodup _ _ _ _ _ _)
  refine List.Pairwise.imp_of_mem ?_ hn
  intro e f he hf hne
  exact layers_disjoint (List.mem_reverse.mp he) (List.mem_reverse.mp hf) hne

/-- A positive sequence of operations along a matching aligns each pair
and cannot introduce a one from a pair of zeros. -/
structure Matched (es : List Edge) (S T : Labels) : Prop where
  aligned : ∀ e ∈ es, e.1 ∈ T ↔ e.2 ∈ T
  origin : ∀ e ∈ es, e.1 ∈ T → e.1 ∈ S ∨ e.2 ∈ S
  fixed : ∀ p, (∀ e ∈ es, p ≠ e.1 ∧ p ≠ e.2) → (p ∈ T ↔ p ∈ S)

theorem matched_of_eval {es : List Edge} {S T : Labels}
    (hd : es.Pairwise SeparateGates)
    (he : 0 < evalList es (fun A => if A = T then 1 else 0) S) :
    Matched es S T := by
  induction es generalizing S with
  | nil =>
    rw [evalList] at he
    split_ifs at he with h
    · subst S
      exact ⟨by simp,by simp,fun _ _ => Iff.rfl⟩
    · exact (lt_irrefl _ he).elim
  | cons e es ih =>
    obtain ⟨hsep,ht⟩ := List.pairwise_cons.mp hd
    rw [evalList] at he
    obtain ⟨U,hu,ha,ho,hf⟩ := positive_gate he
    have h := ih ht hu
    have h₁ : e.1 ∈ T ↔ e.1 ∈ U := h.fixed _ (fun f hfe =>
      ⟨(hsep f hfe).1,(hsep f hfe).2.1⟩)
    have h₂ : e.2 ∈ T ↔ e.2 ∈ U := h.fixed _ (fun f hfe => (hsep f hfe).2.2)
    constructor
    · intro f hfe
      rcases List.mem_cons.mp hfe with rfl | hh
      · exact h₁.trans (ha.trans h₂.symm)
      · exact h.aligned f hh
    · intro f hfe hp
      rcases List.mem_cons.mp hfe with rfl | hh
      · exact ho (h₁.mp hp)
      · obtain ⟨h₁₁,h₁₂,h₂₁,h₂₂⟩ := hsep f hh
        exact (h.origin f hh hp).imp (hf _ h₁₁.symm h₂₁.symm).mp
          (hf _ h₁₂.symm h₂₂.symm).mp
    · intro p hp
      have hh := hp e List.mem_cons_self
      exact (h.fixed p (fun f hf' => hp f (List.mem_cons_of_mem _ hf'))).trans
        (hf p hh.1 hh.2)



theorem Matched.predecessor {es : List Edge} {S T : Labels} {a : Bool → ℕ}
    (h : Matched es S T) (hr : ∀ e ∈ es, Reach a e.1 e.2) {p : Point} (hp : p ∈ T) :
    ∃ q ∈ S, Reach a p q := by
  by_cases hfix : ∀ e ∈ es, p ≠ e.1 ∧ p ≠ e.2
  · exact ⟨p,(h.fixed p hfix).mp hp,Reach.refl _ _⟩
  push_neg at hfix
  obtain ⟨e,he,hp'⟩ := hfix
  have hor : p = e.1 ∨ p = e.2 := by tauto
  rcases hor with rfl | rfl
  · rcases h.origin e he hp with hl | hr'
    · exact ⟨_,hl,Reach.refl _ _⟩
    · exact ⟨_,hr',hr e he⟩
  · rcases h.origin e he ((h.aligned e he).mpr hp) with hl | hr'
    · exact ⟨_,hl,(hr e he).symm⟩
    · exact ⟨_,hr',Reach.refl _ _⟩

variable {σ : ℕ → Fin 4} {L d t n : ℕ} {V : Box} {I : Finset Incidence}
  {S : ℕ → Labels}

theorem history_matched (h : History V.sites (reverseLayers σ L d V I) n S) (ht : t < n) :
    Matched (reverseLayers σ L d V I t) (S t) (S (t+1)) := by
  have he := h.move t ht
  rw [kernel_value (reverseLayers_internal _ _ _ _ _ _) (h.inside _ ht.le)
    (h.inside _ ht)] at he
  exact matched_of_eval (reverseLayers_separate _ _ _ _ _ _) he

theorem history_aligned (h : History V.sites (reverseLayers σ L d V I) n S)
    (hV : V.sites ⊆ grid L) (ht : t < n)
    {W : Finset Point} (hw : W ⊆ active V I (remaining σ d (d-1-t+1))) :
    Aligned W (S (t+1)) (σ (d-1-t)) := by
  intro p hp hq hpar
  have he := (mem_layers_iff hV).mpr ⟨hw hp, hw hq,rfl,hpar⟩
  exact (history_matched h ht).aligned _ (List.mem_reverse.mpr he)

theorem history_predecessor (h : History V.sites (reverseLayers σ L d V I) n S)
    (hV : V.sites ⊆ grid L) (ht : t < n) {p : Point} (hp : p ∈ S (t+1)) :
    ∃ q ∈ S t, Reach (step (σ (d-1-t))) p q := by
  apply (history_matched h ht).predecessor _ hp
  rintro ⟨x,y⟩ he
  have he' := (mem_layers_iff hV).mp (List.mem_reverse.mp he)
  simp only [he'.2.2.1]
  exact fixed_reach _ _



/-- Following a one through any interval of the actual backward history
charges at most one unit in the direction updated at each step. -/
theorem history_trace {s : ℕ} (h : History V.sites (reverseLayers σ L d V I) d S)
    (hσ : Cyclic σ) (hV : V.sites ⊆ grid L) (hs : s ≤ t) (ht : t ≤ d)
    {p : Point} (hp : p ∈ S t) :
    ∃ q ∈ S s, Reach (remaining (reverseAt σ d) t s) p q := by
  induction t, hs using Nat.le_induction generalizing p with
  | base => exact ⟨p,hp,Reach.refl _ _⟩
  | succ t hs ih =>
    obtain ⟨u,hu,hr⟩ := history_predecessor h hV ht hp
    obtain ⟨q,hq,hh⟩ := ih (by omega) hu
    refine ⟨q,hq,?_⟩
    rw [remaining_add _ hs (Nat.le_succ t), remaining_step _ (Nat.lt_succ_self t),
      remaining_end,zero_add, reverseAt_eq hσ ht,add_comm]
    exact hr.trans hh

theorem history_displacement {s : ℕ} (h : History V.sites (reverseLayers σ L d V I) d S)
    (hσ : Cyclic σ) (hV : V.sites ⊆ grid L) (hs : s ≤ t) (ht : t ≤ d)
    {p : Point} (hp : p ∈ S t) :
    ∃ q ∈ S s, Reach (fun _ => d/2+1) p q := by
  obtain ⟨q,hq,hh⟩ := history_trace h hσ hV hs ht hp
  exact ⟨q,hq,hh.mono fun b =>
    ((reverseAt_cyclic hσ d).remaining_bound t s b).trans (by omega)⟩



/-- The same allowed support supplies all witnesses, for every slice of
the history. This does not select a new occupancy pattern at each step. -/
theorem history_good {J : Labels} {allowed : Labels → Prop}
    (h : History V.sites (reverseLayers σ L d V I) d S)
    (hσ : Cyclic σ) (hV : V.sites ⊆ grid L) (hg : Good d J allowed (S d)) :
    ∃ X, allowed X ∧ ∀ t ≤ d, ∀ x ∈ X \ J, ∃ y ∈ S t, Reach (fun _ => d+2) x y := by
  obtain ⟨X,hX,hw⟩ := hg
  refine ⟨X,hX,?_⟩
  intro t ht x hx
  obtain ⟨u,hu,hxu⟩ := hw x hx
  obtain ⟨y,hy,huy⟩ := history_displacement h hσ hV ht le_rfl hu
  have hr : Reach (fun _ => d/2+1) x u := hxu
  exact ⟨y,hy,(hr.trans huy).mono fun b => by simp only [Pi.add_apply]; omega⟩

theorem history_output {U : Labels}
    (h : History V.sites (reverseLayers σ L d V I) d S)
    (hσ : Cyclic σ) (hV : V.sites ⊆ grid L) (h₀ : 0 < seedPts V.sites U (S 0))
    (ht : t ≤ d) {p : Point} (hp : p ∈ S t) :
    ∃ q ∈ U, Reach (fun _ => d/2+1) p q := by
  obtain ⟨q,hq,hr⟩ := history_displacement h hσ hV (Nat.zero_le t) ht hp
  unfold seedPts at h₀
  split_ifs at h₀ with hs
  · exact ⟨q,hs hq,hr⟩
  · exact (lt_irrefl _ h₀).elim


end

end Paper.DepthGeometry
