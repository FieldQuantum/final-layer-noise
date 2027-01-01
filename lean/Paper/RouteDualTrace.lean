import Paper.RouteDualPaths

/-!
# SM 1366. Realizing the whole trail as one continuous path

The parameter for each edge is recorded explicitly. It is the unique
time at which the path meets that edge's midpoint. The parameters are
strictly ordered in the same order as the abstract edge list. To keep
this property under concatenation it suffices to scale the times, with
no need to change the geometric drawing.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {e f : Edge} {x y z : Plane}
  {l : List Edge} {τ : Edge → I}

structure Drawn (n : ℕ) (V : Finset Point) (γ : Path x y) (l : List Edge)
    (τ : Edge → I) : Prop where
  contacts : ∀ t, OnGrid n V (γ t) → ∃ e ∈ l, γ t = mid e
  crosses : ∀ e ∈ l, Pierces e γ (τ e)
  unique : ∀ e ∈ l, ∀ t, γ t = mid e → t = τ e
  ordered : l.Pairwise (fun a b => (τ a).val < (τ b).val)

theorem drawn_nil (h : ¬OnGrid n V x) :
    Drawn n V (Path.refl x) [] (fun _ => half) := by
  exact ⟨fun _ hg => (h hg).elim,fun _ he => (List.not_mem_nil he).elim,
    fun _ he => (List.not_mem_nil he).elim,List.Pairwise.nil⟩

def prependTime (e : Edge) (τ : Edge → I) (f : Edge) :=
  if f = e then firstTime half else nextTime (τ f)

private theorem prepend_order (hn : e ∉ l)
    (ho : l.Pairwise (fun a b => (τ a).val < (τ b).val)) :
    (e :: l).Pairwise (fun a b => (prependTime e τ a).val < (prependTime e τ b).val) := by
  have hne {a : Edge} (ha : a ∈ l) : a ≠ e := fun h => hn (h ▸ ha)
  rw [List.pairwise_cons]
  constructor
  · intro f hf
    simp only [prependTime,if_true,if_neg (hne hf),firstTime,nextTime,half]
    linarith [(τ f).property.1]
  · refine List.Pairwise.imp_of_mem ?_ ho
    intro a b ha hb hab
    simp only [prependTime,if_neg (hne ha),if_neg (hne hb),nextTime]
    linarith

theorem Drawn.avoids_other {η : Path y z} (h : Drawn n V η l τ)
    (hv : V ⊆ grid n) (hl : ∀ f ∈ l, f ∈ cut n V)
    (he : e ∈ cut n V) (hn : e ∉ l) (t : I) : η t ≠ mid e := by
  intro ht
  have hg : OnGrid n V (η t) := ht ▸ mid_on hv he
  obtain ⟨f,hf,h'⟩ := h.contacts t hg
  exact hn ((mid_injective hv (hl f hf) he (h'.symm.trans ht)) ▸ hf)

theorem DrawEdge.avoids_other {γ : Path x y} (h : DrawEdge n V e γ)
    (hv : V ⊆ grid n) (he : e ∈ cut n V) (hf : f ∈ cut n V) (hn : f ≠ e)
    (t : I) : γ t ≠ mid f := by
  intro ht
  have hg : OnGrid n V (γ t) := ht ▸ mid_on hv hf
  have h' : γ t = mid e := (h.only t hg) ▸ h.crosses.2.2.1
  exact hn (mid_injective hv hf he (ht.symm.trans h'))

theorem Drawn.prepend {γ : Path x y} {η : Path y z} (h : Drawn n V η l τ)
    (hγ : DrawEdge n V e γ) (hv : V ⊆ grid n) (hl : ∀ f ∈ l, f ∈ cut n V)
    (he : e ∈ cut n V) (hn : e ∉ l) :
    Drawn n V (γ.trans η) (e :: l) (prependTime e τ) := by
  have hne {a : Edge} (ha : a ∈ l) : a ≠ e := fun h => hn (h ▸ ha)
  refine ⟨?_,?_,?_,prepend_order hn h.ordered⟩
  · intro t ht
    rcases le_or_gt t.val (1/2) with ht'|ht'
    · obtain ⟨u,_,hu⟩ := first_eval γ η ht'
      rw [hu] at ht ⊢
      exact ⟨e,List.mem_cons_self,hγ.only u ht ▸ hγ.crosses.2.2.1⟩
    · obtain ⟨u,_,hu⟩ := next_eval γ η ht'
      rw [hu] at ht ⊢
      obtain ⟨f,hf,hf'⟩ := h.contacts u ht
      exact ⟨f,List.mem_cons_of_mem _ hf,hf'⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · rw [prependTime,if_pos rfl]
      exact hγ.crosses.first η
    · rw [prependTime,if_neg (hne hf)]
      exact (h.crosses _ hf).next γ
  · intro f hf t ht
    rcases List.mem_cons.mp hf with he'|hf
    · subst f
      rw [prependTime,if_pos rfl]
      rcases le_or_gt t.val (1/2) with h₁|h₁
      · obtain ⟨u,hu,ht'⟩ := first_eval γ η h₁
        have hg : OnGrid n V (γ u) := (ht'.symm.trans ht) ▸ mid_on hv he
        rw [hγ.only u hg] at hu
        exact Subtype.ext (by dsimp only [firstTime]; linarith)
      · obtain ⟨u,_,ht'⟩ := next_eval γ η h₁
        exact (h.avoids_other hv hl he hn u (ht'.symm.trans ht)).elim
    · rw [prependTime,if_neg (hne hf)]
      rcases le_or_gt t.val (1/2) with h₁|h₁
      · obtain ⟨u,_,ht'⟩ := first_eval γ η h₁
        exact (hγ.avoids_other hv he (hl f hf) (hne hf) u (ht'.symm.trans ht)).elim
      · obtain ⟨u,hu,ht'⟩ := next_eval γ η h₁
        rw [h.unique f hf u (ht'.symm.trans ht)] at hu
        exact Subtype.ext (by dsimp only [nextTime]; linarith)

/-- Draw a nonrepeating walk by successive path concatenation. The
empty suffix only needs an off-grid starting point. -/
theorem draw_walk {u v : Face} {s : List Face} (h : Walk (ends n V) u l s v)
    (hv : V ⊆ grid n)
    (hh : ∀ e ∈ cut n V, ∀ b, ∃ γ : Path (center (endAt n V e b)) (mid e), Half n V e b γ)
    (hn : l.Nodup) (hl : ∀ e ∈ l, e ∈ cut n V) (hu : ¬OnGrid n V (center u)) :
    ∃ (γ : Path (center u) (center v)) (τ : Edge → I), Drawn n V γ l τ := by
  induction h with
  | nil => exact ⟨_,_,drawn_nil hu⟩
  | @cons e l s u v w he _ ih =>
    have hc := hl e List.mem_cons_self
    have ht : ∀ f ∈ l, f ∈ cut n V := fun f hf => hl f (List.mem_cons_of_mem _ hf)
    obtain ⟨γ,hγ⟩ := draw_step (hh e hc) he
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨η,τ,hη⟩ := ih hnd ht hγ.target
    exact ⟨_,_,hη.prepend hγ hv ht hc hne⟩

/-- The start of a nonempty closed walk touches an actual dual edge,
hence lies off the primal graph. -/
theorem draw_closed {u : Face} {s : List Face} (h : Walk (ends n V) u l s u)
    (hv : V ⊆ grid n)
    (hh : ∀ e ∈ cut n V, ∀ b, ∃ γ : Path (center (endAt n V e b)) (mid e), Half n V e b γ)
    (hne : l ≠ []) (hn : l.Nodup) (hl : ∀ e ∈ l, e ∈ cut n V) :
    ∃ (γ : Path (center u) (center u)) (τ : Edge → I), Drawn n V γ l τ := by
  refine draw_walk h hv hh hn hl ?_
  cases h with
  | nil => exact (hne rfl).elim
  | @cons e _ _ _ _ _ he _ =>
    obtain ⟨_,hγ⟩ := draw_step (hh e (hl e List.mem_cons_self)) he
    exact hγ.source

end
end Paper.RouteDual
