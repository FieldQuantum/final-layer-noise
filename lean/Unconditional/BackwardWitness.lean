import Unconditional.ForwardSchedule
import Unconditional.Backward
import FinalLayer.Packing

/-! Explicit `RectanglePaths Z_* (rectSwapMass ...)` construction via deterministic
black (Type-1) and white (Type-2) witness boxes in every complete four-layer group
of the early half `[0, d / 2)` (SM Sec. III.D). -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real
noncomputable section

/-! ### 1. Exact uniform-binary trajectory unfolding of `swapFlow` -/

theorem swapFlow_nonneg {V : Type} [DecidableEq V] [Fintype V]
    (U : Finset V) (e : ℕ → Option (V × V)) (t : ℕ) (S : Finset V) :
    0 ≤ swapFlow U e t S := by
  induction t generalizing S with
  | zero => rw [swapFlow, seed_value]; split_ifs <;> positivity
  | succ t ih =>
    rw [swapFlow]
    refine sum_nonneg fun T _ => mul_nonneg (ih T) ?_
    cases e t with
    | none => simp only [optLabelWeight]; split_ifs <;> norm_num
    | some p => simp only [optLabelWeight, labelWeight, moveSwap]; split_ifs <;> norm_num

/-- Apply a list of two-site swap steps sequentially starting from a weight table `a₀`. -/
def flowFrom {V : Type} [DecidableEq V] [Fintype V] (a₀ : Finset V → ℝ) :
    List (V × V) → Finset V → ℝ
  | [] => a₀
  | e :: rest => flowFrom (fun T => ∑ S, a₀ S * labelWeight e S T) rest

private theorem flowFrom_append_singleton {V : Type} [DecidableEq V] [Fintype V]
    (a₀ : Finset V → ℝ) (prev : List (V × V)) (e : V × V) (T : Finset V) :
    flowFrom a₀ (prev ++ [e]) T = ∑ S, flowFrom a₀ prev S * labelWeight e S T := by
  induction prev generalizing a₀ with
  | nil => rfl
  | cons hd tl ih => exact ih _

private theorem swapFlow_append_eq_flowFrom {V : Type} [DecidableEq V] [Fintype V]
    (U : Finset V) (l₁ l₂ : List (V × V)) (T : Finset V) :
    swapFlow U (fun j => (l₁ ++ l₂)[j]?) (l₁.length + l₂.length) T =
      flowFrom (swapFlow U (fun j => (l₁ ++ l₂)[j]?) l₁.length) l₂ T := by
  induction l₂ using List.reverseRecOn generalizing T with
  | nil => simp [flowFrom]
  | append_singleton prev e ih =>
    have hlen : l₁.length + (prev ++ [e]).length = (l₁.length + prev.length) + 1 := by simp; omega
    rw [hlen, swapFlow, flowFrom_append_singleton]
    have hlast : (l₁ ++ (prev ++ [e]))[l₁.length + prev.length]? = some e := by
      rw [← List.append_assoc, ← List.length_append, List.getElem?_concat_length]
    rw [hlast]
    apply sum_congr rfl; intro S _
    congr 1
    rw [swapFlow_congr U (fun j => (l₁ ++ (prev ++ [e]))[j]?) (fun j => (l₁ ++ prev)[j]?)
      (l₁.length + prev.length) (fun j hj => by
        dsimp only; rw [← List.append_assoc, List.getElem?_append_left (by simpa using hj)]) S, ih S]
    congr 1; funext R
    exact swapFlow_congr U (fun j => (l₁ ++ prev)[j]?) (fun j => (l₁ ++ (prev ++ [e]))[j]?)
      l₁.length (fun j hj => by
        dsimp only; rw [List.getElem?_append_left hj, List.getElem?_append_left hj]) R

/-- One deterministic branch step of the swap chain. -/
def trajStep {V : Type} [DecidableEq V] (e : V × V) (b : Bool) (S : Finset V) : Finset V :=
  if e.1 ∈ S ↔ e.2 ∈ S then S else if b then fillEdge e S else clearEdge e S

/-- State at step `t` along an edge list `es` for initial set `S₀` and branch bits `ch`. -/
def trajState {V : Type} [DecidableEq V] (es : List (V × V)) (S₀ : Finset V)
    (ch : Fin es.length → Bool) : ℕ → Finset V
  | 0 => S₀
  | t + 1 => if h : t < es.length then trajStep es[t] (ch ⟨t, h⟩) (trajState es S₀ ch t)
             else trajState es S₀ ch t

/-- Indices of active (discordant) steps along a trajectory. -/
def activeIdx {V : Type} [DecidableEq V] (es : List (V × V)) (S₀ : Finset V)
    (ch : Fin es.length → Bool) : Finset ℕ :=
  (range es.length).filter fun t =>
    if h : t < es.length then ¬ (es[t].1 ∈ trajState es S₀ ch t ↔ es[t].2 ∈ trajState es S₀ ch t)
    else False

private theorem trajState_take_prefix {V : Type} [DecidableEq V]
    (es : List (V × V)) (S₀ : Finset V) (ch : Fin es.length → Bool)
    (k : ℕ) (hk : k ≤ es.length) :
    ∀ t ≤ k, trajState (es.take k) S₀ (fun j => ch ⟨j.1, (lt_of_lt_of_le j.2 (List.length_take_le k es)).trans_le hk⟩) t =
      trajState es S₀ ch t := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have htk : t < k := by omega
    have hte : t < es.length := by omega
    have htt : t < (es.take k).length := by rw [List.length_take]; omega
    simp only [trajState, dif_pos htt, dif_pos hte, ih htk.le, List.getElem_take]

private theorem flowFrom_eq_traj_sum {V : Type} [DecidableEq V] [Fintype V]
    (a₀ : Finset V → ℝ) (es : List (V × V)) (f : Finset V → ℝ) :
    ∑ T : Finset V, flowFrom a₀ es T * f T =
      ∑ S₀ : Finset V, ∑ ch : Fin es.length → Bool,
        a₀ S₀ * (1 / 2 : ℝ) ^ es.length * (4 / 5 : ℝ) ^ (activeIdx es S₀ ch).card *
          f (trajState es S₀ ch es.length) := by
  induction es using List.reverseRecOn generalizing f with
  | nil => simp [flowFrom, trajState, activeIdx]
  | append_singleton prev e ih =>
    have hlen : (prev ++ [e]).length = prev.length + 1 := by simp
    simp_rw [flowFrom_append_singleton, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hinner : ∀ S : Finset V, (∑ T : Finset V, flowFrom a₀ prev S * (labelWeight e S T * f T)) =
        flowFrom a₀ prev S * moveSwap e f S := fun S => by
      rw [← Finset.mul_sum, label_test]
    rw [sum_congr rfl fun S _ => hinner S, ih (moveSwap e f)]
    apply sum_congr rfl; intro S₀ _
    -- Split `ch : Fin (prev ++ [e]).length → Bool` into `(ch0, b)`
    let eSplit : (Fin prev.length → Bool) × Bool ≃ (Fin (prev ++ [e]).length → Bool) :=
      { toFun := fun ⟨ch0, b⟩ j => if h : j.1 < prev.length then ch0 ⟨j.1, h⟩ else b
        invFun := fun ch => (fun j => ch ⟨j.1, by omega⟩, ch ⟨prev.length, by omega⟩)
        left_inv := fun ⟨ch0, b⟩ => Prod.ext (funext fun j => by simp [j.2]) (by simp)
        right_inv := fun ch => funext fun ⟨j, hj⟩ => by
          by_cases h : j < prev.length
          · simp [h]
          · have hje : j = prev.length := by omega
            subst hje; simp }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
    apply sum_congr rfl; intro ch0 _
    have hpref_st : ∀ b t, t ≤ prev.length →
        trajState (prev ++ [e]) S₀ (eSplit (ch0, b)) t = trajState prev S₀ ch0 t := by
      intro b t; induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        have htp : t < prev.length := by omega
        have hta : t < (prev ++ [e]).length := by omega
        have hih : trajState (prev ++ [e]) S₀ (eSplit (ch0, b)) t = trajState prev S₀ ch0 t := iht htp.le
        simp only [trajState, dif_pos hta, dif_pos htp, hih, List.getElem_append_left htp]
        simp only [eSplit, Equiv.coe_fn_mk, dif_pos htp]
    have hact_split : ∀ b, activeIdx (prev ++ [e]) S₀ (eSplit (ch0, b)) =
        if ¬ (e.1 ∈ trajState prev S₀ ch0 prev.length ↔ e.2 ∈ trajState prev S₀ ch0 prev.length)
        then insert prev.length (activeIdx prev S₀ ch0)
        else activeIdx prev S₀ ch0 := by
      intro b; ext t
      simp only [activeIdx, hlen, mem_filter, mem_range]
      by_cases ht : t < prev.length
      · have hta : t < (prev ++ [e]).length := by omega
        have hne : t ≠ prev.length := by omega
        have hge : (prev ++ [e])[t] = prev[t] := List.getElem_append_left ht
        have hst : trajState (prev ++ [e]) S₀ (eSplit (ch0, b)) t = trajState prev S₀ ch0 t :=
          hpref_st b t ht.le
        by_cases hdiff : ¬ (e.1 ∈ trajState prev S₀ ch0 prev.length ↔ e.2 ∈ trajState prev S₀ ch0 prev.length)
        · simp [activeIdx, if_pos hdiff, ht, hta, hne, hge, hst]; omega
        · simp [activeIdx, if_neg hdiff, ht, hta, hge, hst]; omega
      · by_cases hte : t = prev.length
        · subst hte
          have hta : prev.length < (prev ++ [e]).length := by omega
          have hge : (prev ++ [e])[prev.length] = e := by simp
          have hst : trajState (prev ++ [e]) S₀ (eSplit (ch0, b)) prev.length =
              trajState prev S₀ ch0 prev.length := hpref_st b prev.length le_rfl
          by_cases hdiff : ¬ (e.1 ∈ trajState prev S₀ ch0 prev.length ↔ e.2 ∈ trajState prev S₀ ch0 prev.length)
          · simp [hdiff, hta, hge, hst]
          · simp [hdiff, hta, hge, hst, activeIdx]
        · split_ifs <;> simp [show ¬ t < prev.length + 1 by omega, show t ≠ prev.length from hte,
            ht, activeIdx]
    have hnot_mem : prev.length ∉ activeIdx prev S₀ ch0 := by simp [activeIdx]
    have hend : ∀ b, trajState (prev ++ [e]) S₀ (eSplit (ch0, b)) (prev ++ [e]).length =
        trajStep e b (trajState prev S₀ ch0 prev.length) := by
      intro b
      have hta : prev.length < (prev ++ [e]).length := by omega
      refine (congrArg (trajState (prev ++ [e]) S₀ (eSplit (ch0, b))) hlen).trans ?_
      rw [trajState, dif_pos hta, hpref_st b prev.length le_rfl]
      simp [eSplit]
    rw [Fintype.sum_bool, hend true, hend false, hact_split true, hact_split false, hlen, pow_succ]
    set S := trajState prev S₀ ch0 prev.length
    by_cases hsame : e.1 ∈ S ↔ e.2 ∈ S
    · simp only [moveSwap, trajStep, hsame, not_true_eq_false, ↓reduceIte]; ring
    · simp only [moveSwap, trajStep, hsame, not_false_eq_true, ↓reduceIte,
        card_insert_of_not_mem hnot_mem, pow_succ, Bool.false_eq_true]; ring

/-! ### 2. Single-layer support distance propagation -/

private theorem one_step_matching_mem {L : ℕ}
    (m : List (Site L × Site L)) (hdisj : m.Pairwise fun e₁ e₂ => ¬ shareEdge e₁ e₂)
    (P : ℕ → Finset (Site L))
    (hstep : ∀ k (hk : k < m.length) (y : Site L), y ∈ P (k + 1) →
      (y ∈ P k ∧ y ≠ m[k].1 ∧ y ≠ m[k].2) ∨
      ((y = m[k].1 ∨ y = m[k].2) ∧ (m[k].1 ∈ P k ∨ m[k].2 ∈ P k))) :
    ∀ y ∈ P m.length, y ∈ P 0 ∨ ∃ e ∈ m, (y = e.1 ∧ e.2 ∈ P 0) ∨ (y = e.2 ∧ e.1 ∈ P 0) := by
  induction m generalizing P with
  | nil => intro y hy; exact Or.inl hy
  | cons e rest ih =>
    rw [List.pairwise_cons] at hdisj
    intro y hy
    have hrec := ih hdisj.2 (fun k => P (k + 1)) (fun k hk z hz => hstep (k + 1) (by simpa using hk) z hz)
      y (by simpa using hy)
    rcases hrec with hy1 | ⟨e', he', ⟨rfl, h2⟩ | ⟨rfl, h1⟩⟩
    · rcases hstep 0 (by simp) y hy1 with ⟨hy0, _⟩ | ⟨rfl | rfl, h1 | h2⟩
      · exact Or.inl hy0
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨rfl, h2⟩⟩
      · exact Or.inr ⟨e, List.mem_cons_self, Or.inr ⟨rfl, h1⟩⟩
      · exact Or.inl h2
    · have hns := hdisj.1 e' he'; simp only [shareEdge, not_or] at hns
      rcases hstep 0 (by simp) e'.2 h2 with ⟨h20, _⟩ | ⟨hc, _⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', Or.inl ⟨rfl, h20⟩⟩
      · exact absurd hc (by rintro (h | h) <;> tauto)
    · have hns := hdisj.1 e' he'; simp only [shareEdge, not_or] at hns
      rcases hstep 0 (by simp) e'.1 h1 with ⟨h10, _⟩ | ⟨hc, _⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', Or.inr ⟨rfl, h10⟩⟩
      · exact absurd hc (by rintro (h | h) <;> tauto)

private theorem matching_list_pairwise_disj {L : ℕ} (ph : Fin 4) (m : List (Site L × Site L))
    (hnd : m.Nodup) (hm : ∀ e ∈ m, e ∈ matchingSet L ph) :
    m.Pairwise fun e₁ e₂ => ¬ shareEdge e₁ e₂ := by
  refine hnd.imp_of_mem fun {e₁ e₂} h1 h2 hne hsh => ?_
  have hd := matchingSet_disjoint ph (hm e₁ h1) (hm e₂ h2) hne
  rcases hsh with h | h | h | h
  · exact hd.1 h
  · exact hd.2.1 h
  · exact hd.2.2.1 h
  · exact hd.2.2.2 h

private theorem termEdges_single_layer_props {L d t : ℕ} (ht : t < d) (V P : Finset (Site L)) :
    (termEdgesRange L d V P t (t + 1)).Nodup ∧
      ∀ e ∈ termEdgesRange L d V P t (t + 1), e ∈ matchingSet L (layerPhase t) := by
  have heq : allGatesRange L d t (t + 1) = layerIndexed L d ⟨t, ht⟩ := by
    simp [allGatesRange, ht]
  have hmap : (layerIndexed L d ⟨t, ht⟩).map Prod.snd = matchingList L (layerPhase t) := by
    simp [layerIndexed, List.map_map, Function.comp_def, List.attach_map_subtype_val]
  have hsub_nd : ∀ {α : Type} (f : α → Site L × Site L) (p : α → Bool) (l : List α),
      (l.map f).Nodup → ((l.filter p).map f).Nodup := by
    intro α f p l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a rs ih =>
      intro h; rw [List.map_cons, List.nodup_cons] at h
      simp only [List.filter_cons]
      cases p a
      · exact ih h.2
      · simp only [↓reduceIte, List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by
          obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
          exact h.1 (hba ▸ List.mem_map_of_mem (List.mem_filter.mp hb).1), ih h.2⟩
  refine ⟨?_, fun e he => ?_⟩
  · rw [termEdgesRange, heq]
    exact hsub_nd Prod.snd _ _ (hmap ▸ matchingList_nodup L _)
  · obtain ⟨t', h1, h2, hms, _⟩ := (mem_termEdgesRange_iff ht V P e).mp he
    have : t'.1 = t := by omega
    rwa [← this]

private theorem trajStep_oneStep {V : Type} [DecidableEq V] (e : V × V) (b : Bool)
    (S : Finset V) (y : V) (hy : y ∈ trajStep e b S) :
    (y ∈ S ∧ y ≠ e.1 ∧ y ≠ e.2) ∨ ((y = e.1 ∨ y = e.2) ∧ (e.1 ∈ S ∨ e.2 ∈ S)) := by
  by_cases hy1 : y = e.1
  · subst hy1; right; refine ⟨Or.inl rfl, ?_⟩
    simp only [trajStep] at hy; by_cases hs : e.1 ∈ S ↔ e.2 ∈ S
    · rw [if_pos hs] at hy; exact Or.inl hy
    · by_cases h1 : e.1 ∈ S; exact Or.inl h1; exact Or.inr (by tauto)
  · by_cases hy2 : y = e.2
    · subst hy2; right; refine ⟨Or.inr rfl, ?_⟩
      simp only [trajStep] at hy; by_cases hs : e.1 ∈ S ↔ e.2 ∈ S
      · rw [if_pos hs] at hy; exact Or.inr hy
      · by_cases h2 : e.2 ∈ S; exact Or.inr h2; exact Or.inl (by tauto)
    · left; refine ⟨?_, hy1, hy2⟩
      simp only [trajStep] at hy
      split_ifs at hy
      · exact hy
      · simp only [fillEdge, mem_insert, hy1, hy2, false_or] at hy; exact hy
      · exact (mem_erase.mp (mem_erase.mp hy).2).2

private theorem cone_step_oneStep {V : Type} [DecidableEq V] (e : V × V) (S : Finset V)
    (T : Finset V) (hT : ∀ y, y ∈ T ↔ ∃ x ∈ S, nearby ({e} : Matching V) x y) (y : V) (hy : y ∈ T) :
    (y ∈ S ∧ y ≠ e.1 ∧ y ≠ e.2) ∨ ((y = e.1 ∨ y = e.2) ∧ (e.1 ∈ S ∨ e.2 ∈ S)) := by
  obtain ⟨x, hx, hxy⟩ := (hT y).mp hy
  simp only [nearby, mem_singleton] at hxy
  rcases hxy with rfl | h1 | h2
  · by_cases h1 : x = e.1
    · exact Or.inr ⟨Or.inl h1, Or.inl (h1 ▸ hx)⟩
    · by_cases h2 : x = e.2
      · exact Or.inr ⟨Or.inr h2, Or.inr (h2 ▸ hx)⟩
      · exact Or.inl ⟨hx, h1, h2⟩
  · have hx1 : x = e.1 := congrArg Prod.fst h1
    have hy2 : y = e.2 := congrArg Prod.snd h1
    exact Or.inr ⟨Or.inr hy2, Or.inl (hx1 ▸ hx)⟩
  · have hy1 : y = e.1 := congrArg Prod.fst h2
    have hx2 : x = e.2 := congrArg Prod.snd h2
    exact Or.inr ⟨Or.inl hy1, Or.inr (hx2 ▸ hx)⟩

private theorem traj_layer_dist {L : ℕ} (ph : Fin 4)
    (m : List (Site L × Site L)) (hnd : m.Nodup) (hm : ∀ e ∈ m, e ∈ matchingSet L ph)
    (S₀ : Finset (Site L)) (ch : Fin m.length → Bool) :
    ∀ y ∈ trajState m S₀ ch m.length, ∃ x ∈ S₀, siteDist x y ≤ 1 := by
  intro y hy
  have hpw := matching_list_pairwise_disj ph m hnd hm
  rcases one_step_matching_mem m hpw (trajState m S₀ ch) (fun k hk z hz => by
    simp only [trajState, dif_pos hk] at hz
    exact trajStep_oneStep m[k] (ch ⟨k, hk⟩) _ z hz) y hy with h0 | ⟨e, he, ⟨rfl, h2⟩ | ⟨rfl, h1⟩⟩
  · exact ⟨y, h0, by rw [siteDist_self]; omega⟩
  · exact ⟨e.2, h2, by rw [siteDist_symm]; exact (matchingEdge_dist_one (hm e he)).le⟩
  · exact ⟨e.1, h1, (matchingEdge_dist_one (hm e he)).le⟩

private theorem trajState_eq_list {V : Type} [DecidableEq V]
    {l₁ l₂ : List (V × V)} (h : l₁ = l₂) (S₀ : Finset V) (ch : Fin l₁.length → Bool) (t : ℕ) :
    trajState l₁ S₀ ch t = trajState l₂ S₀ (fun j => ch ⟨j.1, h ▸ j.2⟩) t := by
  subst h; rfl

private theorem trajState_append_left {V : Type} [DecidableEq V]
    (l₁ l₂ : List (V × V)) (S₀ : Finset V) (ch : Fin (l₁ ++ l₂).length → Bool) :
    ∀ t ≤ l₁.length, trajState (l₁ ++ l₂) S₀ ch t =
      trajState l₁ S₀ (fun j => ch ⟨j.1, by rw [List.length_append]; omega⟩) t := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have h2 : t < l₁.length := by omega
    have h1 : t < (l₁ ++ l₂).length := by rw [List.length_append]; omega
    simp only [trajState, dif_pos h1, dif_pos h2, ih h2.le, List.getElem_append_left h2]

private theorem trajState_append_right {V : Type} [DecidableEq V]
    (l₁ l₂ : List (V × V)) (S₀ : Finset V) (ch : Fin (l₁ ++ l₂).length → Bool) :
    ∀ t ≤ l₂.length, trajState (l₁ ++ l₂) S₀ ch (l₁.length + t) =
      trajState l₂ (trajState (l₁ ++ l₂) S₀ ch l₁.length)
        (fun j => ch ⟨l₁.length + j.1, by rw [List.length_append]; omega⟩) t := by
  intro t; induction t with
  | zero => intro _; simp [trajState]
  | succ t ih =>
    intro ht
    have h2 : t < l₂.length := by omega
    have h1 : l₁.length + t < (l₁ ++ l₂).length := by rw [List.length_append]; omega
    refine (congrArg (trajState (l₁ ++ l₂) S₀ ch) (Nat.add_assoc _ _ _).symm).trans ?_
    simp only [trajState, dif_pos h1, dif_pos h2, ih h2.le, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]

private theorem traj_range_dist {L d : ℕ} (V P : Finset (Site L)) :
    ∀ (len a : ℕ), a + len ≤ d →
      ∀ (S₀ : Finset (Site L)) (ch : Fin (termEdgesRange L d V P a (a + len)).reverse.length → Bool),
        let es := (termEdgesRange L d V P a (a + len)).reverse
        ∀ y ∈ trajState es S₀ ch es.length, ∃ x ∈ S₀, siteDist x y ≤ len := by
  intro len; induction len with
  | zero =>
    intro a _ S₀ ch es y hy
    dsimp only [es] at hy
    have he : termEdgesRange L d V P a (a + 0) = [] := by simp [termEdgesRange, allGatesRange]
    have hl : (termEdgesRange L d V P a (a + 0)).reverse.length = 0 := by rw [he]; rfl
    rw [congrArg (trajState _ S₀ ch) hl, trajState] at hy
    exact ⟨y, hy, by rw [siteDist_self]⟩
  | succ len ih =>
    intro a hle S₀ ch es y hy
    dsimp only [es] at hy
    set b := a + len
    set m := (termEdgesRange L d V P b (b + 1)).reverse
    set rest := (termEdgesRange L d V P a b).reverse
    have heq : (termEdgesRange L d V P a (a + (len + 1))).reverse = m ++ rest := by
      rw [show a + (len + 1) = b + 1 by omega,
        termEdgesRange_append L d V P (a := a) (b := b) (c := b + 1) (by omega) (by omega),
        List.reverse_append]
    let ch' : Fin (m ++ rest).length → Bool := fun j => ch ⟨j.1, by have := congrArg List.length heq; omega⟩
    have hl : (termEdgesRange L d V P a (a + (len + 1))).reverse.length = m.length + rest.length := by
      rw [heq, List.length_append]
    have hy1 : y ∈ trajState (m ++ rest) S₀ ch' (m.length + rest.length) := by
      have h1 := trajState_eq_list heq S₀ ch (termEdgesRange L d V P a (a + (len + 1))).reverse.length
      have h2 := congrArg (trajState (m ++ rest) S₀ ch') hl
      rw [← h2, ← h1]; exact hy
    rw [trajState_append_right m rest S₀ ch' rest.length le_rfl] at hy1
    obtain ⟨z, hz, hzy⟩ := ih a (by omega) _ _ y hy1
    rw [trajState_append_left m rest S₀ ch' m.length le_rfl] at hz
    obtain ⟨hnd, hms⟩ := termEdges_single_layer_props (L := L) (d := d) (t := b) (by omega) V P
    obtain ⟨x, hx, hxz⟩ := traj_layer_dist (layerPhase b) m (List.nodup_reverse.mpr hnd)
      (fun e he => hms e (List.mem_reverse.mp he)) S₀ _ z hz
    exact ⟨x, hx, (siteDist_triangle x z y).trans (by omega)⟩

private theorem traj_ab_dist {L d : ℕ} (V P : Finset (Site L)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ d)
    (S₀ : Finset (Site L)) (ch : Fin (termEdgesRange L d V P a b).reverse.length → Bool)
    (y : Site L) (hy : y ∈ trajState (termEdgesRange L d V P a b).reverse S₀ ch
      (termEdgesRange L d V P a b).reverse.length) :
    ∃ x ∈ S₀, siteDist x y ≤ b - a := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  exact traj_range_dist V P len a hb S₀ ch y hy

private theorem traj_slice_dist {L d : ℕ} (V P : Finset (Site L)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ d)
    (S₀ : Finset (Site L)) (ch : Fin (termEdgesRange L d V P a c).reverse.length → Bool) :
    let prefLen := (termEdgesRange L d V P b c).reverse.length
    ∀ y ∈ trajState (termEdgesRange L d V P a c).reverse S₀ ch
        (termEdgesRange L d V P a c).reverse.length,
      ∃ x ∈ trajState (termEdgesRange L d V P a c).reverse S₀ ch prefLen,
        siteDist x y ≤ b - a := by
  intro prefLen y hy
  set m := (termEdgesRange L d V P b c).reverse
  set rest := (termEdgesRange L d V P a b).reverse
  have heq : (termEdgesRange L d V P a c).reverse = m ++ rest := by
    rw [termEdgesRange_append L d V P hab hbc, List.reverse_append]
  let ch' : Fin (m ++ rest).length → Bool := fun j => ch ⟨j.1, by have := congrArg List.length heq; omega⟩
  have hl : (termEdgesRange L d V P a c).reverse.length = m.length + rest.length := by
    rw [heq, List.length_append]
  have hy1 : y ∈ trajState (m ++ rest) S₀ ch' (m.length + rest.length) := by
    have h1 := trajState_eq_list heq S₀ ch (termEdgesRange L d V P a c).reverse.length
    have h2 := congrArg (trajState (m ++ rest) S₀ ch') hl
    rw [← h2, ← h1]; exact hy
  rw [trajState_append_right m rest S₀ ch' rest.length le_rfl] at hy1
  obtain ⟨x, hx, hxy⟩ := traj_ab_dist V P hab (hbc.trans hc) _ _ y hy1
  refine ⟨x, ?_, hxy⟩
  rwa [trajState_eq_list heq]

private theorem traj_prefix_dist {L d : ℕ} (V P : Finset (Site L)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ d)
    (S₀ : Finset (Site L)) (ch : Fin (termEdgesRange L d V P a c).reverse.length → Bool) :
    let prefLen := (termEdgesRange L d V P b c).reverse.length
    ∀ y ∈ trajState (termEdgesRange L d V P a c).reverse S₀ ch prefLen,
      ∃ x ∈ S₀, siteDist x y ≤ c - b := by
  intro prefLen y hy
  set m := (termEdgesRange L d V P b c).reverse
  set rest := (termEdgesRange L d V P a b).reverse
  have heq : (termEdgesRange L d V P a c).reverse = m ++ rest := by
    rw [termEdgesRange_append L d V P hab hbc, List.reverse_append]
  let ch' : Fin (m ++ rest).length → Bool := fun j => ch ⟨j.1, by have := congrArg List.length heq; omega⟩
  change y ∈ trajState _ S₀ ch m.length at hy
  rw [trajState_eq_list heq, trajState_append_left m rest S₀ ch' m.length le_rfl] at hy
  exact traj_ab_dist V P hbc hc S₀ _ y hy

private theorem cone_matching_dist {L : ℕ} (ph : Fin 4) (m : List (Site L × Site L))
    (hnd : m.Nodup) (hm : ∀ e ∈ m, e ∈ matchingSet L ph) (C : Finset (Site L)) :
    ∀ y ∈ cone (fun j => optMatching m[j]?) (C : Set (Site L)) m.length,
      ∃ x ∈ C, siteDist x y ≤ 1 := by
  classical
  let Pset : ℕ → Finset (Site L) := fun k =>
    univ.filter fun y => y ∈ cone (fun j => optMatching m[j]?) (C : Set (Site L)) k
  intro y hy
  have hyP : y ∈ Pset m.length := mem_filter.mpr ⟨mem_univ y, hy⟩
  rcases one_step_matching_mem m (matching_list_pairwise_disj ph m hnd hm) Pset (fun k hk z hz => by
    have hzm := (mem_filter.mp hz).2
    rw [cone, List.getElem?_eq_getElem hk, optMatching] at hzm
    exact cone_step_oneStep m[k] (Pset k) (Pset (k + 1)) (fun w => by
      simp only [Pset, mem_filter, mem_univ, true_and, cone, List.getElem?_eq_getElem hk,
        optMatching, Set.mem_setOf_eq]) z hz) y hyP with h0 | ⟨e, he, ⟨rfl, h2⟩ | ⟨rfl, h1⟩⟩
  · exact ⟨y, Finset.mem_coe.mp (mem_filter.mp h0).2, by rw [siteDist_self]; exact Nat.zero_le 1⟩
  · exact ⟨e.2, (mem_filter.mp h2).2, by rw [siteDist_symm]; exact (matchingEdge_dist_one (hm e he)).le⟩
  · exact ⟨e.1, (mem_filter.mp h1).2, (matchingEdge_dist_one (hm e he)).le⟩

private theorem cone_append {V : Type} (l₁ l₂ : List (V × V)) (A : Set V) :
    cone (fun j => optMatching (l₁ ++ l₂)[j]?) A (l₁ ++ l₂).length =
      cone (fun j => optMatching l₂[j]?) (cone (fun j => optMatching l₁[j]?) A l₁.length) l₂.length := by
  induction l₂ using List.reverseRecOn with
  | nil => simp [cone]
  | append_singleton prev e ih =>
    have h1 : (l₁ ++ (prev ++ [e])).length = (l₁ ++ prev).length + 1 := by simp; omega
    have h2 : (prev ++ [e]).length = prev.length + 1 := by simp
    rw [h1, h2, cone, cone]
    have hl1 : (l₁ ++ (prev ++ [e]))[(l₁ ++ prev).length]? = some e := by
      rw [← List.append_assoc, List.getElem?_concat_length]
    have hl2 : (prev ++ [e])[prev.length]? = some e := List.getElem?_concat_length
    rw [hl1, hl2, cone_congr (fun j => optMatching (l₁ ++ (prev ++ [e]))[j]?)
      (fun j => optMatching (l₁ ++ prev)[j]?) A (l₁ ++ prev).length (fun j hj => by
        dsimp only; rw [← List.append_assoc, List.getElem?_append_left hj]), ih]
    rw [cone_congr (fun j => optMatching (prev ++ [e])[j]?) (fun j => optMatching prev[j]?) _ prev.length
      (fun j hj => by dsimp only; rw [List.getElem?_append_left hj])]

private theorem cone_range_dist {L d : ℕ} (V P : Finset (Site L)) :
    ∀ (len a : ℕ), a + len ≤ d → ∀ (C : Finset (Site L)),
      let es := (termEdgesRange L d V P a (a + len)).reverse
      ∀ y ∈ cone (fun j => optMatching es[j]?) (C : Set (Site L)) es.length,
        ∃ x ∈ C, siteDist x y ≤ len := by
  classical
  intro len; induction len with
  | zero =>
    intro a _ C es y hy
    dsimp only [es] at hy
    have he : (termEdgesRange L d V P a (a + 0)).reverse = [] := by simp [termEdgesRange, allGatesRange]
    rw [show (termEdgesRange L d V P a (a + 0)).reverse.length = 0 by rw [he]; rfl, cone] at hy
    exact ⟨y, hy, by rw [siteDist_self]⟩
  | succ len ih =>
    intro a hle C es y hy
    dsimp only [es] at hy
    set b := a + len
    set m := (termEdgesRange L d V P b (b + 1)).reverse
    set rest := (termEdgesRange L d V P a b).reverse
    have heq : (termEdgesRange L d V P a (a + (len + 1))).reverse = m ++ rest := by
      rw [show a + (len + 1) = b + 1 by omega,
        termEdgesRange_append L d V P (a := a) (b := b) (c := b + 1) (by omega) (by omega),
        List.reverse_append]
    rw [heq, cone_append] at hy
    let C₁ : Finset (Site L) := univ.filter fun z =>
      z ∈ cone (fun j => optMatching m[j]?) (C : Set (Site L)) m.length
    have hC₁ : (C₁ : Set (Site L)) = cone (fun j => optMatching m[j]?) (C : Set (Site L)) m.length := by
      ext z; simp [C₁]
    rw [← hC₁] at hy
    obtain ⟨z, hz, hzy⟩ := ih a (by omega) C₁ y hy
    obtain ⟨hnd, hms⟩ := termEdges_single_layer_props (L := L) (d := d) (t := b) (by omega) V P
    obtain ⟨x, hx, hxz⟩ := cone_matching_dist (layerPhase b) m (List.nodup_reverse.mpr hnd)
      (fun e he => hms e (List.mem_reverse.mp he)) C z (mem_filter.mp hz).2
    exact ⟨x, hx, (siteDist_triangle x z y).trans (by omega)⟩

/-! ### 3. Axis-aligned rectangle `island side` and clipped `Boxes` -/

private theorem linked_horiz {x0 x1 y0 y1 : ℕ} (R : Labels)
    (hR : ∀ p : Point, p ∈ R ↔ x0 ≤ p.1 ∧ p.1 < x1 ∧ y0 ≤ p.2 ∧ p.2 < y1)
    {y : ℕ} (hy0 : y0 ≤ y) (hy1 : y < y1) :
    ∀ u v, x0 ≤ u → u ≤ v → v < x1 → linked side R (u, y) (v, y) := by
  intro u v hu huv hv
  induction v with
  | zero =>
    have : u = 0 := by omega
    subst this; exact fun _ _ => Iff.rfl
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact fun _ _ => Iff.rfl
    · refine fun f hf => (ih (by omega) (by omega) f hf).trans ?_
      exact hf (v, y) ((hR _).mpr ⟨by omega, by omega, hy0, hy1⟩)
        (v + 1, y) ((hR _).mpr ⟨by omega, hv, hy0, hy1⟩)
        ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr rfl⟩

private theorem linked_vert {x0 x1 y0 y1 : ℕ} (R : Labels)
    (hR : ∀ p : Point, p ∈ R ↔ x0 ≤ p.1 ∧ p.1 < x1 ∧ y0 ≤ p.2 ∧ p.2 < y1)
    {x : ℕ} (hx0 : x0 ≤ x) (hx1 : x < x1) :
    ∀ u v, y0 ≤ u → u ≤ v → v < y1 → linked side R (x, u) (x, v) := by
  intro u v hu huv hv
  induction v with
  | zero =>
    have : u = 0 := by omega
    subst this; exact fun _ _ => Iff.rfl
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact fun _ _ => Iff.rfl
    · refine fun f hf => (ih (by omega) (by omega) f hf).trans ?_
      exact hf (x, v) ((hR _).mpr ⟨hx0, hx1, by omega, by omega⟩)
        (x, v + 1) ((hR _).mpr ⟨hx0, hx1, by omega, hv⟩)
        ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩

private theorem rect_island {x0 x1 y0 y1 : ℕ} (hx : x0 < x1) (hy : y0 < y1) :
    island side (Ico x0 x1 ×ˢ Ico y0 y1) := by
  have hR : ∀ p : Point, p ∈ Ico x0 x1 ×ˢ Ico y0 y1 ↔ x0 ≤ p.1 ∧ p.1 < x1 ∧ y0 ≤ p.2 ∧ p.2 < y1 := by
    intro p; simp only [mem_product, mem_Ico]; tauto
  refine ⟨⟨(x0, y0), (hR _).mpr ⟨le_rfl, hx, le_rfl, hy⟩⟩, fun p hp q hq => ?_⟩
  have hpr := (hR p).mp hp; have hqr := (hR q).mp hq
  have h1 : linked side (Ico x0 x1 ×ˢ Ico y0 y1) (p.1, p.2) (q.1, p.2) := by
    rcases le_total p.1 q.1 with h | h
    · exact linked_horiz _ hR hpr.2.2.1 hpr.2.2.2 p.1 q.1 hpr.1 h hqr.2.1
    · exact fun f hf => (linked_horiz _ hR hpr.2.2.1 hpr.2.2.2 q.1 p.1 hqr.1 h hpr.2.1 f hf).symm
  have h2 : linked side (Ico x0 x1 ×ˢ Ico y0 y1) (q.1, p.2) (q.1, q.2) := by
    rcases le_total p.2 q.2 with h | h
    · exact linked_vert _ hR hqr.1 hqr.2.1 p.2 q.2 hpr.2.2.1 h hqr.2.2.2
    · exact fun f hf => (linked_vert _ hR hqr.1 hqr.2.1 q.2 p.2 hqr.2.2.1 h hpr.2.2.2 f hf).symm
  exact fun f hf => (h1 f hf).trans (h2 f hf)

set_option maxHeartbeats 1000000 in
private def mkClippedBoxes {x0 x1 y0 y1 d k : ℕ} {c : Prop}
    (hx : x0 + d + 1 ≤ x1) (hy : y0 + d + 1 ≤ y1)
    (S : Labels) (W : Finset Point)
    (hcnt : k ≤ 18 * W.card)
    (hW : ∀ i ∈ W, i ∈ Ico x0 x1 ×ˢ Ico y0 y1)
    (hsep : separated (2 * d + 1) W)
    (hwit : ∀ i ∈ W, i ∈ S ↔ c) :
    Boxes (Ico x0 x1 ×ˢ Ico y0 y1) S d k c where
  indices := W
  box i := Ico (max x0 (i.1 - d)) (min x1 (i.1 + d + 1)) ×ˢ
    Ico (max y0 (i.2 - d)) (min y1 (i.2 + d + 1))
  count := hcnt
  inside i _ p hp := by
    obtain ⟨hpx, hpy⟩ := mem_product.mp hp; simp only [mem_Ico] at hpx hpy
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  shape i hi := by
    obtain ⟨hix, hiy⟩ := mem_product.mp (hW i hi); simp only [mem_Ico] at hix hiy
    exact rect_island (by omega) (by omega)
  size i hi b := by
    obtain ⟨hix, hiy⟩ := mem_product.mp (hW i hi); simp only [mem_Ico] at hix hiy
    cases b
    · have himg : (Ico (max x0 (i.1 - d)) (min x1 (i.1 + d + 1)) ×ˢ
          Ico (max y0 (i.2 - d)) (min y1 (i.2 + d + 1))).image (coord false) =
          Ico (max y0 (i.2 - d)) (min y1 (i.2 + d + 1)) := by
        ext v; simp only [mem_image, mem_product, mem_Ico, coord, Prod.exists]
        constructor
        · rintro ⟨_, _, ⟨_, h⟩, rfl⟩; exact h
        · intro hv; exact ⟨i.1, v, ⟨⟨by omega, by omega⟩, hv⟩, rfl⟩
      rw [himg, Nat.card_Ico]; omega
    · have himg : (Ico (max x0 (i.1 - d)) (min x1 (i.1 + d + 1)) ×ˢ
          Ico (max y0 (i.2 - d)) (min y1 (i.2 + d + 1))).image (coord true) =
          Ico (max x0 (i.1 - d)) (min x1 (i.1 + d + 1)) := by
        ext u; simp only [mem_image, mem_product, mem_Ico, coord, Prod.exists]
        constructor
        · rintro ⟨_, _, ⟨h, _⟩, rfl⟩; exact h
        · intro hu; exact ⟨u, i.2, ⟨hu, ⟨by omega, by omega⟩⟩, rfl⟩
      rw [himg, Nat.card_Ico]; omega
  apart i hi j hj p hpi hpj := Classical.byContradiction fun hne => by
    obtain ⟨h1, h2⟩ := mem_product.mp hpi; simp only [mem_Ico] at h1 h2
    obtain ⟨h3, h4⟩ := mem_product.mp hpj; simp only [mem_Ico] at h3 h4
    rcases hsep i hi j hj hne with h | h | h | h <;> omega
  witness i hi := by
    obtain ⟨hix, hiy⟩ := mem_product.mp (hW i hi); simp only [mem_Ico] at hix hiy
    exact ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩,
      hwit i hi⟩

/-! ### 4. Main `RectanglePaths` builder -/

set_option maxHeartbeats 1200000 in
theorem rect_backward_paths {L d ax bx ay by_ : ℕ} (hd : 16 ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (hax : ax < bx) (hay : ay < by_)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d)
    (occ : Finset Point) (hocc : occ ⊆ boxCells ax bx ay by_)
    (hk_b : 2 * (occ ∩ artSideCells (numCells L d) ax bx ay by_).card ≤ occ.card)
    (hemp : occ.card ≤ 2 * (boxCells ax bx ay by_ \ occ).card)
    (hk_le : occ.card ≤ 18 * d)
    (U : Finset (Site L)) (hUA : U ⊆ occ.biUnion (cellSites L d)) :
    let V := cellRect L d ax bx ay by_
    let A := occ.biUnion (cellSites L d)
    let P := nearBdy d V A
    let intOcc := occ \ artSideCells (numCells L d) ax bx ay by_
    let t₀ := d / 2
    let lateLen := (termEdgesRange L d V P t₀ d).length
    let Z := ∑ S : Finset (Site L), swapFlow U (rectHeisSeq L d V P) lateLen S
    let mass := rectSwapMass L d V P U (intOcc.image (cellSites L d))
    ∃ p : RectanglePaths Z mass, p.n = t₀ / 4 ∧ p.k = occ.card := by
  classical
  intro V A P intOcc t₀ lateLen Z mass
  set M := numCells L d
  set x0 := partStart L M ax
  set x1 := partStart L M bx
  set y0 := partStart L M ay
  set y1 := partStart L M by_
  have hM : 0 < M := numCells_pos (by omega) hL
  have hML : M ≤ L := numCells_le_L (by omega) hL
  have hcw : 20 * d ≤ L / M := (cellWidth_bounds (by omega) hL).1
  have hstep_lo : ∀ k, partStart L M k + 20 * d ≤ partStart L M (k + 1) := fun k => by
    have h : 20 * d ≤ partStart L M (k + 1) - partStart L M k := (cellStart_step_bounds (by omega) hL k).1
    omega
  have hx1_le : x1 ≤ L := (partStart_mono hbx).trans_eq (partStart_end hM)
  have hy1_le : y1 ≤ L := (partStart_mono hby).trans_eq (partStart_end hM)
  have hx_span : x0 + 20 * d ≤ x1 := by
    have hg := hstep_lo ax
    have hm := partStart_mono (L := L) (M := M) (show ax + 1 ≤ bx by omega)
    omega
  have hy_span : y0 + 20 * d ≤ y1 := by
    have hg := hstep_lo ay
    have hm := partStart_mono (L := L) (M := M) (show ay + 1 ≤ by_ by omega)
    omega
  set x0' := if 0 < ax then x0 + 2 * d else x0
  set x1' := if bx < M then x1 - 2 * d else x1
  set y0' := if 0 < ay then y0 + 2 * d else y0
  set y1' := if by_ < M then y1 - 2 * d else y1
  let Vcirc : Labels := Ico x0' x1' ×ˢ Ico y0' y1'
  have hx0'_le : x0' + 16 * d ≤ x1' := by dsimp [x0', x1']; split_ifs <;> omega
  have hy0'_le : y0' + 16 * d ≤ y1' := by dsimp [y0', y1']; split_ifs <;> omega
  have hx0_x0' : x0 ≤ x0' := by dsimp [x0']; split_ifs <;> omega
  have hx1'_x1 : x1' ≤ x1 := by dsimp [x1']; split_ifs <;> omega
  have hy0_y0' : y0 ≤ y0' := by dsimp [y0']; split_ifs <;> omega
  have hy1'_y1 : y1' ≤ y1 := by dsimp [y1']; split_ifs <;> omega
  have hrect_c : rectangle Vcirc := by
    intro p hp q hq z h1 h2 h3 h4
    obtain ⟨hpx, hpy⟩ := mem_product.mp hp; simp only [mem_Ico] at hpx hpy
    obtain ⟨hqx, hqy⟩ := mem_product.mp hq; simp only [mem_Ico] at hqx hqy
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcross_c : crossClosed Vcirc := fun p hp q hq =>
    mem_product.mpr ⟨(mem_product.mp hp).1, (mem_product.mp hq).2⟩
  -- Every site in `Vcirc` is at distance `≥ 2 * d` from `artBdy V`
  have hVcirc_far : ∀ x : Site L, sitePoint x ∈ Vcirc → ∀ q ∈ artBdy V, 2 * d ≤ siteDist x q := by
    intro x hx q hq
    obtain ⟨hxx, hxy⟩ := mem_product.mp hx; simp only [mem_Ico, sitePoint] at hxx hxy
    obtain ⟨hqV, r, hrV, hqr⟩ := mem_filter.mp hq
    have hqVr : x0 ≤ q.1.1 ∧ q.1.1 < x1 ∧ y0 ≤ q.2.1 ∧ q.2.1 < y1 :=
      (mem_cellRect_iff (by omega) hL hbx hby q).mp hqV
    have hr_not : ¬ (x0 ≤ r.1.1 ∧ r.1.1 < x1 ∧ y0 ≤ r.2.1 ∧ r.2.1 < y1) :=
      mt (mem_cellRect_iff (by omega) hL hbx hby r).mpr hrV
    simp only [not_and_or, not_le, not_lt] at hr_not
    simp only [siteDist] at hqr ⊢
    rcases hr_not with h1 | h2 | h3 | h4
    · have hax0 : 0 < ax := Classical.byContradiction fun h0 => by
        have h1' : ax = 0 := by omega
        have hx0z : x0 = 0 := by change partStart L M ax = 0; rw [h1', partStart_zero]
        omega
      have : x0' = x0 + 2 * d := if_pos hax0; omega
    · have hbxM : bx < M := Classical.byContradiction fun h0 => by
        have hbe : bx = M := by omega
        have : x1 = L := by change partStart L M bx = L; rw [hbe, partStart_end hM]
        have := r.1.2; omega
      have : x1' = x1 - 2 * d := if_pos hbxM; omega
    · have hay0 : 0 < ay := Classical.byContradiction fun h0 => by
        have h1' : ay = 0 := by omega
        have hy0z : y0 = 0 := by change partStart L M ay = 0; rw [h1', partStart_zero]
        omega
      have : y0' = y0 + 2 * d := if_pos hay0; omega
    · have hbyM : by_ < M := Classical.byContradiction fun h0 => by
        have hbe : by_ = M := by omega
        have : y1 = L := by change partStart L M by_ = L; rw [hbe, partStart_end hM]
        have := r.2.2; omega
      have : y1' = y1 - 2 * d := if_pos hbyM; omega
  have hVcirc_lift : ∀ p ∈ Vcirc, ∃ x ∈ V, sitePoint x = p := by
    intro p hp; obtain ⟨h1, h2⟩ := mem_product.mp hp; simp only [mem_Ico] at h1 h2
    refine ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩),
      (mem_cellRect_iff (by omega) hL hbx hby _).mpr ?_, rfl⟩
    change x0 ≤ p.1 ∧ p.1 < x1 ∧ y0 ≤ p.2 ∧ p.2 < y1; omega
  -- Choose mod-3 separated subsets of `intOcc` and `empCells`
  have hint_card : occ.card ≤ 2 * intOcc.card := by
    have hsum : (occ \ artSideCells M ax bx ay by_).card + (occ ∩ artSideCells M ax bx ay by_).card = occ.card :=
      card_sdiff_add_card_inter occ (artSideCells M ax bx ay by_)
    have hkb : 2 * (occ ∩ artSideCells M ax bx ay by_).card ≤ occ.card := hk_b
    change occ.card ≤ 2 * (occ \ artSideCells M ax bx ay by_).card
    omega
  obtain ⟨Tb, hTb_sub, hTb_sep, hTb_card⟩ := choose_residue intOcc 3 (by decide)
  obtain ⟨Tw, hTw_sub, hTw_sep, hTw_card⟩ := choose_residue (boxCells ax bx ay by_ \ occ) 3 (by decide)
  -- Helper: `2`-cell gap gives `≥ 40 * d` pixel gap
  have hcell_gap : ∀ c₁ c₂ : Point, separated 3 ({c₁, c₂} : Finset Point) → c₁ ≠ c₂ →
      ∀ (x₁ x₂ : Site L) (r₁ r₂ : ℕ), r₁ + r₂ ≤ 10 * d →
        (∃ a₁ ∈ cellSites L d c₁, siteDist a₁ x₁ ≤ r₁) →
        (∃ a₂ ∈ cellSites L d c₂, siteDist a₂ x₂ ≤ r₂) →
        c₁ ∈ boxCells ax bx ay by_ → c₂ ∈ boxCells ax bx ay by_ →
        (sitePoint x₁).1 + (2 * d + 1) ≤ (sitePoint x₂).1 ∨
        (sitePoint x₂).1 + (2 * d + 1) ≤ (sitePoint x₁).1 ∨
        (sitePoint x₁).2 + (2 * d + 1) ≤ (sitePoint x₂).2 ∨
        (sitePoint x₂).2 + (2 * d + 1) ≤ (sitePoint x₁).2 := by
    intro c₁ c₂ hsep hne x₁ x₂ r₁ r₂ hr ⟨a₁, ha1, hd1⟩ ⟨a₂, ha2, hd2⟩ hc1 hc2
    obtain ⟨h1x, h1y⟩ := mem_product.mp hc1; rw [mem_Ico] at h1x h1y
    obtain ⟨h2x, h2y⟩ := mem_product.mp hc2; rw [mem_Ico] at h2x h2y
    have ha1r : partStart L M c₁.1 ≤ a₁.1.1 ∧ a₁.1.1 < partStart L M (c₁.1 + 1) ∧
        partStart L M c₁.2 ≤ a₁.2.1 ∧ a₁.2.1 < partStart L M (c₁.2 + 1) :=
      (mem_cellRect_iff (by omega) hL (by omega) (by omega) a₁).mp (by rwa [← cellSites_eq_cellRect])
    have ha2r : partStart L M c₂.1 ≤ a₂.1.1 ∧ a₂.1.1 < partStart L M (c₂.1 + 1) ∧
        partStart L M c₂.2 ≤ a₂.2.1 ∧ a₂.2.1 < partStart L M (c₂.2 + 1) :=
      (mem_cellRect_iff (by omega) hL (by omega) (by omega) a₂).mp (by rwa [← cellSites_eq_cellRect])
    have hgap1d : ∀ u v, u + 3 ≤ v → partStart L M (u + 1) + 40 * d ≤ partStart L M v := fun u v huv => by
      have s1 : partStart L M (u + 1) + 20 * d ≤ partStart L M (u + 2) := hstep_lo (u + 1)
      have s2 : partStart L M (u + 2) + 20 * d ≤ partStart L M (u + 3) := hstep_lo (u + 2)
      have hm : partStart L M (u + 3) ≤ partStart L M v := partStart_mono (L := L) (M := M) huv
      omega
    simp only [siteDist] at hd1 hd2; simp only [sitePoint]
    rcases hsep c₁ (mem_insert_self _ _) c₂ (mem_insert_of_mem (mem_singleton_self _)) hne with h | h | h | h
    · have := hgap1d c₁.1 c₂.1 h; left; omega
    · have := hgap1d c₂.1 c₁.1 h; right; left; omega
    · have := hgap1d c₁.2 c₂.2 h; right; right; left; omega
    · have := hgap1d c₂.2 c₁.2 h; right; right; right; omega
  -- Split `rectTermEdges` into `early ++ late`
  let n := t₀ / 4
  let early := termEdgesRange L d V P 0 t₀
  let late := termEdgesRange L d V P t₀ d
  let es := early.reverse
  let a₀ : Finset (Site L) → ℝ := swapFlow U (rectHeisSeq L d V P) lateLen
  have hfull_eq : rectTermEdges L d V P = early ++ late := by
    rw [← termEdgesRange_zero_d, termEdgesRange_append L d V P (Nat.zero_le _) (Nat.div_le_self d 2)]
  have hrev_eq : (rectTermEdges L d V P).reverse = late.reverse ++ es := by
    rw [hfull_eq, List.reverse_append]
  -- Support property of `a₀`: every `S₀` with `0 < a₀ S₀` has all sites within `d - t₀` of `A`
  have ha0_dist : ∀ S₀ : Finset (Site L), 0 < a₀ S₀ → ∀ x ∈ S₀, ∃ a ∈ A, siteDist a x ≤ d - t₀ := by
    intro S₀ hpos x hx
    have heq0 : a₀ S₀ = flowFrom (seed U) late.reverse S₀ := by
      have h := swapFlow_append_eq_flowFrom U [] late.reverse S₀
      simp only [List.nil_append, List.length_nil, zero_add, swapFlow, List.length_reverse] at h
      rw [← h]
      refine swapFlow_congr U _ _ _ (fun j hj => ?_) S₀
      rw [rectHeisSeq, hrev_eq, List.getElem?_append_left (by simpa [late, lateLen] using hj)]
    rw [heq0] at hpos
    have hsum := flowFrom_eq_traj_sum (seed U) late.reverse (fun T => if T = S₀ then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hsum
    rw [hsum] at hpos
    have hex : ∃ S_init : Finset (Site L), ∃ ch : Fin late.reverse.length → Bool,
        seed U S_init * (1 / 2 : ℝ) ^ late.reverse.length *
          (4 / 5 : ℝ) ^ (activeIdx late.reverse S_init ch).card *
          (if trajState late.reverse S_init ch late.reverse.length = S₀ then 1 else 0) ≠ 0 :=
      Classical.byContradiction fun hall => by
        push_neg at hall
        have hz : (∑ S_init, ∑ ch, seed U S_init * (1 / 2 : ℝ) ^ late.reverse.length *
            (4 / 5 : ℝ) ^ (activeIdx late.reverse S_init ch).card *
            (if trajState late.reverse S_init ch late.reverse.length = S₀ then 1 else 0)) = 0 :=
          sum_eq_zero fun S_init _ => sum_eq_zero fun ch _ => hall S_init ch
        simp only [mul_ite, mul_one, mul_zero] at hz
        linarith
    obtain ⟨S_init, ch, hne⟩ := hex
    have hst : trajState late.reverse S_init ch late.reverse.length = S₀ :=
      Classical.byContradiction fun h => by rw [if_neg h, mul_zero] at hne; exact hne rfl
    have hSU : S_init ⊆ U :=
      Classical.byContradiction fun h => by rw [seed_value, if_neg h] at hne; simp at hne
    rw [← hst] at hx
    obtain ⟨a, ha, had⟩ := traj_ab_dist V P (Nat.div_le_self d 2) le_rfl S_init ch x hx
    exact ⟨a, hUA (hSU ha), had⟩
  -- Surviving trajectories `(S₀, ch)`
  let perm : Finset (Site L) → Prop := fun S =>
    S ⊆ V ∧ ∀ C ∈ intOcc.image (cellSites L d),
      ∃ x ∈ cone (fun j => optMatching (rectHeisSeq L d V P j)) (C : Set (Site L))
        (rectTermEdges L d V P).length, x ∈ S
  let surv : Finset (Finset (Site L) × (Fin es.length → Bool)) :=
    univ.filter fun q => 0 < a₀ q.1 ∧ perm (trajState es q.1 q.2 es.length)
  let eqvSurv : Fin surv.card ≃ ↥surv := (Fintype.equivFinOfCardEq (Fintype.card_coe surv)).symm
  -- Build a `MarkedSweep d occ.card` for every surviving trajectory `q` and group `j : Fin n`
  let grpStart : Fin n → ℕ := fun j => 4 * (n - 1 - j.1)
  let grpOff : Fin n → ℕ := fun j => (termEdgesRange L d V P (grpStart j + 4) t₀).reverse.length
  let grpList : Fin n → List (Site L × Site L) := fun j =>
    (termEdgesRange L d V P (grpStart j) (grpStart j + 4)).reverse
  have hgrp_bounds : ∀ j : Fin n, grpStart j + 4 ≤ t₀ := fun j => by
    dsimp [grpStart, n]; omega
  have hgrp_off_le : ∀ j : Fin n, grpOff j + (grpList j).length ≤ es.length := fun j => by
    have h1 : early = termEdgesRange L d V P 0 (grpStart j) ++
        termEdgesRange L d V P (grpStart j) (grpStart j + 4) ++
        termEdgesRange L d V P (grpStart j + 4) t₀ := by
      dsimp [early]
      rw [← termEdgesRange_append L d V P (Nat.zero_le _) (by omega),
        ← termEdgesRange_append L d V P (Nat.zero_le _) (hgrp_bounds j)]
    have := congrArg List.length h1
    simp only [es, grpOff, grpList, List.length_reverse, List.length_append] at this ⊢; omega
  have hgrp_get : ∀ (j : Fin n) (k : ℕ) (hk : k < (grpList j).length),
      es[grpOff j + k]'(lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hgrp_off_le j)) = (grpList j)[k] := by
    intro j k hk
    have h1 : es = (termEdgesRange L d V P (grpStart j + 4) t₀).reverse ++ grpList j ++
        (termEdgesRange L d V P 0 (grpStart j)).reverse := by
      have he : early = (termEdgesRange L d V P 0 (grpStart j) ++
          termEdgesRange L d V P (grpStart j) (grpStart j + 4)) ++
          termEdgesRange L d V P (grpStart j + 4) t₀ := by
        dsimp [early]
        rw [← termEdgesRange_append L d V P (Nat.zero_le _) (by omega),
          ← termEdgesRange_append L d V P (Nat.zero_le _) (hgrp_bounds j)]
      simp only [es, he, List.reverse_append, grpList, List.append_assoc]
    have hlt := lt_of_lt_of_le (Nat.add_lt_add_left hk _) (hgrp_off_le j)
    have hop : es[grpOff j + k]? = (grpList j)[k]? := by
      conv_lhs => rw [h1]
      rw [List.getElem?_append_left (by simp only [List.length_append, grpOff]; omega),
        List.getElem?_append_right (by dsimp [grpOff]; omega)]
      simp [grpOff]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, ← List.getElem?_eq_getElem hk, hop])
  let mkSweep : ↥surv → Fin n → MarkedSweep d occ.card := fun q j =>
    let S₀ := q.1.1
    let ch := q.1.2
    have hq := (mem_filter.mp q.2).2
    let gl := grpList j
    let off := grpOff j
    let lg := gl.map ptEdge
    let E := lg.toFinset.filter fun e => e.1 ∈ Vcirc ∧ e.2 ∈ Vcirc
    let st : ℕ → Labels := fun k => (trajState es S₀ ch (off + k)).image sitePoint
    have hall : allSides Vcirc E := by
      intro p1 hp1 p2 hp2 hne hside
      obtain ⟨u1, hu1, rfl⟩ := hVcirc_lift p1 hp1
      obtain ⟨u2, hu2, rfl⟩ := hVcirc_lift p2 hp2
      have hu12 : u1 ≠ u2 := fun h => hne (congrArg sitePoint h)
      have hfar1 : ∀ a ∈ P, d < siteDist u1 a + grpStart j := fun a ha => by
        have := hVcirc_far u1 hp1 a (mem_filter.mp ha).1; omega
      have hfar2 : ∀ a ∈ P, d < siteDist u2 a + grpStart j := fun a ha => by
        have := hVcirc_far u2 hp2 a (mem_filter.mp ha).1; omega
      rcases termEdgesRange_covers_four (by have := hgrp_bounds j; dsimp [t₀] at this; omega)
          V P hu1 hu2 hu12 hside hfar1 hfar2 with hm | hm
      · left; exact mem_filter.mpr ⟨List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨(u1, u2), List.mem_reverse.mpr hm, rfl⟩), hp1, hp2⟩
      · right; exact mem_filter.mpr ⟨List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨(u2, u1), List.mem_reverse.mpr hm, rfl⟩), hp2, hp1⟩
    have hsweep : Sweep E lg.length (listEdgeFn lg) st := by
      refine ⟨fun e he => ?_, fun p => ?_, fun k hk p hp => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_filter.mp he).1)
        exact ⟨k, hk, by simp [listEdgeFn, List.getElem?_eq_getElem hk]⟩
      · exact (incident_pt_termEdges_le (a := grpStart j) (b := grpStart j + 4)
          ((hgrp_bounds j).trans (Nat.div_le_self d 2)) V P E (fun e he => by
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp he).1)
            exact List.mem_map.mpr ⟨e0, List.mem_reverse.mp he0, rfl⟩) p).trans (by omega)
      · have hk' : k < gl.length := by simpa [lg] using hk
        have hlt : off + k < es.length := lt_of_lt_of_le (Nat.add_lt_add_left hk' _) (hgrp_off_le j)
        have hge : es[off + k] = gl[k] := hgrp_get j k hk'
        have hlg : listEdgeFn lg k = ptEdge gl[k] := by
          simp [listEdgeFn, lg, List.getElem?_eq_getElem hk']
        have hst_next : trajState es S₀ ch (off + (k + 1)) =
            trajStep gl[k] (ch ⟨off + k, hlt⟩) (trajState es S₀ ch (off + k)) := by
          rw [← Nat.add_assoc, trajState, dif_pos hlt, hge]
        have hmem_iff : ∀ (S : Finset (Site L)) (x : Site L), sitePoint x ∈ S.image sitePoint ↔ x ∈ S :=
          fun S x => by simp [sitePoint_injective.eq_iff]
        by_cases hsame : gl[k].1 ∈ trajState es S₀ ch (off + k) ↔ gl[k].2 ∈ trajState es S₀ ch (off + k)
        · exfalso; apply hp; dsimp only [st]; rw [hst_next, trajStep, if_pos hsame]
        · refine ⟨mem_filter.mpr ⟨mem_range.mpr hk, by
            dsimp only [st]; rw [hlg, ptEdge, hmem_iff, hmem_iff]; exact hsame⟩, ?_⟩
          rw [hlg, ptEdge]
          exact Classical.byContradiction fun hne => by
            push_neg at hne
            apply hp; dsimp only [st]; rw [hst_next]
            simp only [mem_image]
            refine exists_congr fun x => and_congr_left fun hxp => ?_
            have hx1 : x ≠ gl[k].1 := fun h => hne.1 (hxp.symm.trans (congrArg sitePoint h))
            have hx2 : x ≠ gl[k].2 := fun h => hne.2 (hxp.symm.trans (congrArg sitePoint h))
            simp only [trajStep, if_neg hsame]
            cases ch ⟨off + k, hlt⟩
            · simp [clearEdge, hx1, hx2]
            · simp [fillEdge, hx1, hx2]
    -- Black witnesses at step `off`
    have hbw_ex : ∀ c ∈ Tb, ∃ x ∈ trajState es S₀ ch off, ∃ a ∈ cellSites L d c, siteDist a x ≤ 2 * d := by
      intro c hc
      have hci : c ∈ intOcc := hTb_sub hc
      obtain ⟨y, hy_cone, hy_end⟩ := hq.2.2 (cellSites L d c) (mem_image_of_mem _ hci)
      have hy_cone' : y ∈ cone (fun idx => optMatching (termEdgesRange L d V P 0 (0 + d)).reverse[idx]?)
          (cellSites L d c : Set (Site L)) (termEdgesRange L d V P 0 (0 + d)).reverse.length := by
        simpa only [zero_add, termEdgesRange_zero_d, rectHeisSeq, List.length_reverse] using hy_cone
      obtain ⟨a, ha, hay⟩ := cone_range_dist V P d 0 (by omega) (cellSites L d c) y hy_cone'
      obtain ⟨x, hx, hxy⟩ := traj_slice_dist V P (a := 0) (b := grpStart j + 4) (c := t₀)
        (Nat.zero_le _) (hgrp_bounds j) (by dsimp [t₀]; omega) S₀ ch y hy_end
      exact ⟨x, hx, a, ha, (siteDist_triangle a y x).trans (by
        rw [siteDist_symm y x]; have := hgrp_bounds j; dsimp [t₀] at this; omega)⟩
    let bwSite : ↥Tb → Site L := fun c => Classical.choose (hbw_ex c.1 c.2)
    have hbw_spec : ∀ c : ↥Tb, bwSite c ∈ trajState es S₀ ch off ∧
        ∃ a ∈ cellSites L d c.1, siteDist a (bwSite c) ≤ 2 * d :=
      fun c => Classical.choose_spec (hbw_ex c.1 c.2)
    let Wb : Finset Point := univ.image fun c : ↥Tb => sitePoint (bwSite c)
    have hbw_inj : Function.Injective (fun c : ↥Tb => sitePoint (bwSite c)) := by
      intro c₁ c₂ heq; exact Classical.byContradiction fun hne => by
        have hcne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
        have hsp := hcell_gap c₁.1 c₂.1 (fun u hu v hv huv =>
          hTb_sep u (by rcases mem_insert.mp hu with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2)
            v (by rcases mem_insert.mp hv with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2) huv)
          hcne (bwSite c₁) (bwSite c₂) (2 * d) (2 * d) (by omega)
          (hbw_spec c₁).2 (hbw_spec c₂).2
          (hocc (mem_sdiff.mp (hTb_sub c₁.2)).1) (hocc (mem_sdiff.mp (hTb_sub c₂.2)).1)
        dsimp only at heq; rw [heq] at hsp; rcases hsp with h | h | h | h <;> omega
    have hWb_card : occ.card ≤ 18 * Wb.card := by
      dsimp only [Wb]; rw [card_image_of_injective _ hbw_inj, Finset.card_univ, Fintype.card_coe]; omega
    have hWb_in : ∀ p ∈ Wb, p ∈ Vcirc := by
      intro p hp; obtain ⟨c, _, rfl⟩ := mem_image.mp hp
      obtain ⟨a, ha, hax_d⟩ := (hbw_spec c).2
      have hci := hTb_sub c.2
      have hcb := hocc (mem_sdiff.mp hci).1
      obtain ⟨hcx, hcy⟩ := mem_product.mp hcb; rw [mem_Ico] at hcx hcy
      have hna := mt (fun h => mem_filter.mpr ⟨hcb, h⟩) (mem_sdiff.mp hci).2
      simp only [not_or, not_and] at hna
      have har : partStart L M c.1.1 ≤ a.1.1 ∧ a.1.1 < partStart L M (c.1.1 + 1) ∧
          partStart L M c.1.2 ≤ a.2.1 ∧ a.2.1 < partStart L M (c.1.2 + 1) :=
        (mem_cellRect_iff (by omega) hL (by omega) (by omega) a).mp (by rwa [← cellSites_eq_cellRect])
      simp only [siteDist] at hax_d
      refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, mem_Ico.mpr ⟨?_, ?_⟩⟩ <;> dsimp only [sitePoint, x0', x1', y0', y1']
      · split_ifs with h0
        · have : c.1.1 ≠ ax := fun h => hna.1 h h0
          have s1 := hstep_lo ax; have hm := partStart_mono (L := L) (M := M) (show ax + 1 ≤ c.1.1 by omega); omega
        · have : ax = 0 := by omega
          subst this; change partStart L M 0 ≤ (bwSite c).1.1; rw [partStart_zero]; omega
      · split_ifs with hM'
        · have : c.1.1 + 1 ≠ bx := fun h => hna.2.1 h hM'
          have s1 : partStart L M (bx - 1) + 20 * d ≤ x1 := by
            have := hstep_lo (bx - 1); rwa [show bx - 1 + 1 = bx by omega] at this
          have hm := partStart_mono (L := L) (M := M) (show c.1.1 + 1 ≤ bx - 1 by omega); omega
        · have : bx = M := by omega
          have hxL : x1 = L := by change partStart L M bx = L; rw [this, partStart_end hM]
          have := (bwSite c).1.2; omega
      · split_ifs with h0
        · have : c.1.2 ≠ ay := fun h => hna.2.2.1 h h0
          have s1 := hstep_lo ay; have hm := partStart_mono (L := L) (M := M) (show ay + 1 ≤ c.1.2 by omega); omega
        · have : ay = 0 := by omega
          subst this; change partStart L M 0 ≤ (bwSite c).2.1; rw [partStart_zero]; omega
      · split_ifs with hM'
        · have : c.1.2 + 1 ≠ by_ := fun h => hna.2.2.2 h hM'
          have s1 : partStart L M (by_ - 1) + 20 * d ≤ y1 := by
            have := hstep_lo (by_ - 1); rwa [show by_ - 1 + 1 = by_ by omega] at this
          have hm := partStart_mono (L := L) (M := M) (show c.1.2 + 1 ≤ by_ - 1 by omega); omega
        · have : by_ = M := by omega
          have hyL : y1 = L := by change partStart L M by_ = L; rw [this, partStart_end hM]
          have := (bwSite c).2.2; omega
    have hWb_sep : separated (2 * d + 1) Wb := by
      intro p1 hp1 p2 hp2 hne
      obtain ⟨c₁, _, rfl⟩ := mem_image.mp hp1; obtain ⟨c₂, _, rfl⟩ := mem_image.mp hp2
      have hcne : c₁.1 ≠ c₂.1 := fun h => hne (by rw [Subtype.ext h])
      exact hcell_gap c₁.1 c₂.1 (fun u hu v hv huv =>
        hTb_sep u (by rcases mem_insert.mp hu with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2)
          v (by rcases mem_insert.mp hv with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2) huv)
        hcne (bwSite c₁) (bwSite c₂) (2 * d) (2 * d) (by omega)
        (hbw_spec c₁).2 (hbw_spec c₂).2
        (hocc (mem_sdiff.mp (hTb_sub c₁.2)).1) (hocc (mem_sdiff.mp (hTb_sub c₂.2)).1)
    have hblack : Boxes Vcirc (st 0) d occ.card True :=
      mkClippedBoxes (by omega) (by omega) (st 0) Wb hWb_card hWb_in hWb_sep (fun p hp => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact iff_of_true (mem_image_of_mem _ (by simpa using (hbw_spec c).1)) trivial)
    -- White witnesses at step `off`: center pixel of each `c ∈ Tw`
    let wwSite : ↥Tw → Site L := fun c =>
      (⟨(partStart L M c.1.1 + partStart L M (c.1.1 + 1)) / 2, by
          have hcx := mem_Ico.mp (mem_product.mp (mem_sdiff.mp (hTw_sub c.2)).1).1
          have hx1c : partStart L M (c.1.1 + 1) ≤ L :=
            (partStart_mono (show c.1.1 + 1 ≤ M by omega)).trans_eq (partStart_end hM)
          have sx := hstep_lo c.1.1; omega⟩,
       ⟨(partStart L M c.1.2 + partStart L M (c.1.2 + 1)) / 2, by
          have hcy := mem_Ico.mp (mem_product.mp (mem_sdiff.mp (hTw_sub c.2)).1).2
          have hy1c : partStart L M (c.1.2 + 1) ≤ L :=
            (partStart_mono (show c.1.2 + 1 ≤ M by omega)).trans_eq (partStart_end hM)
          have sy := hstep_lo c.1.2; omega⟩)
    have hww_inCell : ∀ c : ↥Tw, wwSite c ∈ cellSites L d c.1 := fun c => by
      have hcb := (mem_sdiff.mp (hTw_sub c.2)).1
      obtain ⟨hcx, hcy⟩ := mem_product.mp hcb; rw [mem_Ico] at hcx hcy
      have sx := hstep_lo c.1.1; have sy := hstep_lo c.1.2
      rw [cellSites_eq_cellRect]
      have hw1 : (wwSite c).1.1 = (partStart L M c.1.1 + partStart L M (c.1.1 + 1)) / 2 := rfl
      have hw2 : (wwSite c).2.1 = (partStart L M c.1.2 + partStart L M (c.1.2 + 1)) / 2 := rfl
      refine (mem_cellRect_iff (by omega) hL (by omega) (by omega) _).mpr ?_
      change partStart L M c.1.1 ≤ _ ∧ _ < partStart L M (c.1.1 + 1) ∧
        partStart L M c.1.2 ≤ _ ∧ _ < partStart L M (c.1.2 + 1)
      omega
    let Ww : Finset Point := univ.image fun c : ↥Tw => sitePoint (wwSite c)
    have hww_inj : Function.Injective (fun c : ↥Tw => sitePoint (wwSite c)) := by
      intro c₁ c₂ heq; exact Classical.byContradiction fun hne => by
        have hcne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
        have hsp := hcell_gap c₁.1 c₂.1 (fun u hu v hv huv =>
          hTw_sep u (by rcases mem_insert.mp hu with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2)
            v (by rcases mem_insert.mp hv with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2) huv)
          hcne (wwSite c₁) (wwSite c₂) 0 0 (by omega)
          ⟨wwSite c₁, hww_inCell c₁, by rw [siteDist_self]⟩
          ⟨wwSite c₂, hww_inCell c₂, by rw [siteDist_self]⟩
          (mem_sdiff.mp (hTw_sub c₁.2)).1 (mem_sdiff.mp (hTw_sub c₂.2)).1
        dsimp only at heq; rw [heq] at hsp; rcases hsp with h | h | h | h <;> omega
    have hWw_card : occ.card ≤ 18 * Ww.card := by
      dsimp only [Ww]; rw [card_image_of_injective _ hww_inj, Finset.card_univ, Fintype.card_coe]; omega
    have hWw_in : ∀ p ∈ Ww, p ∈ Vcirc := by
      intro p hp; obtain ⟨c, _, rfl⟩ := mem_image.mp hp
      have hcb := (mem_sdiff.mp (hTw_sub c.2)).1
      obtain ⟨hcx, hcy⟩ := mem_product.mp hcb; rw [mem_Ico] at hcx hcy
      have sx := hstep_lo c.1.1; have sy := hstep_lo c.1.2
      have m1 := partStart_mono (L := L) (M := M) hcx.1
      have m2 := partStart_mono (L := L) (M := M) (show c.1.1 + 1 ≤ bx by omega)
      have m3 := partStart_mono (L := L) (M := M) hcy.1
      have m4 := partStart_mono (L := L) (M := M) (show c.1.2 + 1 ≤ by_ by omega)
      have hw1 : (sitePoint (wwSite c)).1 = (partStart L M c.1.1 + partStart L M (c.1.1 + 1)) / 2 := rfl
      have hw2 : (sitePoint (wwSite c)).2 = (partStart L M c.1.2 + partStart L M (c.1.2 + 1)) / 2 := rfl
      refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, mem_Ico.mpr ⟨?_, ?_⟩⟩
      · dsimp only [x0']; split_ifs <;> omega
      · dsimp only [x1']; split_ifs <;> omega
      · dsimp only [y0']; split_ifs <;> omega
      · dsimp only [y1']; split_ifs <;> omega
    have hWw_sep : separated (2 * d + 1) Ww := by
      intro p1 hp1 p2 hp2 hne
      obtain ⟨c₁, _, rfl⟩ := mem_image.mp hp1; obtain ⟨c₂, _, rfl⟩ := mem_image.mp hp2
      have hcne : c₁.1 ≠ c₂.1 := fun h => hne (by rw [Subtype.ext h])
      exact hcell_gap c₁.1 c₂.1 (fun u hu v hv huv =>
        hTw_sep u (by rcases mem_insert.mp hu with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2)
          v (by rcases mem_insert.mp hv with rfl | h; exact c₁.2; rw [mem_singleton.mp h]; exact c₂.2) huv)
        hcne (wwSite c₁) (wwSite c₂) 0 0 (by omega)
        ⟨wwSite c₁, hww_inCell c₁, by rw [siteDist_self]⟩
        ⟨wwSite c₂, hww_inCell c₂, by rw [siteDist_self]⟩
        (mem_sdiff.mp (hTw_sub c₁.2)).1 (mem_sdiff.mp (hTw_sub c₂.2)).1
    have hwhite : Boxes Vcirc (st 0) d occ.card False :=
      mkClippedBoxes (by omega) (by omega) (st 0) Ww hWw_card hWw_in hWw_sep (fun p hp => by
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        refine iff_of_false (fun hm => ?_) id
        obtain ⟨z, hz, hzp⟩ := mem_image.mp hm
        have hze : z = wwSite c := sitePoint_injective hzp
        rw [hze, add_zero] at hz
        obtain ⟨s0, hs0, hds⟩ := traj_prefix_dist V P (a := 0) (b := grpStart j + 4) (c := t₀)
          (Nat.zero_le _) (hgrp_bounds j) (by dsimp [t₀]; omega) S₀ ch (wwSite c) hz
        obtain ⟨a, ha, hda⟩ := ha0_dist S₀ hq.1 s0 hs0
        obtain ⟨c', hc', hac'⟩ := mem_biUnion.mp ha
        have hne_c : c' ≠ c.1 := fun h => (mem_sdiff.mp (hTw_sub c.2)).2 (h ▸ hc')
        obtain ⟨hc'x, hc'y⟩ := mem_product.mp (hocc hc'); rw [mem_Ico] at hc'x hc'y
        obtain ⟨hcx, hcy⟩ := mem_product.mp (mem_sdiff.mp (hTw_sub c.2)).1; rw [mem_Ico] at hcx hcy
        have har : partStart L M c'.1 ≤ a.1.1 ∧ a.1.1 < partStart L M (c'.1 + 1) ∧
            partStart L M c'.2 ≤ a.2.1 ∧ a.2.1 < partStart L M (c'.2 + 1) :=
          (mem_cellRect_iff (by omega) hL (by omega) (by omega) a).mp (by rwa [← cellSites_eq_cellRect])
        have sx := hstep_lo c.1.1; have sy := hstep_lo c.1.2
        have hw1 : (wwSite c).1.1 = (partStart L M c.1.1 + partStart L M (c.1.1 + 1)) / 2 := rfl
        have hw2 : (wwSite c).2.1 = (partStart L M c.1.2 + partStart L M (c.1.2 + 1)) / 2 := rfl
        have hdist_le : siteDist a (wwSite c) ≤ d := by
          have := siteDist_triangle a s0 (wwSite c); omega
        dsimp only [siteDist] at hdist_le
        have hcord : c'.1 + 1 ≤ c.1.1 ∨ c.1.1 + 1 ≤ c'.1 ∨ c'.2 + 1 ≤ c.1.2 ∨ c.1.2 + 1 ≤ c'.2 :=
          Classical.byContradiction fun h => by push_neg at h; exact hne_c (Prod.ext (by omega) (by omega))
        rcases hcord with h | h | h | h
        · have := partStart_mono (L := L) (M := M) h; omega
        · have := partStart_mono (L := L) (M := M) h; omega
        · have := partStart_mono (L := L) (M := M) h; omega
        · have := partStart_mono (L := L) (M := M) h; omega)
    { V := Vcirc, E := E, g := lg.length, edge := listEdgeFn lg, state := st
      rect := hrect_c, closed := hcross_c, all := hall, sweep := hsweep
      black := hblack, white := hwhite }
  -- Assemble `RectanglePaths Z mass`
  refine ⟨{
    d := d, k := occ.card, n := n, size := hk_le, count := surv.card
    path := fun a j => mkSweep (eqvSurv a) j
    w := fun a => a₀ (eqvSurv a).1.1 * (1 / 2 : ℝ) ^ es.length
    pos := fun a => mul_nonneg (swapFlow_nonneg U _ _ _) (by positivity)
    norm := by
      rw [Equiv.sum_comp eqvSurv (fun q : ↥surv => a₀ q.1.1 * (1 / 2 : ℝ) ^ es.length),
        Finset.sum_coe_sort surv (fun q => a₀ q.1 * (1 / 2 : ℝ) ^ es.length)]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ surv)
        (fun q _ _ => mul_nonneg (swapFlow_nonneg U _ _ _) (by positivity))).trans ?_
      rw [Fintype.sum_prod_type]
      apply le_of_eq
      apply sum_congr rfl; intro S₀ _
      change ∑ _ : Fin es.length → Bool, a₀ S₀ * (1 / 2 : ℝ) ^ es.length = a₀ S₀
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_left_comm, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat,
        mul_inv_cancel₀ (by positivity), mul_one]
    branch := by
      -- Express `mass` via `flowFrom_eq_traj_sum`
      have hlen_full : (rectTermEdges L d V P).length = lateLen + es.length := by
        rw [hfull_eq, List.length_append, List.length_reverse, add_comm]
      have hmass_eq : mass = ∑ S : Finset (Site L),
          flowFrom a₀ es S * (if perm S then 1 else 0) := by
        unfold mass rectSwapMass
        simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
        rw [← Finset.sum_filter]
        refine sum_congr rfl fun S _ => ?_
        have h := swapFlow_append_eq_flowFrom U late.reverse es S
        rw [← hrev_eq, List.length_reverse] at h
        simpa only [late, lateLen, es, hlen_full, rectHeisSeq, List.length_reverse] using h
      rw [hmass_eq, flowFrom_eq_traj_sum a₀ es (fun S => if perm S then 1 else 0)]
      rw [Equiv.sum_comp eqvSurv (fun q : ↥surv =>
            a₀ q.1.1 * (1 / 2 : ℝ) ^ es.length * (4 / 5 : ℝ) ^ ∑ j, updates (mkSweep q j)),
          ← Fintype.sum_prod_type']
      rw [← Finset.sum_subset (subset_univ surv) (fun q _ hqn => by
        by_cases hp : perm (trajState es q.1 q.2 es.length)
        · have ha0_le : a₀ q.1 ≤ 0 := le_of_not_gt fun hpos =>
            hqn (mem_filter.mpr ⟨mem_univ q, hpos, hp⟩)
          have ha0_eq : a₀ q.1 = 0 := ha0_le.antisymm (swapFlow_nonneg U _ _ _)
          rw [ha0_eq, zero_mul, zero_mul, zero_mul]
        · rw [if_neg hp, mul_zero])]
      rw [← Finset.sum_coe_sort surv (fun q =>
        a₀ q.1 * (1 / 2 : ℝ) ^ es.length * (4 / 5 : ℝ) ^ (activeIdx es q.1 q.2).card *
          if perm (trajState es q.1 q.2 es.length) then 1 else 0)]
      apply sum_le_sum; rintro ⟨q, hq⟩ _
      have hqp := (mem_filter.mp hq).2
      rw [if_pos hqp.2, mul_one]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hqp.1.le (by positivity))
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      -- Sum of per-group `updates` is `≤ (activeIdx es q.1 q.2).card`
      have hsub_u : (univ : Finset (Fin n)).biUnion (fun j =>
          (active (mkSweep ⟨q, hq⟩ j).g (mkSweep ⟨q, hq⟩ j).edge (mkSweep ⟨q, hq⟩ j).state).image
            (fun k => grpOff j + k)) ⊆ activeIdx es q.1 q.2 := by
        intro idx hidx
        obtain ⟨j, _, hk⟩ := mem_biUnion.mp hidx
        obtain ⟨k, hka, rfl⟩ := mem_image.mp hk
        obtain ⟨hkr, hkdiff⟩ := mem_filter.mp hka
        have hkl : k < (grpList j).length := by
          have h1 : k < (grpList j |>.map ptEdge).length := mem_range.mp hkr
          rwa [List.length_map] at h1
        have hlt : grpOff j + k < es.length := lt_of_lt_of_le (Nat.add_lt_add_left hkl _) (hgrp_off_le j)
        refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
        rw [dif_pos hlt, hgrp_get j k hkl]
        dsimp only [mkSweep] at hkdiff
        rw [listEdgeFn, List.getElem?_eq_getElem (by simpa using hkl), List.getElem_map] at hkdiff
        simpa only [Option.getD_some, ptEdge, mem_image, sitePoint_injective.eq_iff,
          exists_eq_right] using hkdiff
      have hdisj_u : Set.PairwiseDisjoint (↑(univ : Finset (Fin n)) : Set (Fin n))
          (fun j => (active (mkSweep ⟨q, hq⟩ j).g (mkSweep ⟨q, hq⟩ j).edge (mkSweep ⟨q, hq⟩ j).state).image
            (fun k => grpOff j + k)) := by
        have horder : ∀ j₁ j₂ : Fin n, j₁.1 < j₂.1 → grpOff j₁ + (grpList j₁).length ≤ grpOff j₂ := by
          intro j₁ j₂ hlt
          have hs : grpStart j₂ + 4 ≤ grpStart j₁ := by dsimp [grpStart]; omega
          have he : termEdgesRange L d V P (grpStart j₂ + 4) t₀ =
              termEdgesRange L d V P (grpStart j₂ + 4) (grpStart j₁) ++
              termEdgesRange L d V P (grpStart j₁) (grpStart j₁ + 4) ++
              termEdgesRange L d V P (grpStart j₁ + 4) t₀ := by
            rw [← termEdgesRange_append L d V P hs (by omega),
              ← termEdgesRange_append L d V P (by omega) (hgrp_bounds j₁)]
          have := congrArg List.length he
          simp only [grpOff, grpList, List.length_reverse, List.length_append] at this ⊢; omega
        intro j₁ _ j₂ _ hne
        refine disjoint_left.mpr fun idx h1 h2 => ?_
        obtain ⟨k₁, hk1, rfl⟩ := mem_image.mp h1
        obtain ⟨k₂, hk2, heq⟩ := mem_image.mp h2
        have hl1 : k₁ < (grpList j₁).length := by
          have h1 : k₁ < ((grpList j₁).map ptEdge).length := mem_range.mp (mem_filter.mp hk1).1
          rwa [List.length_map] at h1
        have hl2 : k₂ < (grpList j₂).length := by
          have h2 : k₂ < ((grpList j₂).map ptEdge).length := mem_range.mp (mem_filter.mp hk2).1
          rwa [List.length_map] at h2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have := horder j₁ j₂ h; omega
        · have := horder j₂ j₁ h; omega
      calc ∑ j : Fin n, updates (mkSweep ⟨q, hq⟩ j)
          = ∑ j : Fin n, ((active (mkSweep ⟨q, hq⟩ j).g (mkSweep ⟨q, hq⟩ j).edge (mkSweep ⟨q, hq⟩ j).state).image
              (fun k => grpOff j + k)).card :=
            sum_congr rfl fun j _ => (card_image_of_injective _ (add_right_injective _)).symm
        _ = ((univ : Finset (Fin n)).biUnion _).card := (card_biUnion hdisj_u).symm
        _ ≤ (activeIdx es q.1 q.2).card := card_le_card hsub_u
  }, rfl, rfl⟩

end
end FinalLayer.Repaired
