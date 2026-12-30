import Paper.ShellCutCoefficient
import Paper.ShellCutLink

/-!
# A joint Pauli trajectory and every swap trajectory in S11

The Pauli trajectory is chosen once at a retained input swap label H,
independently of which swap history reaches H. Traces for different
occupied sites need not be injective. All statements apply at every
intermediate gate, including intermediate points within one layer.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.DepthGeometry
open scoped Classical
noncomputable section

section Path
variable {A : Type} {P : ℕ → A → Prop} {K : ℕ → A → A → Prop}
  {t : ℕ} {f : ℕ → A}

/-- A time-dependent path with a prescribed predicate at each vertex. -/
structure Path (P : ℕ → A → Prop) (K : ℕ → A → A → Prop) (t : ℕ) (f : ℕ → A) : Prop where
  visit : ∀ j ≤ t, P j (f j)
  step : ∀ j < t, K j (f j) (f (j+1))

theorem Path.append (h : Path P K t f) {x : A} (hx : P (t+1) x) (hk : K t (f t) x) :
    ∃ g, Path P K (t+1) g ∧ g 0 = f 0 ∧ g (t+1) = x := by
  let g (j : ℕ) := if j ≤ t then f j else x
  have ge (j) (hj : j ≤ t) : g j = f j := if_pos hj
  have gl : g (t+1) = x := if_neg (by omega)
  refine ⟨g,⟨?_,?_⟩,ge _ (Nat.zero_le t),gl⟩
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl|hj'
    · exact gl.symm ▸ hx
    rw [ge _ (by omega)]
    exact h.visit _ (by omega)
  · intro j hj
    by_cases hj' : j = t
    · subst j
      rw [ge _ le_rfl,gl]
      exact hk
    rw [ge _ (by omega), ge _ (by omega)]
    exact h.step _ (by omega)

theorem path_forward (hs : ∀ j < t, ∀ x, P j x → ∃ y, P (j+1) y ∧ K j x y)
    (x : A) (hx : P 0 x) : ∃ f, Path P K t f ∧ f 0 = x := by
  induction t with
  | zero =>
    exact ⟨fun _ => x, ⟨fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact hx,
      fun _ hj => by omega⟩,rfl⟩
  | succ t ih =>
    obtain ⟨f,hf,hf₀⟩ := ih (fun j hj => hs j (by omega))
    obtain ⟨y,hy,hk⟩ := hs t (by omega) _ (hf.visit _ le_rfl)
    obtain ⟨g,hg,hg₀,_⟩ := hf.append hy hk
    exact ⟨g,hg,hg₀.trans hf₀⟩

theorem path_backward (hs : ∀ j < t, ∀ y, P (j+1) y → ∃ x, P j x ∧ K j x y)
    (y : A) (hy : P t y) : ∃ f, Path P K t f ∧ f t = y := by
  induction t generalizing y with
  | zero =>
    exact ⟨fun _ => y, ⟨fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact hy,
      fun _ hj => by omega⟩,rfl⟩
  | succ t ih =>
    obtain ⟨x,hx,hk⟩ := hs t (by omega) y hy
    obtain ⟨f,hf,hft⟩ := ih (fun j hj => hs j (by omega)) _ hx
    rw [← hft] at hk
    obtain ⟨g,hg,_,hgt⟩ := hf.append hy hk
    exact ⟨g,hg,hgt⟩

end Path

variable {W : Type} [DecidableEq W] [Fintype W] {t : ℕ}

def PauliTrajectory (E : ℕ → Matching W) (c : Word W → ℝ) (t : ℕ)
    (p : ℕ → Word W) : Prop :=
  Path (fun j q => 0 < evolve E c j q) (fun j a b => 0 < layerKernel (E j) a b) t p

def SwapTrajectory (e : ℕ → W × W) (t : ℕ) (S : ℕ → Finset W) : Prop :=
  ∀ j < t, 0 < labelWeight (e j) (S j) (S (j+1))

def Trace (E : ℕ → Matching W) (t : ℕ) (S : ℕ → Finset W) (u : ℕ → W) : Prop :=
  Path (fun j x => x ∈ S j) (fun j => nearby (E j)) t u

private theorem positive_predecessor {A : Type} [Fintype A] {f k : A → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hs : 0 < ∑ a, f a * k a) :
    ∃ a, 0 < f a ∧ 0 < k a := by
  have h : ∃ a, 0 < f a * k a := by
    by_contra! hn
    exact not_le_of_gt hs (sum_nonpos fun a _ => hn a)
  obtain ⟨a,ha⟩ := h
  have hk := pos_of_mul_pos_right ha (hf a)
  exact ⟨a,pos_of_mul_pos_left ha hk.le,hk⟩

theorem pauli_exists (E : ℕ → Matching W) (c : Word W → ℝ)
    (hc : ∀ q, 0 ≤ c q) {q : Word W} (hq : 0 < evolve E c t q) :
    ∃ p, PauliTrajectory E c t p ∧ p t = q := by
  refine path_backward (fun j _ q' hq' => ?_) q hq
  rw [evolve] at hq'
  exact positive_predecessor (evolve_nonneg E hc j) hq'

theorem swap_exists (e : ℕ → W × W) (U : Finset W)
    {H : Finset W} (hH : 0 < swapFlow U e t H) :
    ∃ S, SwapTrajectory e t S ∧ S 0 ⊆ U ∧ S t = H := by
  have hs (j : ℕ) (_ : j < t) (T : Finset W) (ht : 0 < swapFlow U e (j+1) T) :
      ∃ S, 0 < swapFlow U e j S ∧ 0 < labelWeight (e j) S T := by
    rw [swapFlow] at ht
    exact positive_predecessor (flow_nonneg U e j) ht
  obtain ⟨S,hS,hSt⟩ := path_backward
    (P := fun j T => 0 < swapFlow U e j T) (K := fun j S T => 0 < labelWeight (e j) S T)
    hs H hH
  refine ⟨S,hS.step,?_,hSt⟩
  have hz := hS.visit 0 (Nat.zero_le t)
  rw [swapFlow,seed_value] at hz
  split at hz
  · assumption
  exact (lt_irrefl _ hz).elim

omit [Fintype W] in
theorem swap_predecessor {e : W × W} {S T : Finset W} (h : 0 < labelWeight e S T)
    (y : W) (hy : y ∈ T) : ∃ x ∈ S, nearby {e} x y := by
  by_cases hs : y ∈ S
  · exact ⟨y,hs,Or.inl rfl⟩
  have hn : S ≠ T := by rintro rfl; exact hs hy
  have hc : clearEdge e S ≠ T := by
    rintro rfl
    exact hs (mem_erase.mp (mem_erase.mp hy).2).2
  simp only [labelWeight,moveSwap,if_neg hn,if_neg hc] at h
  split_ifs at h with he hf
  · exact (lt_irrefl _ h).elim
  · rw [← hf,fillEdge,mem_insert,mem_insert] at hy
    have hw : e.1 ∈ S ∨ e.2 ∈ S := by tauto
    rcases hw with h₁|h₂
    · refine ⟨e.1,h₁,?_⟩
      rcases hy with rfl|rfl|hy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (mem_singleton.mpr rfl))
      · exact (hs hy).elim
    · refine ⟨e.2,h₂,?_⟩
      rcases hy with rfl|rfl|hy
      · exact Or.inr (Or.inr (mem_singleton.mpr rfl))
      · exact Or.inl rfl
      · exact (hs hy).elim
  · norm_num at h

theorem PauliTrajectory.descendant {E : ℕ → Matching W} {c : Word W → ℝ}
    {p : ℕ → Word W} (h : PauliTrajectory E c t p) {x : W} (hx : x ∈ wordSupport (p 0)) :
    ∃ u, Trace E t (fun j => wordSupport (p j)) u ∧ u 0 = x := by
  refine path_forward (fun j hj y hy => ?_) x hx
  obtain ⟨z,hz,hp⟩ := successor_site (Path.step h j hj) y (mem_filter.mp hy).2
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,hp⟩,hz⟩

omit [Fintype W] in
theorem SwapTrajectory.predecessor {e : ℕ → W × W} {S : ℕ → Finset W}
    (h : SwapTrajectory e t S) {x : W} (hx : x ∈ S t) :
    ∃ u, Trace (fun j => {e j}) t S u ∧ u t = x :=
  path_backward (fun j hj y hy => swap_predecessor (h j hj) y hy) x hx

omit [Fintype W] [DecidableEq W] in
theorem Trace.segment {E : ℕ → Matching W} {S : ℕ → Finset W} {u : ℕ → W}
    (h : Trace E t S u) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ t) :
    u b ∈ cone E {u a} t := by
  have hs (x : W) (j : ℕ) : x ∈ cone E {x} j := by
    induction j with
    | zero => exact Set.mem_singleton _
    | succ j ih => exact ⟨x,ih,Or.inl rfl⟩
  have hp : u b ∈ cone E {u a} b := by
    induction b, ha using Nat.le_induction with
    | base => exact hs _ _
    | succ b _ ih => exact ⟨u b,ih (by omega),Path.step h b (by omega)⟩
  have hm {A : Set W} {x : W} {i j : ℕ} (hi : i ≤ j) (hx : x ∈ cone E A i) :
      x ∈ cone E A j := by
    induction j, hi using Nat.le_induction with
    | base => exact hx
    | succ j _ ih => exact ⟨x,ih,Or.inl rfl⟩
  exact hm hb hp

namespace Cut

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d) (h : Nonempty C.Wire)
  {S : ℕ → Finset C.Wire} {u : ℕ → C.Wire}

theorem trace_speed (hσ : Cyclic σ)
    (hu : Trace (fun j => {C.edge h j}) C.activeList.length S u)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ C.activeList.length) :
    Reach (fun _ => d/2+1) (C.point (u a)) (C.point (u b)) :=
  C.cone_speed h hσ _ _ (hu.segment ha hb)

/-- At one retained input label, first choose the initial support and an
entire positive Pauli history. For each non-idle site choose its trace.
Only then choose an arbitrary swap history reaching this input label.
The second trace follows the ones of this history on every gate slice. -/
theorem ordered_trajectories (hσ : Cyclic σ) (M : Finset (Site L))
    (keep : Finset ↥(C.allowed ∩ M) → Prop) (a : C.Pattern M)
    {H : Finset C.Wire} (hH : H ∈ retainedLabels (C.inputCoeff M keep h a)) :
    let t := C.activeList.length
    let E := fun j => ({C.edge h j} : Matching C.Wire)
    let c := selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a)
    ∃ p, PauliTrajectory E c t p ∧ wordSupport (p 0) ∈ C.family M keep a ∧
      wordSupport (p t) ⊆ H ∧
      ∀ x ∈ wordSupport (p 0), ∃ u, Trace E t (fun j => wordSupport (p j)) u ∧
        u 0 = x ∧ ∀ S, SwapTrajectory (C.edge h) t S → S t = H →
        ∃ v, Trace E t S v ∧ v t = u t ∧ ∀ j ≤ t,
          Reach (fun _ => d+2) (C.point x) (C.point (v j)) := by
  intro t E c
  obtain ⟨q,hq,hsub⟩ := (mem_retainedLabels _ _).mp hH
  obtain ⟨p,hp,hpt⟩ := pauli_exists E c (fun z => (selected_bound _ _ _ z).1) hq
  have h₀ : wordSupport (p 0) ∈ C.family M keep a := by
    have h' : 0 < c (p 0) := Path.visit hp 0 (Nat.zero_le _)
    unfold c selected at h'
    split at h'
    · exact And.left ‹wordSupport (p 0) ∈ C.family M keep a ∧ _›
    exact (lt_irrefl _ h').elim
  have hpH : wordSupport (p t) ⊆ H := by rwa [hpt]
  refine ⟨p,hp,h₀,hpH,?_⟩
  intro x hx
  obtain ⟨u,hu,hu₀⟩ := hp.descendant hx
  refine ⟨u,hu,hu₀,?_⟩
  intro T hT hTt
  have hmem : u t ∈ T t := by
    rw [hTt]
    exact hpH (Path.visit hu t le_rfl)
  obtain ⟨v,hv,hvt⟩ := hT.predecessor hmem
  refine ⟨v,hv,hvt,?_⟩
  intro j hj
  have ha := C.trace_speed h hσ hu (Nat.zero_le t) le_rfl
  have hb := C.trace_speed h hσ hv hj le_rfl
  rw [hu₀] at ha
  rw [hvt] at hb
  exact (ha.trans hb.symm).mono (by intro b; simp only [Pi.add_apply]; omega)

end Cut

namespace Family

variable {L d ℓ r : ℕ} (F : Family L d ℓ (Fin r)) {σ : ℕ → Fin 4}
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ)
  (h : Nonempty (F.cut σ hw).Wire)

/-- The trace cannot cross between two boxes. -/
theorem same_box {S : ℕ → Finset (F.cut σ hw).Wire} {u : ℕ → (F.cut σ hw).Wire}
    (hu : Trace (fun j => {(F.cut σ hw).edge h j}) (F.cut σ hw).activeList.length S u)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ (F.cut σ hw).activeList.length) :
    F.tag σ hw (u j) = F.tag σ hw (u i) := by
  let E := fun k => ({(F.cut σ hw).edge h k} : Matching (F.cut σ hw).Wire)
  have hin (k) (hk : k < (F.cut σ hw).activeList.length) (e) (he : e ∈ E k) :
      F.tag σ hw e.1 = F.tag σ hw e.2 := by
    rw [mem_singleton.mp he]
    exact F.edge_inside σ hw h k hk
  exact cone_tag (F.tag σ hw) E _ hin _ {u i}
    (fun x hx => congrArg _ (Set.mem_singleton_iff.mp hx)) _ (hu.segment hi hj)

/-- Each local record passes its entire support test before choosing
a swap trajectory or a slice. Its trace is visible in that same box. -/
theorem all_slices (hσ : Cyclic σ) (M : Finset (Site L)) (allow : Fin r → Labels → Prop)
    (a : (F.cut σ hw).Pattern M) {H : Finset (F.cut σ hw).Wire}
    (hH : H ∈ retainedLabels ((F.cut σ hw).inputCoeff M (F.Accept allow) h a))
    (hpos : 0 < swapFlow (F.cut σ hw).relaxedSites ((F.cut σ hw).edge h)
      (F.cut σ hw).activeList.length H) :
    let C := F.cut σ hw
    let t := C.activeList.length
    (∃ S, SwapTrajectory (C.edge h) t S ∧ S 0 ⊆ C.relaxedSites ∧ S t = H) ∧
      ∀ i, ∃ X, allow i X ∧
        ∀ S, SwapTrajectory (C.edge h) t S → S t = H → ∀ j ≤ t,
          ∀ x ∈ X \ F.J σ i, ∃ y ∈ S j,
            C.point y ∈ (F.V i).sites ∧ Reach (fun _ => d+2) x (C.point y) := by
  intro C t
  refine ⟨swap_exists _ _ hpos,?_⟩
  obtain ⟨p,_,hp,_,hu⟩ := C.ordered_trajectories h hσ M (F.Accept allow) a hH
  intro i
  obtain ⟨X,hX,hx⟩ := F.witness σ hw M allow a _ hp i
  refine ⟨X,hX,?_⟩
  intro T hT ht j hj x hx'
  obtain ⟨w,hw',hi,rfl⟩ := hx x hx'
  obtain ⟨u,ht₁,hu₀,hback⟩ := hu w hw'
  obtain ⟨v,ht₂,hvu,hd⟩ := hback T hT ht
  refine ⟨v j, Path.visit ht₂ j hj, (F.tag_eq σ hw _ i).mp ?_, hd j hj⟩
  rw [← F.same_box hw h ht₂ hj le_rfl, hvu, F.same_box hw h ht₁ (Nat.zero_le t) le_rfl,
    hu₀, hi]

end Family

end
end Paper.ShellCut
