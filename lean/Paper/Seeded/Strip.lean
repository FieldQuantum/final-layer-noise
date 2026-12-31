import Paper.Seeded.FinitePrecision

/-! Geometry of the two actual joint-probability queries per retained site. The cost
parameter below counts two-qubit gate occurrences crossing a column boundary. -/
set_option autoImplicit false
namespace Paper.Seeded.Strip
open Finset FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.LightCone Paper.Seeded.CircuitDisintegration
open Paper.Seeded.MainTheorems Paper.Seeded.FinitePrecision
open scoped Classical
noncomputable section

variable {L d : ℕ}

/-- Diagonal projector for the window record and one value of the next bit. -/
def event (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (ψ : State (Site L)) : State (Site L) := fun z =>
  let y := (configBoolEquiv (Site L)).symm z
  if agreeOn A x y ∧ y i = s then ψ z else 0

theorem event_supported (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    SupportedOn (insert i A) (event A i x s) := by
  intro e U ψ h₁ h₂
  funext z
  have hu (a : EdgeSpace) (v : Site L) (hv : v ∈ insert i A) :
      (configBoolEquiv (Site L)).symm (Function.update (Function.update z e.2 a.2) e.1 a.1) v =
        (configBoolEquiv (Site L)).symm z v := by
    have h₁' : v ≠ e.1 := fun h => h₁ (h ▸ hv)
    have h₂' : v ≠ e.2 := fun h => h₂ (h ▸ hv)
    simp [configBoolEquiv, h₁', h₂']
  have ha (a : EdgeSpace) :
      agreeOn A x ((configBoolEquiv (Site L)).symm
        (Function.update (Function.update z e.2 a.2) e.1 a.1)) ↔
      agreeOn A x ((configBoolEquiv (Site L)).symm z) := by
    exact ⟨fun h v hv => (hu a v (mem_insert_of_mem hv)).symm.trans (h v hv),
           fun h v hv => (hu a v (mem_insert_of_mem hv)).trans (h v hv)⟩
  unfold event applyGate
  simp only [ha, fun a => hu a i (mem_insert_self _ _)]
  split <;> simp_all only [↓reduceIte, mul_zero, sum_const_zero]

theorem joint_eq_inner (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool)
    (ψ : State (Site L)) :
    joint (bornProb ψ) A i x s = (innerState ψ (event A i x s ψ)).re := by
  unfold joint innerState
  rw [sum_filter, ← Equiv.sum_comp (configBoolEquiv (Site L)), Complex.re_sum]
  apply sum_congr rfl
  intro y _
  simp only [event, Equiv.symm_apply_apply, bornProb]
  split
  · rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp

abbrev Layer (L : ℕ) := List (Site L × Site L × Gate EdgeSpace)

def queryCone (L d : ℕ) (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) : List (Layer L) :=
  backwardCone (insert i (retainedWindow T w i)) (circuitLayers L d U)

theorem joint_on_backwardCone (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    joint (circuitBorn L d U) A i x s =
      joint (bornProb (applyLayers (backwardCone (insert i A) (circuitLayers L d U))
        (ketZero (Site L)))) A i x s := by
  have hstate : circuitState L d U = applyLayers (circuitLayers L d U) (ketZero (Site L)) :=
    (applyLayers_circuitLayers L d U (ketZero (Site L))).symm
  rw [circuitBorn, hstate, joint_eq_inner, joint_eq_inner,
      innerState_backwardCone_eq _ (circuitLayers_valid L d U) _ _ (event_supported _ _ _ _)]

/-- Both unnormalized joint probabilities agree exactly after deleting the gates
outside the query cone. This equality also covers records of probability zero. -/
theorem joint_on_cone (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool) :
    joint (circuitBorn L d U) (retainedWindow T w i) i x s =
      joint (bornProb (applyLayers (queryCone L d U T w i) (ketZero (Site L))))
        (retainedWindow T w i) i x s :=
  joint_on_backwardCone U _ i x s

theorem cone_sublist (ls : List (Layer L)) (A : Finset (Site L)) :
    (backwardCone A ls).flatten.Sublist ls.flatten := by
  induction ls using List.reverseRecOn generalizing A with
  | nil => exact List.Sublist.refl _
  | append_singleton prev l ih =>
    rw [backwardCone_append_singleton]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (ih _).append List.filter_sublist

private theorem endpoints (ls : List (Layer L)) (h : ∀ l ∈ ls, ValidLayer l)
    (A : Finset (Site L)) :
    ∀ g ∈ (backwardCone A ls).flatten, g.1 ∈ ball A ls.length ∧ g.2.1 ∈ ball A ls.length := by
  induction ls using List.reverseRecOn generalizing A with
  | nil => simp [backwardCone_nil]
  | append_singleton prev l ih =>
    intro g hg
    rw [backwardCone_append_singleton] at hg
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_filter, decide_eq_true_eq] at hg
    simp only [List.length_append, List.length_singleton]
    rcases hg with hp | ⟨hl, ha⟩
    · have hb := ih (fun m hm => h m (by simp [hm])) (ball A 1) g hp
      have hsub : ball (ball A 1) prev.length ⊆ ball A (prev.length + 1) := by
        rw [Nat.add_comm]
        exact ball_ball_subset _ _ _
      exact ⟨hsub hb.1, hsub hb.2⟩
    · have hb := edge_in_ball_one (e := (g.1,g.2.1)) ((h l (by simp)).1 g hl).2 ha
      have hsub : ball A 1 ⊆ ball A (prev.length + 1) := ball_mono (by omega)
      exact ⟨hsub hb.1, hsub hb.2⟩

def wires (ls : List (Layer L)) : List (Site L × Site L) :=
  ls.flatten.map fun g => (g.1, g.2.1)

theorem query_sublist (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    (wires (queryCone L d U T w i)).Sublist (circuitEdges L d) := by
  have h := (cone_sublist (circuitLayers L d U) (insert i (retainedWindow T w i))).map
    (fun g => (g.1, g.2.1))
  rw [circuitLayers_flatten] at h
  have he : (zipGates (circuitEdges L d) U).map (fun g => (g.1,g.2.1)) = circuitEdges L d := by
    apply List.ext_getElem
    · simp [zipGates]
    · intro j hj hj'
      simp [zipGates]
  rw [he] at h
  exact h

theorem query_inside (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ e ∈ wires (queryCone L d U T w i),
      e.1 ∈ ball (insert i (windowOf w i)) d ∧ e.2 ∈ ball (insert i (windowOf w i)) d := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  have h := endpoints _ (circuitLayers_valid L d U) (insert i (retainedWindow T w i)) g hg
  rw [circuitLayers_length] at h
  have hsub : ball (insert i (retainedWindow T w i)) d ⊆ ball (insert i (windowOf w i)) d := by
    intro v hv
    obtain ⟨_, y, hy, hd⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ v, y, insert_subset_insert i inter_subset_right hy, hd⟩
  exact ⟨hsub h.1, hsub h.2⟩

/-- A transverse cut separates columns strictly below c from columns at least c. -/
def crosses (c : ℕ) (e : Site L × Site L) : Bool :=
  decide ((e.1.2.val < c ∧ c ≤ e.2.2.val) ∨ (e.2.2.val < c ∧ c ≤ e.1.2.val))

private theorem crossing_column {r : Fin 4} {c : ℕ} {e : Site L × Site L}
    (h : e ∈ matchingEdges L r) (hc : crosses c e = true) : e.1.2.val + 1 = c := by
  simp only [crosses, decide_eq_true_eq] at hc
  fin_cases r <;> simp [matchingEdges, mem_horizMatching, mem_vertMatching] at h <;> omega

/-- Within a layer the row identifies a crossing gate uniquely. Counting a list,
rather than a set of edges over the whole circuit, retains repeated gate occurrences. -/
private theorem layer_cut (r : Fin 4) (c : ℕ) (rows : Finset ℕ) :
    ((matchingEdges L r).filter
      (fun e => crosses c e && decide (e.1.1.val ∈ rows))).length ≤ rows.card := by
  let f (e : Site L × Site L) := crosses c e && decide (e.1.1.val ∈ rows)
  rw [← List.toFinset_card_of_nodup ((matchingEdges_nodup L r).filter f)]
  have hm (e : Site L × Site L) (he : e ∈ ((matchingEdges L r).filter f).toFinset) :
      e ∈ matchingEdges L r ∧ crosses c e = true ∧ e.1.1.val ∈ rows := by
    simpa only [List.mem_toFinset, List.mem_filter, f, Bool.and_eq_true, decide_eq_true_eq] using he
  apply card_le_card_of_injOn (fun e => e.1.1.val) (fun e he => (hm e he).2.2)
  intro a ha b hb he
  obtain ⟨hma, hca, _⟩ := hm a ha
  obtain ⟨hmb, hcb, _⟩ := hm b hb
  have hcol := (crossing_column hma hca).trans (crossing_column hmb hcb).symm
  by_contra hne
  exact (matchingEdges_disjoint hma hmb hne).1
    (Prod.ext (Fin.ext he) (Fin.ext (Nat.add_right_cancel hcol)))

private theorem grid_cut (L d c : ℕ) (rows : Finset ℕ) :
    ((circuitEdges L d).filter
      (fun e => crosses c e && decide (e.1.1.val ∈ rows))).length ≤ d * rows.card := by
  unfold circuitEdges
  rw [List.filter_flatMap]
  suffices ∀ ts : List ℕ, (ts.flatMap fun t =>
      (matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩).filter
        (fun e => crosses c e && decide (e.1.1.val ∈ rows))).length ≤ ts.length * rows.card by
    simpa only [List.length_range] using this (List.range d)
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (layer_cut _ _ _)

/-- Uniform in the erased positions, the target site, and the location of the cut. -/
theorem query_cut (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (c : ℕ) :
    ((wires (queryCone L d U T w i)).filter (crosses c)).length ≤ d * (w + 2 * d + 1) := by
  let rows := (ball (insert i (windowOf w i)) d).image fun x => x.1.val
  have hr : rows.card ≤ w + 2 * d + 1 := (backward_cone_strip_height (w := w) (d := d) i).2
  have ha : (wires (queryCone L d U T w i)).filter (fun e => decide (e.1.1.val ∈ rows)) =
      wires (queryCone L d U T w i) := by
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true (mem_image_of_mem _ (query_inside U T w i e he).1)
  have hsub := (query_sublist U T w i).filter (fun e => decide (e.1.1.val ∈ rows))
  rw [ha] at hsub
  have h := (hsub.filter (crosses c)).length_le
  rw [List.filter_filter] at h
  exact h.trans ((grid_cut L d c rows).trans (Nat.mul_le_mul_left d hr))

open Real Paper.Seeded.AdaptiveWindow

/-- Number of assignments if one uses D labels per crossing. This is a bound on the
cut state space, with no RAM model or assumption about time per assignment. -/
theorem query_cut_polynomial {D K x : ℝ} (hD : 1 ≤ D) (hK : 0 ≤ K) (hx : 1 ≤ x)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace)
    (T : Finset (Site L)) (i : Site L) (c : ℕ) :
    let w := window L (K * log x)
    D ^ ((wires (queryCone L d U T w i)).filter (crosses c)).length ≤
      exp (log D * d * (5 + 2 * d)) * x ^ ⌈log D * d * (4 * K)⌉₊ := by
  intro w
  apply (pow_le_pow_right₀ hD (query_cut U T w i c)).trans
  apply le_trans _ (strip_factor (log_nonneg hD) hK hx L d)
  have h := exp_nat_mul (log D) (d * (w + 2 * d + 1))
  rw [exp_log (by linarith : 0 < D)] at h
  rw [← h, exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

end
end Paper.Seeded.Strip
