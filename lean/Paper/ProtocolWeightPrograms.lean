import Paper.ProtocolWeightPrefix

/-!
# SM S9. Assemble any number of independent patch programs

Tagging each local instruction with its patch and concatenating the
programs preserves exactly the state on every patch. This handles the
three-patch and four-patch experiments with the same construction.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Paper.Circuit Paper.Empirical.Patch Paper.Empirical.Conditional
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]

section Assemble

variable (gs : ∀ r, List (Local (V r)))

def bundle (rs : List R) : List (Instruction V) :=
  rs.flatMap fun r => (gs r).map (Sigma.mk r)

omit [Fintype R] [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] in
private theorem extract (r : R) (xs : List (Local (V r))) :
    (xs.map (Sigma.mk r)).filterMap (restrict (V := V) r) = xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    rw [List.map_cons,List.filterMap_cons,ih]
    simp [restrict]

omit [Fintype R] [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] in
private theorem skip {r s : R} (h : r ≠ s) (xs : List (Local (V r))) :
    (xs.map (Sigma.mk r)).filterMap (restrict (V := V) s) = [] := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    rw [List.map_cons,List.filterMap_cons,ih]
    simp [restrict,h]

omit [Fintype R] [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] in
theorem unpack (r : R) {rs : List R} (hn : rs.Nodup) :
    (bundle gs rs).filterMap (restrict r) = if r ∈ rs then gs r else [] := by
  induction rs with
  | nil => simp [bundle]
  | cons s rs ih =>
    obtain ⟨hs,hd⟩ := List.nodup_cons.mp hn
    rw [bundle,List.flatMap_cons,List.filterMap_append]
    unfold bundle at ih
    rw [ih hd]
    by_cases h : s = r
    · subst s
      rw [extract]
      simp [hs]
    · simp [skip h,Ne.symm h]

def assemble := bundle gs Finset.univ.toList

theorem patch_assemble (r : R) : patchState (assemble gs) r =
    (gs r).foldl action (ketZero (V r)) := by
  rw [patchState,assemble,unpack gs r (Finset.nodup_toList _)]
  simp

end Assemble

variable {I : R → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))

def sites (d : Fin 41) (r : R) := through (M r).layer d

def programs (d : Fin 41) (x : ∀ r, ∀ i : ↥(sites M d r), A r i) :=
  assemble fun r => (layers (G r) d (x r)).flatten

def atCut (d : Fin 41) (x : ∀ r i, A r i) :=
  programs M G d (fun r => portion (sites M d r) (x r))

omit [∀ r, DecidableEq (I r)] [∀ r i, DecidableEq (A r i)] in
theorem patch_atCut (d : Fin 41) (x : ∀ r i, A r i) (r : R) :
    patchState (atCut M G d x) r = state (G r) d (portion (sites M d r) (x r)) := by
  rw [atCut,programs,patch_assemble]
  rfl

end
end Paper.ProtocolWeight
