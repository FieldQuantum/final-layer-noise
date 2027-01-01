import Paper.Seeded.ColumnLocal
import Paper.Seeded.ColumnPack

/-!
# Arbitrary dyadic input oracles

Only the additive error *after decoding* matters. In particular no
uniqueness or rounding convention is assumed for signed numerators.
The word layout has p+1 fractional bits in each component.
-/
set_option autoImplicit false

namespace Paper.Seeded.ColumnPrecision

open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.GatePrecision Paper.Seeded.Sampler
open Paper.Seeded.IntegerQuery Paper.Seeded.LightCone Paper.Seeded.FinitePrecision Paper.Seeded.Strip
open Paper.Seeded.ColumnInput Paper.Seeded.ColumnLocal Paper.Seeded.ColumnPack

variable {L d p : ℕ}

abbrev Encoder := Gate EdgeSpace → Code

def Close (p : ℕ) (E : Encoder) : Prop :=
  ∀ (G : Gate EdgeSpace) (a b : EdgeSpace),
    ‖G.val a b - coeff p (E G) a b‖ ≤ 1 / (2:ℝ)^p

theorem floor_close (p : ℕ) : Close p (encode p) := coeff_error p

/-- Two additive component errors of at most 2^(-(p+1)) suffice. -/
theorem close_of_components {E : Encoder}
    (h : ∀ (G : Gate EdgeSpace) (a b : EdgeSpace),
      |(G.val a b).re - ((E G a b).1 : ℝ) / 2^(p+1)| ≤ 1 / (2:ℝ)^(p+1) ∧
      |(G.val a b).im - ((E G a b).2 : ℝ) / 2^(p+1)| ≤ 1 / (2:ℝ)^(p+1)) :
    Close p E := by
  intro G a b
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  apply (add_le_add (h G a b).1 (h G a b).2).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

def word (E : Encoder) (g : Site L × Site L × Gate EdgeSpace) : WordGate L :=
  (g.1, g.2.1, E g.2.2)

noncomputable def coded (E : Encoder) (U : Gates L d) : Layers L :=
  (circuitLayers L d U).map (List.map (word E))

theorem input_shape (E : Encoder) (U : Gates L d) :
    (coded E U).length = d ∧ (coded E U).flatten.length ≤ d * (L*L) := by
  unfold coded
  rw [List.length_map, circuitLayers_length, ← List.map_flatten, List.length_map,
    circuitLayers_flatten, zipGates, List.length_map, List.length_finRange]
  exact ⟨rfl,gate_count _ _⟩

private theorem restrict_map (E : Encoder) (C : Finset (Site L)) (ls : List (Layer L)) :
    restrictRev C (ls.map (List.map (word E))) =
      (backwardConeAux C ls).map (List.map (word E)) := by
  induction ls generalizing C with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, restrictRev, backwardConeAux, List.filter_map, ih]
    rfl

theorem cone_map (E : Encoder) (U : Gates L d) (A : Finset (Site L)) (i : Site L) :
    cone (coded E U) A i = (gatesOn U A i).map (word E) := by
  unfold ColumnInput.cone coded gatesOn backwardCone
  rw [← List.map_reverse, restrict_map, List.map_flatten, List.map_reverse]

theorem cone_length (E : Encoder) (U : Gates L d) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) :
    (cone (coded E U) (retainedWindow T w i) i).length ≤ d * (L*L) := by
  rw [cone_map, List.length_map]
  simpa only [query, List.length_map] using query_length U 0 T w i

/-- Geometry depends on the list of endpoint pairs, irrespective of the
integer words attached to those pairs. -/
theorem transfer_fits {H : ℕ} {gs gs' : List (WordGate L)}
    (h : Fits gs H) (he : endpoints gs' = endpoints gs) : Fits gs' H := by
  have hm (j : Fin gs'.length) :
      ∃ k : Fin gs.length, ((gs.get k).1,(gs.get k).2.1) = ((gs'.get j).1,(gs'.get j).2.1) := by
    have hv : ((gs'.get j).1,(gs'.get j).2.1) ∈ endpoints gs' :=
      List.mem_map.mpr ⟨_,List.get_mem gs' j,rfl⟩
    rw [he] at hv
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp hv
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨k,eq⟩
  constructor
  · intro j
    obtain ⟨k,hk⟩ := hm j
    obtain ⟨ha,hb⟩ := Prod.mk.inj hk
    rw [← ha, ← hb]
    exact h.distinct k
  · intro j
    obtain ⟨k,hk⟩ := hm j
    obtain ⟨ha,hb⟩ := Prod.mk.inj hk
    unfold key
    rw [← ha, ← hb]
    exact h.adjacent k
  · intro c
    rw [width_eq, he, ← width_eq]
    exact h.width c

theorem cone_fits (E : Encoder) (U : Gates L d) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) :
    Fits (cone (coded E U) (retainedWindow T w i) i) (d * (w + 2*d + 1)) := by
  apply transfer_fits (query_fits U 0 T w i)
  rw [cone_map, query, endpoints, endpoints, List.map_map, List.map_map]
  rfl

variable {E : Encoder}

theorem coeff_le (h : Close p E) (G : Gate EdgeSpace) (a b : EdgeSpace) :
    ‖coeff p (E G) a b‖ ≤ 2 := by
  have h' := (abs_norm_sub_norm_le _ _).trans (h G a b)
  have h₁ : 1 / (2 : ℝ)^p ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) |>.trans (by norm_num)
  linarith [(abs_le.mp h').1, Paper.HaarMeasure.unitary_entry_norm_le_one G a b]

private lemma scalar_le (z : ℤ) (hz : |(z : ℝ) / 2^(p+1)| ≤ 2) :
    z.natAbs ≤ 2^(p+2) := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(p+1)), div_le_iff₀ (by positivity),
    ← Int.cast_abs, ← Int.cast_natAbs, mul_comm, ← pow_succ] at hz
  exact_mod_cast hz

theorem entry_le (h : Close p E) (G : Gate EdgeSpace) (a b : EdgeSpace) :
    max (E G a b).1.natAbs (E G a b).2.natAbs ≤ 2^(p+2) := by
  have h' := coeff_le h G a b
  exact max_le (scalar_le _ ((Complex.abs_re_le_norm _).trans h'))
    (scalar_le _ ((Complex.abs_im_le_norm _).trans h'))

theorem cone_small (h : Close p E) (U : Gates L d) (A : Finset (Site L)) (i : Site L) :
    Small (cone (coded E U) A i) (p+2) := by
  rw [cone_map]
  intro j a b
  obtain ⟨g,_,hg⟩ := List.mem_map.mp (List.get_mem ((gatesOn U A i).map (word E)) j)
  rw [← hg]
  exact entry_le h g.2.2 a b

end Paper.Seeded.ColumnPrecision
