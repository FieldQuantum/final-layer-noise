import Paper.Seeded.CoarseGrid

/-!
# Concrete Terminal Subcircuit Geometry, Forward Growing Regions, and Backward Witness Boxes

This module proves all concrete lattice-geometry lemmas of SM Section II on the actual
`L × L` lattice `Site L = Fin L × Fin L` and the actual depth-`d` four-matching circuit
`circuitEdges L d`:

1. **Terminal Subcircuit `G` and Causal Separation (SM Eq. S8, line 160):**
   - `artSides V`, `Pstar V A_star d`, `farFrom S r x`, `inTerminalG V P_star d t e`.
   - `terminalG_forward_closed`: immediate successors inside `V` remain in `G`.
   - `terminalG_causal_separation`: NO gate in `G` has both a causal path to `A_star`
     and a causal path leaving `V`!
2. **Exact `Pstar` Boundary-Interval Decomposition and Distance-Shell Counting:**
   - `Pstar_eq_biUnion_sideIntervals`: `Pstar V A_star d` is an EXACT union of at most `4 * b`
     side intervals on the artificial sides of `V`, each of length `≤ 45 * d` (for `d ≥ 2`).
   - `covered_shell_card_le`: every exact distance shell at radius `ρ ≤ d` around `Pstar`
     inside `V` has cardinality `≤ 192 * b * d`!
3. **Idle Wires and Forward Growing Regions `V_s` (SM lines 188, 233):**
   - `idle_wires_card_le`: wires in `V` never touched by `G` (for `d ≥ 4`) number `≤ 1060 * b * d`.
   - `forward_shell_card_le`: `|V_{s+4} \ V_s| ≤ 768 * b * d`.
   - `forward_roots_card_le`: `V_s` has `≤ 1 + 192 * b * d` `strictSide`-components (`strictSpans`).
   - `four_layers_cover_V_s`: every internal edge of `V_s` is visited in 4 consecutive layers of `G`.
   - `concrete_forward_round`: constructs an explicit `StrictRound` on `V_s` with
     `strictRoundCost ≤ forwardRoundB b d`!
4. **Backward Inner Rectangle `V_circ` and Witness Boxes (SM lines 255–264):**
   - `innerRect`: removes `2 * d` from each artificial side of `V`, keeping outer boundaries.
   - `innerRect_sides_ge`: both sides of `V_circ` have length `≥ 16 * d`.
   - `innerRect_edges_in_G`: every internal edge of `V_circ` lies in `G` at EVERY layer `0 .. d - 1`.
   - `black_witness_boxes`: constructs concrete `StrictBoxes V_circ S_t d k True` via mod-3
     cell residue classes from any time-`t` (`t ≤ d / 2`) swap coloring meeting `R`.
   - `white_witness_boxes`: constructs concrete `StrictBoxes V_circ S_t d k False` from
     empty-cell centers staying white (`dist ≥ 10 d - 1 > d`).
-/

set_option autoImplicit false

namespace Paper.Seeded.LocalGeometry

open Finset Real FinalLayer Paper.Seeded.Circuit Paper.FixedInterfaces Paper.Seeded.CoarseGrid
open scoped Classical

noncomputable section

/-! ## 1. Coordinate Embedding `Site L → Point`, Physical Rectangles, and `farFrom` -/

/-- Forgetful embedding of a physical lattice site `Site L = Fin L × Fin L` into `Point = ℕ × ℕ`. -/
def siteToPoint {L : ℕ} (x : Site L) : Point := (x.1.1, x.2.1)

theorem siteToPoint_injective (L : ℕ) : Function.Injective (@siteToPoint L) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem gridDist_eq_natDist {L : ℕ} (x y : Site L) :
    gridDist x y = natDist x.1.1 y.1.1 + natDist x.2.1 y.2.1 := by
  unfold gridDist
  rw [natDist_eq_intNatAbs, natDist_eq_intNatAbs]

theorem gridDist_eq_one_iff_strictSide {L : ℕ} (x y : Site L) :
    gridDist x y = 1 ↔ strictSide (siteToPoint x) (siteToPoint y) := by
  rw [gridDist_eq_natDist, strictSide_iff]
  unfold natDist siteToPoint
  dsimp only
  omega

/-- Physical rectangle `Icc x0 x1 ×ˢ Icc y0 y1` inside `Site L`. -/
def boxSites (L x0 x1 y0 y1 : ℕ) : Finset (Site L) :=
  univ.filter fun x => x0 ≤ x.1.1 ∧ x.1.1 ≤ x1 ∧ y0 ≤ x.2.1 ∧ x.2.1 ≤ y1

theorem boxSites_image_eq {L x0 x1 y0 y1 : ℕ} (hx1 : x1 < L) (hy1 : y1 < L) :
    (boxSites L x0 x1 y0 y1).image siteToPoint = Icc x0 x1 ×ˢ Icc y0 y1 := by
  ext p
  simp only [mem_image, boxSites, mem_filter, mem_univ, true_and, mem_product, mem_Icc, siteToPoint]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), ⟨h1, h2, h3, h4⟩, rfl⟩

/-- Physical sites of a cell rectangle `Icc r0 r1 ×ˢ Icc c0 c1 ⊆ grid (N * K)`! -/
def physRect (L d r0 r1 c0 c1 : ℕ) : Finset (Site L) :=
  let M := N_of_Ld L d * K_of_d d
  univ.filter fun x =>
    axisStart L M r0 ≤ x.1.1 ∧ x.1.1 < axisStart L M (r1 + 1) ∧
    axisStart L M c0 ≤ x.2.1 ∧ x.2.1 < axisStart L M (c1 + 1)

theorem physRect_eq_boxSites {L d r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    let M := N_of_Ld L d * K_of_d d
    physRect L d r0 r1 c0 c1 =
      boxSites L (axisStart L M r0) (axisStart L M (r1 + 1) - 1)
                 (axisStart L M c0) (axisStart L M (c1 + 1) - 1) := by
  set M := N_of_Ld L d * K_of_d d
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hpos1 : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
  have hpos2 : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
  ext x; simp only [physRect, boxSites, mem_filter, mem_univ, true_and]
  dsimp only [M] at hpos1 hpos2 ⊢
  omega

/-- Physical sites of a cell rectangle equal the union of its `cellSites`! -/
theorem physRect_eq_biUnion_cells {L d r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    physRect L d r0 r1 c0 c1 = (Icc r0 r1 ×ˢ Icc c0 c1).biUnion (cellSites L d) := by
  let M := N_of_Ld L d * K_of_d d
  have hK : 1 ≤ K_of_d d := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hq : 0 < L / M := by omega
  ext x
  simp only [physRect, mem_filter, mem_univ, true_and, mem_biUnion, cellSites, mem_product, mem_Icc]
  have hspec1 := axisIndex_spec hM hq x.1.2
  have hspec2 := axisIndex_spec hM hq x.2.2
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨cellOf L d x, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    · exact Classical.byContradiction fun hlt => by
        have hm := axisStart_mono (L := L) (M := M) (show (cellOf L d x).1 + 1 ≤ r0 by omega)
        change axisStart L M (axisIndex L M x.1.1 + 1) ≤ axisStart L M r0 at hm
        dsimp only [M] at hspec1 hm; omega
    · exact Classical.byContradiction fun hgt => by
        have hm := axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ (cellOf L d x).1 by omega)
        change axisStart L M (r1 + 1) ≤ axisStart L M (axisIndex L M x.1.1) at hm
        dsimp only [M] at hspec1 hm; omega
    · exact Classical.byContradiction fun hlt => by
        have hm := axisStart_mono (L := L) (M := M) (show (cellOf L d x).2 + 1 ≤ c0 by omega)
        change axisStart L M (axisIndex L M x.2.1 + 1) ≤ axisStart L M c0 at hm
        dsimp only [M] at hspec2 hm; omega
    · exact Classical.byContradiction fun hgt => by
        have hm := axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ (cellOf L d x).2 by omega)
        change axisStart L M (c1 + 1) ≤ axisStart L M (axisIndex L M x.2.1) at hm
        dsimp only [M] at hspec2 hm; omega
  · rintro ⟨u, ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩, hcell⟩
    have hc1 : axisIndex L M x.1.1 = u.1 := congrArg Prod.fst hcell
    have hc2 : axisIndex L M x.2.1 = u.2 := congrArg Prod.snd hcell
    rw [hc1] at hspec1; rw [hc2] at hspec2
    have hm1 := axisStart_mono (L := L) (M := M) hu1a
    have hm2 := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm3 := axisStart_mono (L := L) (M := M) hu2a
    have hm4 := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    exact ⟨hm1.trans hspec1.1, lt_of_lt_of_le hspec1.2 hm2,
           hm3.trans hspec2.1, lt_of_lt_of_le hspec2.2 hm4⟩

/-- Physical bounds of a single cell `cellSites L d u`. -/
theorem cellSites_eq_boxSites {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (u : Point) :
    let M := N_of_Ld L d * K_of_d d
    cellSites L d u =
      boxSites L (axisStart L M u.1) (axisStart L M (u.1 + 1) - 1)
                 (axisStart L M u.2) (axisStart L M (u.2 + 1) - 1) := by
  have h1 := physRect_eq_boxSites (L := L) (d := d) (r0 := u.1) (r1 := u.1) (c0 := u.2) (c1 := u.2) hd hN
  have h2 := physRect_eq_biUnion_cells (L := L) (d := d) (r0 := u.1) (r1 := u.1) (c0 := u.2) (c1 := u.2) hd hN
  have hsing : Icc u.1 u.1 ×ˢ Icc u.2 u.2 = {u} := by
    ext p; simp [Prod.ext_iff]
  rw [hsing, Finset.singleton_biUnion] at h2
  exact h2.symm.trans h1

/-- Predicate `farFrom S r x`: `x` has physical graph distance `> r` from every site in `S`.
Automatically `True` when `S = ∅` (matching `dist(x, ∅) = ∞`). -/
def farFrom {L : ℕ} (S : Finset (Site L)) (r : ℕ) (x : Site L) : Prop :=
  ∀ p ∈ S, r < gridDist x p

theorem farFrom_empty {L : ℕ} (r : ℕ) (x : Site L) : farFrom (∅ : Finset (Site L)) r x :=
  fun _ hp => absurd hp (not_mem_empty _)

theorem farFrom_mono {L : ℕ} {S : Finset (Site L)} {r₁ r₂ : ℕ} {x : Site L}
    (h : farFrom S r₂ x) (hle : r₁ ≤ r₂) : farFrom S r₁ x :=
  fun p hp => lt_of_le_of_lt hle (h p hp)

theorem farFrom_step {L : ℕ} {S : Finset (Site L)} {r : ℕ} {x y : Site L}
    (hx : farFrom S (r + 1) x) (hxy : gridDist x y ≤ 1) : farFrom S r y := by
  intro p hp
  have h1 := hx p hp
  have htri := gridDist_triangle x y p
  omega

/-- Artificial boundary of a physical subset `V ⊆ Site L`: sites in `V` adjacent to `Site L \ V`. -/
def artSides {L : ℕ} (V : Finset (Site L)) : Finset (Site L) :=
  V.filter fun x => ∃ y : Site L, y ∉ V ∧ gridDist x y = 1

/-- Set `P_*` of SM Eq. (S8): sites on artificial sides of `V` within distance `2 d + 1` of `A_*`. -/
def Pstar {L : ℕ} (V A_star : Finset (Site L)) (d : ℕ) : Finset (Site L) :=
  (artSides V).filter fun x => ∃ a ∈ A_star, gridDist x a ≤ 2 * d + 1

/-- Terminal subcircuit gate membership `G` of SM Eq. (S8) at 0-indexed layer `t ∈ {0, ..., d - 1}`. -/
def inTerminalG {L : ℕ} (V P_star : Finset (Site L)) (d t : ℕ) (e : Site L × Site L) : Prop :=
  e.1 ∈ V ∧ e.2 ∈ V ∧ farFrom P_star (d - (t + 1)) e.1 ∧ farFrom P_star (d - (t + 1)) e.2

/-! ## 2. Exact Causal Separation of the Terminal Subcircuit `G` (SM Eq. S8, line 160) -/

/-- Exact layer-by-layer forward causal reachability in the concrete depth-`d` 4-matching circuit. -/
inductive CausalPath (L d : ℕ) : ℕ → Site L → ℕ → Site L → Prop
  | refl (t : ℕ) (x : Site L) : CausalPath L d t x t x
  | stay {t₁ t₂ : ℕ} {x₁ x₂ : Site L} (h : CausalPath L d t₁ x₁ t₂ x₂) :
      CausalPath L d t₁ x₁ (t₂ + 1) x₂
  | cross {t₁ t₂ : ℕ} {x₁ x₂ y : Site L} (h : CausalPath L d t₁ x₁ t₂ x₂)
      (he : (x₂, y) ∈ matchingEdges L ⟨t₂ % 4, Nat.mod_lt t₂ (by decide)⟩ ∨
            (y, x₂) ∈ matchingEdges L ⟨t₂ % 4, Nat.mod_lt t₂ (by decide)⟩) :
      CausalPath L d t₁ x₁ (t₂ + 1) y

theorem causalPath_le_time {L d t₁ t₂ : ℕ} {x₁ x₂ : Site L}
    (h : CausalPath L d t₁ x₁ t₂ x₂) : t₁ ≤ t₂ := by
  induction h with
  | refl => exact le_rfl
  | stay _ ih => omega
  | cross _ _ ih => omega

theorem causalPath_dist_le {L d t₁ t₂ : ℕ} {x₁ x₂ : Site L}
    (h : CausalPath L d t₁ x₁ t₂ x₂) : gridDist x₁ x₂ ≤ t₂ - t₁ := by
  induction h with
  | refl => simp [gridDist]
  | stay hprev ih =>
    have := causalPath_le_time hprev; omega
  | @cross t₂' x₁' x₂' y' hprev he ih =>
    have hle := causalPath_le_time hprev
    have hstep : gridDist x₂' y' = 1 :=
      he.elim (fun h1 => (matchingEdges_proper h1).2)
        (fun h2 => by rw [gridDist_symm]; exact (matchingEdges_proper h2).2)
    have htri := gridDist_triangle x₁' x₂' y'
    omega

theorem causalPath_exit_artSides {L d t₁ t₂ : ℕ} {x₁ x₂ : Site L} {V : Finset (Site L)}
    (h : CausalPath L d t₁ x₁ t₂ x₂) (hin : x₁ ∈ V) (hout : x₂ ∉ V) :
    ∃ u ∈ artSides V, gridDist x₁ u ≤ t₂ - 1 - t₁ := by
  induction h with
  | refl => exact absurd hin hout
  | stay hprev ih =>
    obtain ⟨u, hu, hdu⟩ := ih hin hout
    have := causalPath_le_time hprev
    exact ⟨u, hu, by omega⟩
  | @cross t₂' x₁' x₂' y' hprev he ih =>
    have hle := causalPath_le_time hprev
    by_cases hx2 : x₂' ∈ V
    · have hstep : gridDist x₂' y' = 1 :=
        he.elim (fun h1 => (matchingEdges_proper h1).2)
          (fun h2 => by rw [gridDist_symm]; exact (matchingEdges_proper h2).2)
      have hu : x₂' ∈ artSides V := mem_filter.mpr ⟨hx2, y', hout, hstep⟩
      have hdist := causalPath_dist_le hprev
      exact ⟨x₂', hu, by omega⟩
    · obtain ⟨u, hu, hdu⟩ := ih hin hx2
      exact ⟨u, hu, by omega⟩

/-- **SM Eq. (S8) Forward Closure Inside `V`:**
Any immediate successor gate `(t + 1, e')` (`t + 1 < d`) inside `V` sharing a vertex with
`(t, e) ∈ G` is ALSO in `G`! -/
theorem terminalG_forward_closed {L d t : ℕ} (ht : t + 1 < d) {V P_star : Finset (Site L)}
    {e e' : Site L × Site L}
    (hG : inTerminalG V P_star d t e)
    (he'V : e'.1 ∈ V ∧ e'.2 ∈ V)
    (he'_dist : gridDist e'.1 e'.2 = 1)
    (htouch : e'.1 = e.1 ∨ e'.1 = e.2 ∨ e'.2 = e.1 ∨ e'.2 = e.2) :
    inTerminalG V P_star d (t + 1) e' := by
  have hstep_d : d - (t + 2) + 1 = d - (t + 1) := by omega
  have hfar_e1 : farFrom P_star (d - (t + 2) + 1) e.1 := hstep_d ▸ hG.2.2.1
  have hfar_e2 : farFrom P_star (d - (t + 2) + 1) e.2 := hstep_d ▸ hG.2.2.2
  refine ⟨he'V.1, he'V.2, ?_, ?_⟩
  · rcases htouch with h | h | h | h
    · rw [h]; exact farFrom_mono hG.2.2.1 (by omega)
    · rw [h]; exact farFrom_mono hG.2.2.2 (by omega)
    · exact farFrom_step (h ▸ hfar_e1) (by rw [gridDist_symm, he'_dist])
    · exact farFrom_step (h ▸ hfar_e2) (by rw [gridDist_symm, he'_dist])
  · rcases htouch with h | h | h | h
    · exact farFrom_step (h ▸ hfar_e1) (by rw [he'_dist])
    · exact farFrom_step (h ▸ hfar_e2) (by rw [he'_dist])
    · rw [h]; exact farFrom_mono hG.2.2.1 (by omega)
    · rw [h]; exact farFrom_mono hG.2.2.2 (by omega)

/-- **SM Eq. (S8) Exact Causal Separation Theorem (SM line 160):**
No gate `(t, e) ∈ G` (`t < d`, `gridDist e.1 e.2 = 1`) can have BOTH a forward causal path
to `A_star` at time `d` AND a forward causal path leaving `V` at time `≤ d`! -/
theorem terminalG_causal_separation {L d t : ℕ} (_ht : t < d)
    {V A_star : Finset (Site L)} {e : Site L × Site L}
    (hG : inTerminalG V (Pstar V A_star d) d t e)
    (he_dist : gridDist e.1 e.2 = 1)
    {x_a x_out : Site L} (hxa : x_a = e.1 ∨ x_a = e.2) (hxo : x_out = e.1 ∨ x_out = e.2)
    {a : Site L} (ha : a ∈ A_star) (hpath_A : CausalPath L d (t + 1) x_a d a)
    {t_out : ℕ} (ht_out : t_out ≤ d) {y_out : Site L} (hy_out : y_out ∉ V)
    (hpath_out : CausalPath L d (t + 1) x_out t_out y_out) : False := by
  have hxo_in : x_out ∈ V := hxo.elim (fun h => h ▸ hG.1) (fun h => h ▸ hG.2.1)
  obtain ⟨u, hu_art, hdu_out⟩ := causalPath_exit_artSides hpath_out hxo_in hy_out
  have hda : gridDist x_a a ≤ d - (t + 1) := causalPath_dist_le hpath_A
  have hxx : gridDist x_out x_a ≤ 1 := by
    rcases hxo with rfl | rfl <;> rcases hxa with rfl | rfl
    · simp [gridDist]
    · rw [he_dist]
    · rw [gridDist_symm, he_dist]
    · simp [gridDist]
  have htri1 := gridDist_triangle u x_out x_a
  have htri2 := gridDist_triangle u x_a a
  rw [gridDist_symm u x_out] at htri1
  have hu_a : gridDist u a ≤ 2 * d + 1 := by omega
  have hu_P : u ∈ Pstar V A_star d := mem_filter.mpr ⟨hu_art, a, ha, hu_a⟩
  have hfar_xo : farFrom (Pstar V A_star d) (d - (t + 1)) x_out :=
    hxo.elim (fun h => h ▸ hG.2.2.1) (fun h => h ▸ hG.2.2.2)
  have hgt := hfar_xo u hu_P
  omega

/-! ## 3. Exact `Pstar` Side-Interval Decomposition & Exact Distance-Shell Counting -/

/-- A side interval on one of the 4 sides of a physical rectangle `boxSites L x0 x1 y0 y1`. -/
structure SideInterval (L : ℕ) where
  isHoriz : Bool
  fixed : ℕ
  a0 : ℕ
  a1 : ℕ

def SideInterval.sites {L : ℕ} (I : SideInterval L) : Finset (Site L) :=
  univ.filter fun x =>
    if I.isHoriz then x.1.1 = I.fixed ∧ I.a0 ≤ x.2.1 ∧ x.2.1 ≤ I.a1
    else x.2.1 = I.fixed ∧ I.a0 ≤ x.1.1 ∧ x.1.1 ≤ I.a1

/-- Exact 1D distance of a point `c` to a closed interval `[a0, a1]`. -/
def distToIcc (c a0 a1 : ℕ) : ℕ :=
  (a0 - c) + (c - a1)

theorem distToIcc_le_natDist {c a a0 a1 : ℕ} (h0 : a0 ≤ a) (h1 : a ≤ a1) :
    distToIcc c a0 a1 ≤ natDist c a := by
  unfold distToIcc natDist; omega

theorem exists_in_Icc_natDist_eq {c a0 a1 : ℕ} (ha : a0 ≤ a1) :
    ∃ a : ℕ, a0 ≤ a ∧ a ≤ a1 ∧ natDist c a = distToIcc c a0 a1 := by
  refine ⟨max a0 (min c a1), le_max_left _ _, max_le ha (min_le_right _ _), ?_⟩
  unfold natDist distToIcc
  rcases le_total c a0 with h1 | h1 <;> rcases le_total c a1 with h2 | h2
  · rw [min_eq_left h2, max_eq_left h1]; omega
  · omega
  · rw [min_eq_left h2, max_eq_right h1]; omega
  · rw [min_eq_right h2, max_eq_right ha]; omega

/-- Exact distance from `x` to a `SideInterval` `I`. -/
def distToInterval {L : ℕ} (I : SideInterval L) (x : Site L) : ℕ :=
  if I.isHoriz then natDist x.1.1 I.fixed + distToIcc x.2.1 I.a0 I.a1
  else natDist x.2.1 I.fixed + distToIcc x.1.1 I.a0 I.a1

theorem distToInterval_le_gridDist {L : ℕ} (I : SideInterval L) (x p : Site L) (hp : p ∈ I.sites) :
    distToInterval I x ≤ gridDist x p := by
  have hp' := (mem_filter.mp hp).2
  rw [gridDist_eq_natDist]
  unfold distToInterval
  cases hH : I.isHoriz <;> simp only [hH, ↓reduceIte, Bool.false_eq_true] at hp' ⊢
  · rw [hp'.1]; have := distToIcc_le_natDist (c := x.1.1) hp'.2.1 hp'.2.2; omega
  · rw [hp'.1]; have := distToIcc_le_natDist (c := x.2.1) hp'.2.1 hp'.2.2; omega

theorem exists_mem_sideInterval_gridDist_eq {L : ℕ} (I : SideInterval L)
    (hfix : I.fixed < L) (ha : I.a0 ≤ I.a1) (ha1 : I.a1 < L) (x : Site L) :
    ∃ p ∈ I.sites, gridDist x p = distToInterval I x := by
  cases hH : I.isHoriz
  · obtain ⟨r, hr0, hr1, hrdist⟩ := exists_in_Icc_natDist_eq (c := x.1.1) ha
    refine ⟨(⟨r, by omega⟩, ⟨I.fixed, hfix⟩), ?_, ?_⟩
    · simp only [SideInterval.sites, mem_filter, mem_univ, true_and, hH, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hr0, hr1⟩
    · rw [gridDist_eq_natDist]; unfold distToInterval
      simp only [hH, Bool.false_eq_true, ↓reduceIte, hrdist]; ring
  · obtain ⟨c, hc0, hc1, hcdist⟩ := exists_in_Icc_natDist_eq (c := x.2.1) ha
    refine ⟨(⟨I.fixed, hfix⟩, ⟨c, by omega⟩), ?_, ?_⟩
    · simp only [SideInterval.sites, mem_filter, mem_univ, true_and, hH, ↓reduceIte]
      exact ⟨hc0, hc1⟩
    · rw [gridDist_eq_natDist]; unfold distToInterval
      simp only [hH, ↓reduceIte, hcdist]

/-- Exact 1D-parameterized shell bound for a single `SideInterval` on one of the 4 sides of `V`. -/
theorem sideInterval_exact_shell_le {L x0 x1 y0 y1 : ℕ} (I : SideInterval L)
    (hside : if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (ha : I.a0 ≤ I.a1) (ρ : ℕ) :
    let V := boxSites L x0 x1 y0 y1
    (V.filter fun x => distToInterval I x = ρ).card ≤ (I.a1 - I.a0 + 1) + 2 * ρ := by
  intro V
  let par (x : Site L) : ℕ := if I.isHoriz then x.2.1 else x.1.1
  have hinj : Set.InjOn par (↑(V.filter fun x => distToInterval I x = ρ) : Set (Site L)) := by
    intro x hx y hy hpar
    have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
    have hxV := (mem_filter.mp hx'.1).2; have hyV := (mem_filter.mp hy'.1).2
    have hdx := hx'.2; have hdy := hy'.2
    cases hH : I.isHoriz <;> simp only [hH, ↓reduceIte, Bool.false_eq_true, par, distToInterval] at hside hpar hdx hdy
    · have hnd : natDist x.2.1 I.fixed = natDist y.2.1 I.fixed := by rw [hpar] at hdx; omega
      have hy_eq : x.2.1 = y.2.1 := by unfold natDist at hnd; rcases hside with rfl | rfl <;> omega
      exact Prod.ext (Fin.ext hpar) (Fin.ext hy_eq)
    · have hnd : natDist x.1.1 I.fixed = natDist y.1.1 I.fixed := by rw [hpar] at hdx; omega
      have hx_eq : x.1.1 = y.1.1 := by unfold natDist at hnd; rcases hside with rfl | rfl <;> omega
      exact Prod.ext (Fin.ext hx_eq) (Fin.ext hpar)
  have hmaps : Set.MapsTo par (↑(V.filter fun x => distToInterval I x = ρ) : Set (Site L))
      (↑(Icc (I.a0 - ρ) (I.a1 + ρ)) : Set ℕ) := by
    intro x hx
    have hdx := (mem_filter.mp hx).2
    simp only [mem_coe, mem_Icc]
    cases hH : I.isHoriz <;> simp only [hH, ↓reduceIte, Bool.false_eq_true, par, distToInterval, distToIcc] at hdx ⊢ <;> omega
  calc (V.filter fun x => distToInterval I x = ρ).card
      ≤ (Icc (I.a0 - ρ) (I.a1 + ρ)).card := card_le_card_of_injOn par hmaps hinj
    _ = I.a1 + ρ + 1 - (I.a0 - ρ) := Nat.card_Icc _ _
    _ ≤ (I.a1 - I.a0 + 1) + 2 * ρ := by omega

/-- **Exact Shell Size Lemma for any `S = Is.biUnion SideInterval.sites`:**
Every exact distance shell `{x ∈ V | (∀ p ∈ S, ρ ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p = ρ)}`
at radius `ρ ≤ d` has cardinality `≤ Is.card * (48 * d)`! -/
theorem exact_shell_card_le {L x0 x1 y0 y1 d : ℕ} (_hd : 1 ≤ d)
    (S : Finset (Site L)) (Is : Finset (SideInterval L))
    (hS_eq : S = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d)
    {ρ : ℕ} (hρ : ρ ≤ d) :
    let V := boxSites L x0 x1 y0 y1
    (V.filter fun x => (∀ p ∈ S, ρ ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p = ρ)).card ≤
      Is.card * (48 * d) := by
  intro V
  have hsub : (V.filter fun x => (∀ p ∈ S, ρ ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p = ρ)) ⊆
      Is.biUnion fun I => V.filter fun x => distToInterval I x = ρ := by
    intro x hx
    have ⟨hxV, hge, p, hpS, hp_eq⟩ := mem_filter.mp hx
    rw [hS_eq] at hpS
    rcases mem_biUnion.mp hpS with ⟨I, hI, hpI⟩
    refine mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨hxV, ?_⟩⟩
    have hle : distToInterval I x ≤ ρ := by
      rw [← hp_eq]; exact distToInterval_le_gridDist I x p hpI
    have ⟨hfix, ha01, ha1L, _⟩ := hI_lt I hI
    obtain ⟨q, hqI, hq_eq⟩ := exists_mem_sideInterval_gridDist_eq I hfix ha01 ha1L x
    have hqS : q ∈ S := by rw [hS_eq]; exact mem_biUnion.mpr ⟨I, hI, hqI⟩
    have hge' : ρ ≤ distToInterval I x := by rw [← hq_eq]; exact hge q hqS
    omega
  calc (V.filter fun x => (∀ p ∈ S, ρ ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p = ρ)).card
      ≤ (Is.biUnion fun I => V.filter fun x => distToInterval I x = ρ).card := card_le_card hsub
    _ ≤ ∑ I ∈ Is, (V.filter fun x => distToInterval I x = ρ).card := card_biUnion_le
    _ ≤ ∑ _I ∈ Is, (48 * d) := sum_le_sum fun I hI => by
        have ⟨_, ha01, _, hlen⟩ := hI_lt I hI
        have h1 := sideInterval_exact_shell_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
          I (hI_side I hI) ha01 ρ
        dsimp only [V] at h1 ⊢
        omega
    _ = Is.card * (48 * d) := by rw [sum_const, smul_eq_mul]

/-- Exact characterization of `artSides (boxSites L x0 x1 y0 y1)`! -/
theorem artSides_boxSites_iff {L x0 x1 y0 y1 : ℕ} (_hx : x0 ≤ x1) (_hy : y0 ≤ y1)
    (hxL : x1 < L) (hyL : y1 < L) (x : Site L) :
    x ∈ artSides (boxSites L x0 x1 y0 y1) ↔
      x ∈ boxSites L x0 x1 y0 y1 ∧
      ((0 < x0 ∧ x.1.1 = x0) ∨ (x1 + 1 < L ∧ x.1.1 = x1) ∨
       (0 < y0 ∧ x.2.1 = y0) ∨ (y1 + 1 < L ∧ x.2.1 = y1)) := by
  simp only [artSides, boxSites, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hxV, y, hy_not, hdist⟩
    refine ⟨hxV, ?_⟩
    rw [gridDist_eq_natDist] at hdist
    unfold natDist at hdist
    have hyn : ¬ (x0 ≤ y.1.1 ∧ y.1.1 ≤ x1 ∧ y0 ≤ y.2.1 ∧ y.2.1 ≤ y1) := hy_not
    have hy1 := y.1.2; have hy2 := y.2.2
    omega
  · rintro ⟨hxV, hor⟩
    refine ⟨hxV, ?_⟩
    rcases hor with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h0, he⟩ | ⟨h1, he⟩
    · refine ⟨(⟨x0 - 1, by omega⟩, x.2), ?_, ?_⟩
      · dsimp only; omega
      · rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
    · refine ⟨(⟨x1 + 1, h1⟩, x.2), ?_, ?_⟩
      · dsimp only; omega
      · rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
    · refine ⟨(x.1, ⟨y0 - 1, by omega⟩), ?_, ?_⟩
      · dsimp only; omega
      · rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
    · refine ⟨(x.1, ⟨y1 + 1, h1⟩), ?_, ?_⟩
      · dsimp only; omega
      · rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega

/-- **Exact Decomposition of `Pstar` into `≤ 4 * b` Side Intervals of Length `≤ 45 * d` (SM line 153):**
Given a cell rectangle `V_cells = Icc r0 r1 ×ˢ Icc c0 c1 ⊆ grid (N * K)` and occupied cells
`A_cells ⊆ V_cells`, let `b = (A_cells ∩ artificialCells (N * K) V_cells).card`,
`V = physRect L d r0 r1 c0 c1`, `A_star = A_cells.biUnion (cellSites L d)`.
Then for `d ≥ 2`, `Pstar V A_star d` is an EXACT union of a set `Is` of `≤ 4 * b` side intervals
on the 4 sides of `V`, each of length `≤ 45 * d`! -/
theorem Pstar_eq_biUnion_sideIntervals {L d r0 r1 c0 c1 : ℕ}
    (hd : 2 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1) :
    let M := N_of_Ld L d * K_of_d d
    let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
    let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
    let V := physRect L d r0 r1 c0 c1
    let A_star := A_cells.biUnion (cellSites L d)
    let b := (A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)).card
    ∃ Is : Finset (SideInterval L),
      Is.card ≤ 4 * b ∧
      Pstar V A_star d = Is.biUnion SideInterval.sites ∧
      (∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1)) ∧
      (∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) := by
  set M := N_of_Ld L d * K_of_d d
  set x0 := axisStart L M r0
  set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0
  set y1 := axisStart L M (c1 + 1) - 1
  have hK : 1 ≤ K_of_d d := K_of_d_pos (by omega)
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds (by omega) hN
  have hq : 0 < L / M := by omega
  have hx1_pos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
  have hy1_pos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
  have hx01 : x0 ≤ x1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have hmul : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [x0, x1]; omega
  have hy01 : y0 ≤ y1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have hmul : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [y0, y1]; omega
  have hx1L : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    dsimp only [x1]; omega
  have hy1L : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    dsimp only [y1]; omega
  have hV_box : physRect L d r0 r1 c0 c1 = boxSites L x0 x1 y0 y1 :=
    physRect_eq_boxSites (by omega) hN
  -- For each cell `u` and each of the 4 sides `s ∈ Fin 4`, build the exact interval of sites on side `s`
  -- within `gridDist ≤ 2 d + 1` of `cellSites L d u` (when side `s` is artificial AND within reach!).
  let B_art := A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)
  -- Helper: check if side `s` is artificial and within `2 d + 1` of cell `u`:
  let ux0 (u : Point) := axisStart L M u.1
  let ux1 (u : Point) := axisStart L M (u.1 + 1) - 1
  let uy0 (u : Point) := axisStart L M u.2
  let uy1 (u : Point) := axisStart L M (u.2 + 1) - 1
  let sideActive (s : Fin 4) : Prop :=
    match s.1 with
    | 0 => 0 < x0
    | 1 => x1 + 1 < L
    | 2 => 0 < y0
    | _ => y1 + 1 < L
  let sidePerpDist (u : Point) (s : Fin 4) : ℕ :=
    match s.1 with
    | 0 => distToIcc x0 (ux0 u) (ux1 u)
    | 1 => distToIcc x1 (ux0 u) (ux1 u)
    | 2 => distToIcc y0 (uy0 u) (uy1 u)
    | _ => distToIcc y1 (uy0 u) (uy1 u)
  let mkInt (u : Point) (s : Fin 4) : SideInterval L :=
    let rem := 2 * d + 1 - sidePerpDist u s
    match s.1 with
    | 0 => ⟨true, x0, max y0 (uy0 u - rem), min y1 (uy1 u + rem)⟩
    | 1 => ⟨true, x1, max y0 (uy0 u - rem), min y1 (uy1 u + rem)⟩
    | 2 => ⟨false, y0, max x0 (ux0 u - rem), min x1 (ux1 u + rem)⟩
    | _ => ⟨false, y1, max x0 (ux0 u - rem), min x1 (ux1 u + rem)⟩
  let validPair (us : Point × Fin 4) : Prop :=
    sideActive us.2 ∧ sidePerpDist us.1 us.2 ≤ 2 * d + 1
  let Is : Finset (SideInterval L) :=
    ((B_art ×ˢ (univ : Finset (Fin 4))).filter validPair).image (fun us => mkInt us.1 us.2)
  have hcell_bounds : ∀ u ∈ Icc r0 r1 ×ˢ Icc c0 c1,
      x0 ≤ ux0 u ∧ ux0 u ≤ ux1 u ∧ ux1 u ≤ x1 ∧ ux1 u - ux0 u + 1 ≤ 40 * d ∧
      y0 ≤ uy0 u ∧ uy0 u ≤ uy1 u ∧ uy1 u ≤ y1 ∧ uy1 u - uy0 u + 1 ≤ 40 * d := by
    intro u hu
    have ⟨hu1, hu2⟩ := mem_product.mp hu
    have hu1' := mem_Icc.mp hu1; have hu2' := mem_Icc.mp hu2
    have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
    have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
    have hm1 := axisStart_mono (L := L) (M := M) hu1'.1
    have hm2 := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm3 := axisStart_mono (L := L) (M := M) hu2'.1
    have hm4 := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    dsimp only [x0, x1, y0, y1, ux0, ux1, uy0, uy1]
    split_ifs at hstep1 hstep2 <;> omega
  -- Key fact: if `u ∈ A_cells` is within `2 d + 1` of an artificial side `s` of `V`, then `u ∈ B_art`!
  have hu_in_art : ∀ u ∈ A_cells, ∀ s : Fin 4, validPair (u, s) → u ∈ B_art := by
    intro u hu s ⟨hact, hdist⟩
    refine mem_inter.mpr ⟨hu, mem_filter.mpr ⟨hA_sub hu, ?_⟩⟩
    have hu_rect := mem_product.mp (hA_sub hu)
    have hu1 := mem_Icc.mp hu_rect.1; have hu2 := mem_Icc.mp hu_rect.2
    have hcb := hcell_bounds u (hA_sub hu)
    -- Any cell not touching side `s` has distance `≥ 20 * d > 2 * d + 1` from side `s`!
    fin_cases s
    · -- Top (`0 < x0` ⇒ `0 < r0`, and `u.1 = r0` else `ux0 u - x0 ≥ 20 d > 2 d + 1`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hr0_pos : 0 < r0 := Classical.byContradiction fun h0 => by
        have hr0 : r0 = 0 := by omega
        have hx0_zero : x0 = 0 := by dsimp only [x0]; rw [hr0, axisStart_zero]
        omega
      have hur : u.1 = r0 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ u.1 by omega)
        have h1 : 1 * (L / M) ≤ (u.1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ ux0 u - x0 := by dsimp only [ux0, x0]; omega
        omega
      refine ⟨(r0 - 1, u.2), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; left; exact ⟨Or.inr (by omega), rfl⟩
    · -- Bottom (`x1 + 1 < L` ⇒ `r1 + 1 < M`, and `u.1 = r1`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hr1_lt : r1 + 1 < M := Classical.byContradiction fun hge => by
        have hr1 : r1 + 1 = M := by omega
        have hL : axisStart L M (r1 + 1) = L := by rw [hr1, axisStart_end hM]
        dsimp only [x1] at hact; omega
      have hur : u.1 = r1 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
        have h1 : 1 * (L / M) ≤ (r1 + 1 - (u.1 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ axisStart L M (r1 + 1) - axisStart L M (u.1 + 1) := by omega
        dsimp only [x1, ux1] at hdist; omega
      refine ⟨(r1 + 1, u.2), mem_sdiff.mpr ⟨grid_mem.mpr ⟨hr1_lt, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; left; exact ⟨Or.inl (by omega), rfl⟩
    · -- Left (`0 < y0` ⇒ `0 < c0`, and `u.2 = c0`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hc0_pos : 0 < c0 := Classical.byContradiction fun h0 => by
        have hc0 : c0 = 0 := by omega
        have hy0_zero : y0 = 0 := by dsimp only [y0]; rw [hc0, axisStart_zero]
        omega
      have huc : u.2 = c0 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ u.2 by omega)
        have h1 : 1 * (L / M) ≤ (u.2 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ uy0 u - y0 := by dsimp only [uy0, y0]; omega
        omega
      refine ⟨(u.1, c0 - 1), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; right; exact ⟨rfl, Or.inr (by omega)⟩
    · -- Right (`y1 + 1 < L` ⇒ `c1 + 1 < M`, and `u.2 = c1`)
      dsimp only [sideActive, sidePerpDist, distToIcc] at hact hdist
      have hc1_lt : c1 + 1 < M := Classical.byContradiction fun hge => by
        have hc1 : c1 + 1 = M := by omega
        have hL : axisStart L M (c1 + 1) = L := by rw [hc1, axisStart_end hM]
        dsimp only [y1] at hact; omega
      have huc : u.2 = c1 := Classical.byContradiction fun hne => by
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
        have h1 : 1 * (L / M) ≤ (c1 + 1 - (u.2 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hge : 20 * d ≤ axisStart L M (c1 + 1) - axisStart L M (u.2 + 1) := by omega
        dsimp only [y1, uy1] at hdist; omega
      refine ⟨(u.1, c1 + 1), mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, hc1_lt⟩, ?_⟩, ?_⟩
      · simp only [mem_product, mem_Icc]; omega
      · rw [strictSide_iff]; right; exact ⟨rfl, Or.inl (by omega)⟩
  -- Prove the 4 required properties of `Is`!
  refine ⟨Is, ?_, ?_, ?_, ?_⟩
  · -- `Is.card ≤ 4 * B_art.card`
    calc Is.card ≤ ((B_art ×ˢ (univ : Finset (Fin 4))).filter validPair).card := card_image_le
      _ ≤ (B_art ×ˢ (univ : Finset (Fin 4))).card := card_le_card (filter_subset _ _)
      _ = B_art.card * 4 := by simp [card_product]
      _ = 4 * B_art.card := mul_comm _ _
  · -- Exact equality `Pstar V A_star d = Is.biUnion SideInterval.sites`!
    ext p
    simp only [Pstar, mem_filter, hV_box, artSides_boxSites_iff hx01 hy01 hx1L hy1L, mem_biUnion]
    constructor
    · rintro ⟨⟨hpV, hside_p⟩, a, ⟨u, huA, hau⟩, hpa⟩
      rw [cellSites_eq_boxSites (by omega) hN u] at hau
      have hau' := (mem_filter.mp hau).2
      have hpV' := (mem_filter.mp hpV).2
      rw [gridDist_eq_natDist] at hpa
      have hcb := hcell_bounds u (hA_sub huA)
      have hdx : distToIcc p.1.1 (ux0 u) (ux1 u) ≤ natDist p.1.1 a.1.1 :=
        distToIcc_le_natDist hau'.1 hau'.2.1
      have hdy : distToIcc p.2.1 (uy0 u) (uy1 u) ≤ natDist p.2.1 a.2.1 :=
        distToIcc_le_natDist hau'.2.2.1 hau'.2.2.2
      -- Pick the active side `s : Fin 4` containing `p`!
      have hex_s : ∃ s : Fin 4, validPair (u, s) ∧ p ∈ (mkInt u s).sites := by
        rcases hside_p with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h0, he⟩ | ⟨h1, he⟩
        · refine ⟨0, ⟨h0, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
            max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdx hpa; omega
        · refine ⟨1, ⟨h1, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
            max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdx hpa; omega
        · refine ⟨2, ⟨h0, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte, max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdy hpa; omega
        · refine ⟨3, ⟨h1, by dsimp only [sidePerpDist]; rw [← he]; omega⟩, ?_⟩
          simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte, max_le_iff, le_min_iff, sidePerpDist]
          dsimp only [distToIcc] at hdx hdy ⊢; rw [he] at hdy hpa; omega
      obtain ⟨s, hval, hpI⟩ := hex_s
      refine ⟨mkInt u s, mem_image.mpr ⟨(u, s), mem_filter.mpr
        ⟨mem_product.mpr ⟨hu_in_art u huA s hval, mem_univ s⟩, hval⟩, rfl⟩, hpI⟩
    · rintro ⟨I, hI, hpI⟩
      rcases mem_image.mp hI with ⟨⟨u, s⟩, hus, rfl⟩
      have ⟨hus_prod, hact, hperp⟩ := mem_filter.mp hus
      have hu_art := (mem_product.mp hus_prod).1
      have huA : u ∈ A_cells := (mem_inter.mp hu_art).1
      have hcb := hcell_bounds u (hA_sub huA)
      -- Construct the exact witness `a ∈ cellSites L d u` minimizing `gridDist p a`!
      obtain ⟨ar, har0, har1, har_dist⟩ := exists_in_Icc_natDist_eq (c := p.1.1) hcb.2.1
      obtain ⟨ac, hac0, hac1, hac_dist⟩ := exists_in_Icc_natDist_eq (c := p.2.1) hcb.2.2.2.2.2.1
      let a : Site L := (⟨ar, by omega⟩, ⟨ac, by omega⟩)
      have ha_cell : a ∈ cellSites L d u := by
        rw [cellSites_eq_boxSites (by omega) hN u]
        exact mem_filter.mpr ⟨mem_univ _, har0, har1, hac0, hac1⟩
      have hp_dist : gridDist p a = distToIcc p.1.1 (ux0 u) (ux1 u) + distToIcc p.2.1 (uy0 u) (uy1 u) := by
        rw [gridDist_eq_natDist]; dsimp only [a]; rw [har_dist, hac_dist]
      fin_cases s
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
          max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inl ⟨hact, hpI.1⟩⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, ↓reduceIte,
          max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inr (Or.inl ⟨hact, hpI.1⟩)⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
          ↓reduceIte, max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inr (Or.inr (Or.inl ⟨hact, hpI.1⟩))⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
      · simp only [SideInterval.sites, mkInt, mem_filter, mem_univ, true_and, Bool.false_eq_true,
          ↓reduceIte, max_le_iff, le_min_iff] at hpI
        dsimp only [sideActive, sidePerpDist] at hact hperp
        refine ⟨⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, Or.inr (Or.inr (Or.inr ⟨hact, hpI.1⟩))⟩,
          a, ⟨u, huA, ha_cell⟩, ?_⟩
        rw [hp_dist, hpI.1]; dsimp only [sidePerpDist, distToIcc] at hpI hperp ⊢; omega
  · -- Each `I ∈ Is` lies on one of the 4 sides `{x0, x1}` or `{y0, y1}`
    intro I hI
    rcases mem_image.mp hI with ⟨⟨u, s⟩, _, rfl⟩
    fin_cases s <;> dsimp only [mkInt] <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      first | exact Or.inl rfl | exact Or.inr rfl
  · -- Each `I ∈ Is` has `fixed < L`, `a0 ≤ a1 < L`, and length `≤ 45 * d`!
    intro I hI
    rcases mem_image.mp hI with ⟨⟨u, s⟩, hus, rfl⟩
    have ⟨hus_prod, _, hperp⟩ := mem_filter.mp hus
    have huA : u ∈ A_cells := (mem_inter.mp (mem_product.mp hus_prod).1).1
    have ⟨hx0u, hux01, hux1, huxlen, hy0u, huy01, huy1, huylen⟩ := hcell_bounds u (hA_sub huA)
    have hclip : ∀ (lo hi a b rem : ℕ), lo ≤ a → a ≤ b → b ≤ hi → hi < L →
        b - a + 1 ≤ 40 * d → rem ≤ 2 * d + 1 →
        max lo (a - rem) ≤ min hi (b + rem) ∧ min hi (b + rem) < L ∧
        min hi (b + rem) - max lo (a - rem) + 1 ≤ 45 * d := fun lo hi a b rem h1 h2 h3 h4 h5 h6 => by
      refine ⟨by omega, by omega, ?_⟩
      have hle1 : min hi (b + rem) ≤ b + rem := min_le_right _ _
      have hge1 : a - rem ≤ max lo (a - rem) := le_max_right _ _
      omega
    fin_cases s
    · dsimp only [mkInt]
      have hc := hclip y0 y1 (uy0 u) (uy1 u) (2 * d + 1 - sidePerpDist u 0)
        hy0u huy01 huy1 hy1L huylen (Nat.sub_le _ _)
      exact ⟨by omega, hc.1, hc.2.1, hc.2.2⟩
    · dsimp only [mkInt]
      have hc := hclip y0 y1 (uy0 u) (uy1 u) (2 * d + 1 - sidePerpDist u 1)
        hy0u huy01 huy1 hy1L huylen (Nat.sub_le _ _)
      exact ⟨hx1L, hc.1, hc.2.1, hc.2.2⟩
    · dsimp only [mkInt]
      have hc := hclip x0 x1 (ux0 u) (ux1 u) (2 * d + 1 - sidePerpDist u 2)
        hx0u hux01 hux1 hx1L huxlen (Nat.sub_le _ _)
      exact ⟨by omega, hc.1, hc.2.1, hc.2.2⟩
    · dsimp only [mkInt]
      have hc := hclip x0 x1 (ux0 u) (ux1 u) (2 * d + 1 - sidePerpDist u 3)
        hx0u hux01 hux1 hx1L huxlen (Nat.sub_le _ _)
      exact ⟨hy1L, hc.1, hc.2.1, hc.2.2⟩

/-! ## 4. Idle Wires, Forward Growing Regions `V_s`, and Concrete `StrictRound` (SM lines 188, 233) -/

/-- Forward growing region `V_s = {x ∈ V | farFrom P_star (d - s) x}` (SM line 233). -/
def growRegion {L : ℕ} (V P_star : Finset (Site L)) (d s : ℕ) : Finset (Site L) :=
  V.filter (farFrom P_star (d - s))

/-- Exact helper: counting sites in `V` with `gridDist` to `S` in `[lo, hi]` (for `hi ≤ d`)! -/
theorem dist_band_card_le {L x0 x1 y0 y1 d : ℕ} (hd : 1 ≤ d)
    (S : Finset (Site L)) (Is : Finset (SideInterval L))
    (hS_eq : S = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d)
    {lo hi : ℕ} (hhi : hi ≤ d) :
    let V := boxSites L x0 x1 y0 y1
    (V.filter fun x => (∀ p ∈ S, lo ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p ≤ hi)).card ≤
      (hi + 1 - lo) * (Is.card * (48 * d)) := by
  intro V
  let Shell (ρ : ℕ) : Finset (Site L) :=
    V.filter fun x => (∀ p ∈ S, ρ ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p = ρ)
  have hsub : (V.filter fun x => (∀ p ∈ S, lo ≤ gridDist x p) ∧ (∃ p ∈ S, gridDist x p ≤ hi)) ⊆
      (Icc lo hi).biUnion Shell := by
    intro x hx
    have ⟨hxV, hlo, p0, hp0S, hp0_le⟩ := mem_filter.mp hx
    -- Let `ρ` be the minimum of `gridDist x p` over `p ∈ S`!
    have hSne : S.Nonempty := ⟨p0, hp0S⟩
    obtain ⟨p_min, hp_min_S, hmin⟩ := exists_min_image S (gridDist x) hSne
    let ρ := gridDist x p_min
    have hρ_lo : lo ≤ ρ := hlo p_min hp_min_S
    have hρ_hi : ρ ≤ hi := (hmin p0 hp0S).trans hp0_le
    exact mem_biUnion.mpr ⟨ρ, mem_Icc.mpr ⟨hρ_lo, hρ_hi⟩,
      mem_filter.mpr ⟨hxV, fun p hp => hmin p hp, p_min, hp_min_S, rfl⟩⟩
  calc _ ≤ ((Icc lo hi).biUnion Shell).card := card_le_card hsub
    _ ≤ ∑ ρ ∈ Icc lo hi, (Shell ρ).card := card_biUnion_le
    _ ≤ ∑ _ρ ∈ Icc lo hi, (Is.card * (48 * d)) := sum_le_sum fun ρ hρ =>
        exact_shell_card_le hd S Is hS_eq hI_side hI_lt (le_trans (mem_Icc.mp hρ).2 hhi)
    _ = (hi + 1 - lo) * (Is.card * (48 * d)) := by rw [sum_const, Nat.card_Icc, smul_eq_mul]

/-- Every site in a physical rectangle of sides `≥ 2` participates in an internal edge of the
rectangle in one of ANY 4 consecutive layers (`t₀, t₀ + 1, t₀ + 2, t₀ + 3`)! -/
theorem four_layers_cover_internal_edge {L : ℕ} (t₀ : ℕ) {x y : Site L} (hxy : gridDist x y = 1) :
    ∃ r : Fin 4,
      (x, y) ∈ matchingEdges L ⟨(t₀ + r.1) % 4, Nat.mod_lt _ (by decide)⟩ ∨
      (y, x) ∈ matchingEdges L ⟨(t₀ + r.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨m, hm⟩ := matchingEdges_cover_nn hxy
  -- Choose `r ∈ Fin 4` so `(t₀ + r.1) % 4 = m.1`!
  let r : Fin 4 := ⟨(m.1 + 4 - t₀ % 4) % 4, Nat.mod_lt _ (by decide)⟩
  have hmod : (⟨(t₀ + r.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = m := by
    apply Fin.ext; dsimp only [r]; omega
  refine ⟨r, ?_⟩
  rw [hmod]
  exact hm

/-- **SM Line 188 (Concrete Idle-Wire Count Bound `|J| ≤ 1060 * b * d`):**
For `d ≥ 4`, every site `x ∈ V` (`V = boxSites L x0 x1 y0 y1`, sides `≥ 2`) with `farFrom P_star 4 x`
is touched by a gate of `G` in the last 4 layers `d - 4 .. d - 1`!
Hence the set `J` of wires in `V` never touched by `G` satisfies `J.card ≤ 960 * b * d ≤ idleBound b d`! -/
theorem idle_wires_card_le {L x0 x1 y0 y1 d b : ℕ}
    (hd : 4 ≤ d) (hx : x0 + 1 ≤ x1) (_hy : y0 + 1 ≤ y1) (hxL : x1 < L) (_hyL : y1 < L)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    let J := V.filter fun x => ∀ t < d, ∀ e ∈ matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩,
      inTerminalG V P_star d t e → x ≠ e.1 ∧ x ≠ e.2
    J.card ≤ idleBound b d := by
  intro V J
  -- Every `x ∈ V` with `farFrom P_star 4 x` has a neighbor `y ∈ V` (`gridDist x y = 1`),
  -- covered in the last 4 layers `d - 4 .. d - 1`!
  have hJ_sub : J ⊆ V.filter fun x => (∀ p ∈ P_star, 0 ≤ gridDist x p) ∧ (∃ p ∈ P_star, gridDist x p ≤ 4) := by
    intro x hxJ
    simp only [J, mem_filter] at hxJ
    obtain ⟨hxV, hnt⟩ := hxJ
    refine mem_filter.mpr ⟨hxV, fun _ _ => Nat.zero_le _, ?_⟩
    exact Classical.byContradiction fun hno => by
      have hfar4 : farFrom P_star 4 x := fun p hp =>
        Classical.byContradiction fun hle => hno ⟨p, hp, by omega⟩
      -- Pick an internal neighbor `y ∈ V` of `x` (exists since `x0 + 1 ≤ x1`)!
      have hxV' := (mem_filter.mp hxV).2
      have hex_y : ∃ y ∈ V, gridDist x y = 1 := by
        by_cases hxr : x.1.1 < x1
        · refine ⟨(⟨x.1.1 + 1, by omega⟩, x.2), mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
          rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
        · refine ⟨(⟨x.1.1 - 1, by omega⟩, x.2), mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
          rw [gridDist_eq_natDist]; unfold natDist; dsimp only; omega
      obtain ⟨y, hyV, hxy⟩ := hex_y
      obtain ⟨r, hr⟩ := four_layers_cover_internal_edge (d - 4) hxy
      let t := (d - 4) + r.1
      have ht_lt : t < d := by dsimp only [t]; omega
      have hfar3_y : farFrom P_star 3 y := farFrom_step hfar4 (by omega)
      have hdt : d - (t + 1) ≤ 3 := by dsimp only [t]; omega
      rcases hr with he | he
      · have hG : inTerminalG V P_star d t (x, y) :=
          ⟨hxV, hyV, farFrom_mono hfar4 (by omega), farFrom_mono hfar3_y hdt⟩
        exact (hnt t ht_lt (x, y) he hG).1 rfl
      · have hG : inTerminalG V P_star d t (y, x) :=
          ⟨hyV, hxV, farFrom_mono hfar3_y hdt, farFrom_mono hfar4 (by omega)⟩
        exact (hnt t ht_lt (y, x) he hG).2 rfl
  have hband := dist_band_card_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
    (by omega : 1 ≤ d) P_star Is hS_eq hI_side hI_lt (lo := 0) (hi := 4) hd
  have h1 : J.card ≤ 5 * (Is.card * (48 * d)) := (card_le_card hJ_sub).trans hband
  have h2 : Is.card * (48 * d) ≤ (4 * b) * (48 * d) := Nat.mul_le_mul_right _ hIs_card
  unfold idleBound
  nlinarith

/-- **SM Line 233 (Forward Shell Increment Bound `|V_{s+4} \ V_s| ≤ 768 * b * d`):** -/
theorem forward_shell_card_le {L x0 x1 y0 y1 d b s : ℕ} (hd : 1 ≤ d)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    (growRegion V P_star d (s + 4) \ growRegion V P_star d s).card ≤ 768 * b * d := by
  intro V
  have hsub : growRegion V P_star d (s + 4) \ growRegion V P_star d s ⊆
      V.filter fun x =>
        (∀ p ∈ P_star, d - (s + 4) + 1 ≤ gridDist x p) ∧
        (∃ p ∈ P_star, gridDist x p ≤ d - s) := by
    intro x hx
    have ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    have ⟨hxV, hfar1⟩ := mem_filter.mp hx1
    have hnot2 : ¬ farFrom P_star (d - s) x := fun h => hx2 (mem_filter.mpr ⟨hxV, h⟩)
    refine mem_filter.mpr ⟨hxV, fun p hp => by have := hfar1 p hp; omega, ?_⟩
    exact Classical.byContradiction fun hno =>
      hnot2 fun p hp => Classical.byContradiction fun hle => hno ⟨p, hp, by omega⟩
  have hband := dist_band_card_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
    hd P_star Is hS_eq hI_side hI_lt (lo := d - (s + 4) + 1) (hi := d - s) (Nat.sub_le d s)
  have h1 := (card_le_card hsub).trans hband
  have hdiff : d - s + 1 - (d - (s + 4) + 1) ≤ 4 := by omega
  have h2 : (d - s + 1 - (d - (s + 4) + 1)) * (Is.card * (48 * d)) ≤ 4 * ((4 * b) * (48 * d)) :=
    Nat.mul_le_mul hdiff (Nat.mul_le_mul_right _ hIs_card)
  nlinarith

/-- **SM Line 233 (Forward Region Component Roots Bound `roots.card ≤ 1 + 192 * b * d`):**
Every growing region `V_s` (mapped to `Point` via `siteToPoint`) has a root set `roots ⊆ V_s`
of cardinality `≤ 1 + 192 * b * d` such that `strictSpans V_s (gridNNEdges V_s) roots`! -/
theorem forward_roots_exist {L x0 x1 y0 y1 d b s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    let Vs := (growRegion V P_star d s).image siteToPoint
    ∃ roots : Labels, roots.card ≤ 1 + 192 * b * d ∧ strictSpans Vs (gridNNEdges Vs) roots := by
  intro V Vs
  -- Root set: `{(x0, y0)}` (if `growRegion = V`), plus boundary vertices of `growRegion` adjacent to `V \ growRegion`!
  let Cut : Finset (Site L) :=
    (growRegion V P_star d s).filter fun x => ∃ y ∈ V \ growRegion V P_star d s, gridDist x y = 1
  by_cases hfull : growRegion V P_star d s = V
  · -- Entire rectangle survives: 1 root `(x0, y0)` suffices!
    have hVs_eq : Vs = Icc x0 x1 ×ˢ Icc y0 y1 := by
      dsimp only [Vs]; rw [hfull]; exact boxSites_image_eq hxL hyL
    refine ⟨{(x0, y0)}, by simp, gridNNEdges_allSides Vs, fun p hp => ?_⟩
    rw [hVs_eq] at hp ⊢
    refine ⟨(x0, y0), mem_singleton_self _, ?_⟩
    exact (box_island_strictSide hx hy).2 p hp (x0, y0)
      (mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, hx⟩, mem_Icc.mpr ⟨le_rfl, hy⟩⟩)
  · -- Proper subset: pick any `z ∈ V \ growRegion`, and every `x ∈ growRegion` connects inside
    -- `growRegion` to a vertex of `Cut` (by taking a `strictSide`-path in `V` from `x` to `z`)!
    have hne_out : (V \ growRegion V P_star d s).Nonempty :=
      Classical.byContradiction fun hemp => by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hfull (Finset.Subset.antisymm (filter_subset _ _) hemp)
    obtain ⟨z, hz_out⟩ := hne_out
    have hCut_sub : Cut ⊆ V.filter fun x =>
        (∀ p ∈ P_star, d - s + 1 ≤ gridDist x p) ∧ (∃ p ∈ P_star, gridDist x p = d - s + 1) := by
      intro x hxC
      have ⟨hxG, y, hyOut, hxy⟩ := mem_filter.mp hxC
      have ⟨hxV, hfarX⟩ := mem_filter.mp hxG
      have ⟨hyV, hyNotG⟩ := mem_sdiff.mp hyOut
      have hnotY : ¬ farFrom P_star (d - s) y := fun h => hyNotG (mem_filter.mpr ⟨hyV, h⟩)
      refine mem_filter.mpr ⟨hxV, fun p hp => by have := hfarX p hp; omega, ?_⟩
      exact Classical.byContradiction fun hno =>
        hnotY fun p hp => Classical.byContradiction fun hle => by
          have htri := gridDist_triangle x y p
          have hgx := hfarX p hp
          have heq : gridDist x p = d - s + 1 := by omega
          exact hno ⟨p, hp, heq⟩
    have hCut_card : (Cut.image siteToPoint).card ≤ 1 + 192 * b * d := by
      have hds_le : d - s + 1 ≤ d := by omega
      have hsh := exact_shell_card_le (x0 := x0) (x1 := x1) (y0 := y0) (y1 := y1)
        hd P_star Is hS_eq hI_side hI_lt hds_le
      have h1 : Cut.card ≤ Is.card * (48 * d) := (card_le_card hCut_sub).trans hsh
      have h2 : Is.card * (48 * d) ≤ (4 * b) * (48 * d) := Nat.mul_le_mul_right _ hIs_card
      calc (Cut.image siteToPoint).card ≤ Cut.card := card_image_le
        _ ≤ 1 + 192 * b * d := by nlinarith
    refine ⟨Cut.image siteToPoint, hCut_card, gridNNEdges_allSides Vs, fun p hp => ?_⟩
    -- Prove `p ∈ Vs` is `strictSide`-linked inside `Vs` to some `r ∈ Cut.image siteToPoint`!
    -- Consider `f (q : Point) : Prop := ¬ linked strictSide Vs p q` on the connected box `V.image siteToPoint`!
    -- Wait: simpler! Define `Comp := Vs.filter fun q => linked strictSide Vs p q`!
    -- Since `Comp` is a nonempty subset of `V_pts = Icc x0 x1 ×ˢ Icc y0 y1` not containing `siteToPoint z`,
    -- by connectivity of `V_pts` (`box_island_strictSide`), `Comp` has a `strictSide` edge to `V_pts \ Comp`!
    -- Its endpoint in `Comp` MUST have a `strictSide` neighbor in `V_pts \ Vs`, hence lies in `Cut.image siteToPoint`!
    let V_pts := V.image siteToPoint
    have hV_pts_eq : V_pts = Icc x0 x1 ×ˢ Icc y0 y1 := boxSites_image_eq hxL hyL
    let Comp : Finset Point := Vs.filter fun q => linked strictSide Vs p q
    have hp_in_Comp : p ∈ Comp := mem_filter.mpr ⟨hp, fun _ _ => Iff.rfl⟩
    have hz_in_Vpts : siteToPoint z ∈ V_pts := mem_image_of_mem _ (mem_sdiff.mp hz_out).1
    have hz_not_Comp : siteToPoint z ∉ Comp := by
      intro hzC
      have hzVs : siteToPoint z ∈ Vs := (mem_filter.mp hzC).1
      rcases mem_image.mp hzVs with ⟨z', hz', heq⟩
      have hzz : z' = z := siteToPoint_injective L heq
      exact (mem_sdiff.mp hz_out).2 (hzz ▸ hz')
    -- By connectivity of `V_pts`, `q ↦ q ∈ Comp` is NOT constant on `strictSide`-edges of `V_pts`!
    have hex_edge : ∃ q₁ ∈ Comp, ∃ q₂ ∈ V_pts, q₂ ∉ Comp ∧ strictSide q₁ q₂ :=
      Classical.byContradiction fun hno => by
        have hconst : ConstantOnEdges strictSide V_pts (fun q => q ∈ Comp) := by
          intro a ha b hb hab
          constructor
          · intro haC; exact Classical.byContradiction fun hbC => hno ⟨a, haC, b, hb, hbC, hab⟩
          · intro hbC; exact Classical.byContradiction fun haC =>
              hno ⟨b, hbC, a, ha, haC, strictSide_symm hab⟩
        have hisl : island strictSide V_pts := by rw [hV_pts_eq]; exact box_island_strictSide hx hy
        have hp_Vpts : p ∈ V_pts := by
          rcases mem_image.mp hp with ⟨x, hx, rfl⟩
          exact mem_image_of_mem _ (mem_filter.mp hx).1
        exact hz_not_Comp ((hisl.2 p hp_Vpts (siteToPoint z) hz_in_Vpts _ hconst).mp hp_in_Comp)
    obtain ⟨q₁, hq₁C, q₂, hq₂V, hq₂notC, hside⟩ := hex_edge
    have ⟨hq₁Vs, hlink⟩ := mem_filter.mp hq₁C
    -- `q₂` cannot be in `Vs`, else `q₂` would be `strictSide`-linked to `q₁`, hence to `p`, hence in `Comp`!
    have hq₂notVs : q₂ ∉ Vs := by
      intro hq₂Vs
      apply hq₂notC
      refine mem_filter.mpr ⟨hq₂Vs, fun f hf => (hlink f hf).trans (hf q₁ hq₁Vs q₂ hq₂Vs hside)⟩
    rcases mem_image.mp hq₁Vs with ⟨x₁, hx₁G, rfl⟩
    rcases mem_image.mp hq₂V with ⟨x₂, hx₂V, rfl⟩
    have hx₂notG : x₂ ∉ growRegion V P_star d s := fun h => hq₂notVs (mem_image_of_mem _ h)
    have hx₁Cut : x₁ ∈ Cut := mem_filter.mpr ⟨hx₁G, x₂, mem_sdiff.mpr ⟨hx₂V, hx₂notG⟩,
      (gridDist_eq_one_iff_strictSide x₁ x₂).mpr hside⟩
    exact ⟨siteToPoint x₁, mem_image_of_mem _ hx₁Cut, hlink⟩

/-- Every internal edge of `V_s` (for `s + 4 ≤ d`) is visited in layers `s .. s + 3` of `G`! -/
theorem four_layers_cover_V_s {L d s : ℕ} (hs : s + 4 ≤ d)
    {V P_star : Finset (Site L)} {e : Edge}
    (he : e ∈ gridNNEdges ((growRegion V P_star d s).image siteToPoint)) :
    ∃ r : Fin 4, ∃ e_phys : Site L × Site L,
      e_phys ∈ matchingEdges L ⟨(s + r.1) % 4, Nat.mod_lt _ (by decide)⟩ ∧
      inTerminalG V P_star d (s + r.1) e_phys ∧
      ((siteToPoint e_phys.1, siteToPoint e_phys.2) = e ∨
       (siteToPoint e_phys.2, siteToPoint e_phys.1) = e) := by
  have he1 := gridNNEdges_mem_left he
  have he2 := gridNNEdges_mem_right he
  rcases mem_image.mp he1 with ⟨x, hxG, hx_eq⟩
  rcases mem_image.mp he2 with ⟨y, hyG, hy_eq⟩
  have hside : strictSide (siteToPoint x) (siteToPoint y) := by
    rw [hx_eq, hy_eq, strictSide_iff]
    have h := (mem_filter.mp he).2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Or.inl h1, h2⟩
    · right; exact ⟨h1, Or.inl h2⟩
  have hdist : gridDist x y = 1 := (gridDist_eq_one_iff_strictSide x y).mpr hside
  obtain ⟨r, hr⟩ := four_layers_cover_internal_edge s hdist
  have ⟨hxV, hfarX⟩ := mem_filter.mp hxG
  have ⟨hyV, hfarY⟩ := mem_filter.mp hyG
  have hdt : d - (s + r.1 + 1) ≤ d - s := by omega
  rcases hr with h1 | h2
  · exact ⟨r, (x, y), h1, ⟨hxV, hyV, farFrom_mono hfarX hdt, farFrom_mono hfarY hdt⟩,
      Or.inl (Prod.ext hx_eq hy_eq)⟩
  · exact ⟨r, (y, x), h2, ⟨hyV, hxV, farFrom_mono hfarY hdt, farFrom_mono hfarX hdt⟩,
      Or.inr (Prod.ext hx_eq hy_eq)⟩

/-- **Concrete `StrictRound` on `V_s` with `strictRoundCost ≤ forwardRoundB b d` (SM line 247)!** -/
theorem concrete_forward_round {L x0 x1 y0 y1 d b s : ℕ} (hd : 2 ≤ d) (hs1 : 1 ≤ s) (hs4 : s + 4 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hsize : (boxSites L x0 x1 y0 y1).card ≤ (120 * d * K_of_d d) ^ 2)
    (P_star : Finset (Site L)) (Is : Finset (SideInterval L))
    (hIs_card : Is.card ≤ 4 * b)
    (hS_eq : P_star = Is.biUnion SideInterval.sites)
    (hI_side : ∀ I ∈ Is, if I.isHoriz then (I.fixed = x0 ∨ I.fixed = x1) else (I.fixed = y0 ∨ I.fixed = y1))
    (hI_lt : ∀ I ∈ Is, I.fixed < L ∧ I.a0 ≤ I.a1 ∧ I.a1 < L ∧ I.a1 - I.a0 + 1 ≤ 45 * d) :
    let V := boxSites L x0 x1 y0 y1
    let Vs := (growRegion V P_star d s).image siteToPoint
    let Vs4 := (growRegion V P_star d (s + 4)).image siteToPoint
    let roundEdges : List Edge :=
      ((List.finRange 4).flatMap fun r =>
        (matchingEdges L ⟨(s + r.1) % 4, Nat.mod_lt _ (by decide)⟩).filterMap fun e =>
          if inTerminalG V P_star d (s + r.1) e then
            some (siteToPoint e.1, siteToPoint e.2)
          else none)
    ∃ r : StrictRound Vs,
      r.xs = (Vs4 \ Vs).toList ∧
      r.g = roundEdges.length ∧
      (∀ t : Fin roundEdges.length, r.e t.1 = roundEdges.get t) ∧
      strictRoundCost r (forwardAlpha d) (forwardT d) ≤ forwardRoundB b d := by
  intro V Vs Vs4 roundEdges
  obtain ⟨roots, hroots_card, hspan⟩ := forward_roots_exist (by omega : 1 ≤ d) hs1 hx hy hxL hyL
    P_star Is hIs_card hS_eq hI_side hI_lt
  have hshell_card : (Vs4 \ Vs).card ≤ 768 * b * d := by
    have hsub : Vs4 \ Vs ⊆ (growRegion V P_star d (s + 4) \ growRegion V P_star d s).image siteToPoint := by
      intro p hp
      have ⟨hp4, hp0⟩ := mem_sdiff.mp hp
      rcases mem_image.mp hp4 with ⟨x, hx4, rfl⟩
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx4, fun hx0 => hp0 (mem_image_of_mem _ hx0)⟩)
    calc (Vs4 \ Vs).card ≤ ((growRegion V P_star d (s + 4) \ growRegion V P_star d s).image siteToPoint).card :=
          card_le_card hsub
      _ ≤ (growRegion V P_star d (s + 4) \ growRegion V P_star d s).card := card_image_le
      _ ≤ 768 * b * d := forward_shell_card_le (by omega) P_star Is hIs_card hS_eq hI_side hI_lt
  -- Note: `gridNNEdges Vs` has each undirected edge oriented in increasing coordinate order,
  -- whereas `matchingEdges` ALSO orients EVERY edge in increasing coordinate order!
  -- Let's verify: in `horizMatching`, `e.1.2 + 1 = e.2.2`; in `vertMatching`, `e.1.1 + 1 = e.2.1`!
  -- So EVERY edge in `gridNNEdges Vs` appears WITH THE EXACT SAME ORIENTATION in `roundEdges`!
  have hE_sub : ∀ p ∈ gridNNEdges Vs, p ∈ roundEdges := by
    intro p hp
    obtain ⟨r, e_phys, hm, hG, hor⟩ := four_layers_cover_V_s hs4 hp
    have hor_same : (siteToPoint e_phys.1, siteToPoint e_phys.2) = p := by
      rcases hor with heq | hrev
      · exact heq
      · -- Impossible! Both `e_phys ∈ matchingEdges` AND `p ∈ gridNNEdges` increase coordinate!
        exfalso
        have hp_inc := (mem_filter.mp hp).2
        have hme_inc : e_phys.1.1.1 + 1 = e_phys.2.1.1 ∧ e_phys.1.2.1 = e_phys.2.2.1 ∨
            e_phys.1.1.1 = e_phys.2.1.1 ∧ e_phys.1.2.1 + 1 = e_phys.2.2.1 := by
          unfold matchingEdges at hm
          split at hm
          · have h := mem_horizMatching.mp hm; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_horizMatching.mp hm; right; exact ⟨congrArg Fin.val h.1, h.2.2⟩
          · have h := mem_vertMatching.mp hm; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
          · have h := mem_vertMatching.mp hm; left; exact ⟨h.2.2, congrArg Fin.val h.1⟩
        have h1 : p.1 = siteToPoint e_phys.2 := congrArg Prod.fst hrev.symm
        have h2 : p.2 = siteToPoint e_phys.1 := congrArg Prod.snd hrev.symm
        rw [h1, h2] at hp_inc
        dsimp only [siteToPoint] at hp_inc
        rcases hp_inc with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hme_inc with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
    simp only [roundEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
    exact ⟨r, e_phys, hm, by rw [if_pos hG, hor_same]⟩
  -- Bound `(gridNNEdges Vs).card ≤ 2 * V.card ≤ 2 * (120 * d * K)^2`!
  have hE_card : (gridNNEdges Vs).card ≤ 2 * (120 * d * K_of_d d) ^ 2 := by
    have hsum_deg : 2 * (gridNNEdges Vs).card ≤ ∑ x ∈ Vs, (incident (gridNNEdges Vs) x).card := by
      have h1 : ∀ p ∈ gridNNEdges Vs,
          (Vs.filter fun x => p ∈ incident (gridNNEdges Vs) x).card = 2 := by
        intro p hp
        have hpair : Vs.filter (fun x => p ∈ incident (gridNNEdges Vs) x) = {p.1, p.2} := by
          ext x; simp only [mem_filter, incident, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, _, h | h⟩; exact Or.inl h.symm; exact Or.inr h.symm
          · rintro (rfl | rfl)
            · exact ⟨gridNNEdges_mem_left hp, hp, Or.inl rfl⟩
            · exact ⟨gridNNEdges_mem_right hp, hp, Or.inr rfl⟩
        rw [hpair, card_pair (gridNNEdges_proper hp)]
      have hdouble : (∑ p ∈ gridNNEdges Vs, (Vs.filter fun x => p ∈ incident (gridNNEdges Vs) x).card) =
          ∑ x ∈ Vs, (incident (gridNNEdges Vs) x).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro x _
        rw [← Finset.sum_filter]
        have hf : (gridNNEdges Vs).filter (fun p => p ∈ incident (gridNNEdges Vs) x) =
            incident (gridNNEdges Vs) x := by
          ext p; simp [incident]
        rw [hf, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← hdouble, sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
    have hdeg_sum : ∑ x ∈ Vs, (incident (gridNNEdges Vs) x).card ≤ 4 * Vs.card := by
      calc _ ≤ ∑ _x ∈ Vs, 4 := sum_le_sum fun x _ => gridNNEdges_degree_le_four Vs x
        _ = 4 * Vs.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hVs_le : Vs.card ≤ V.card :=
      card_image_le.trans (card_le_card (filter_subset _ _))
    dsimp only [V] at hVs_le
    omega
  let eFun : ℕ → Edge := fun t =>
    if h : t < roundEdges.length then roundEdges.get ⟨t, h⟩ else ((0, 0), (0, 0))
  let R : StrictRound Vs := {
    xs := (Vs4 \ Vs).toList
    E := gridNNEdges Vs
    roots := roots
    g := roundEdges.length
    e := eFun
    span := hspan
    fresh := fun p hp => by
      have h1 := gridNNEdges_mem_left hp
      have h2 := gridNNEdges_mem_right hp
      simp only [Finset.mem_toList, mem_sdiff]
      exact ⟨fun h => h.2 h1, fun h => h.2 h2⟩
    cover := fun p hp => by
      obtain ⟨idx, hidx⟩ := List.get_of_mem (hE_sub p hp)
      exact ⟨idx.1, idx.2, by dsimp only [eFun]; rw [dif_pos idx.2]; exact hidx⟩
    degree := gridNNEdges_degree_le_four Vs
  }
  refine ⟨R, rfl, rfl, fun t => by dsimp only [R, eFun]; rw [dif_pos t.2], ?_⟩
  unfold strictRoundCost forwardRoundB
  dsimp only [R]
  rw [Finset.length_toList]
  have hlog43 : (0 : ℝ) < log (4 / 3) := log_pos (by norm_num)
  have hlogd : (0 : ℝ) < log (d : ℝ) := log_pos (by exact_mod_cast (show 1 < d by omega))
  have h54 : (0 : ℝ) < log (5 / 4) := log_pos (by norm_num)
  have halpha : 0 < forwardAlpha d := by unfold forwardAlpha; positivity
  have hxsR : ((Vs4 \ Vs).card : ℝ) ≤ (768 * b * d : ℝ) := by exact_mod_cast hshell_card
  have hrootsR : (roots.card : ℝ) ≤ (1 + 192 * b * d : ℝ) := by exact_mod_cast hroots_card
  have hER : ((gridNNEdges Vs).card : ℝ) ≤ 2 * ((120 * d * K_of_d d : ℝ) ^ 2) := by
    exact_mod_cast hE_card
  have hterm1 : ((Vs4 \ Vs).card : ℝ) * log (4 / 3) ≤ (768 * b * d : ℝ) * log (4 / 3) :=
    mul_le_mul_of_nonneg_right hxsR hlog43.le
  have hterm2 :
      forwardAlpha d * ((roots.card : ℝ) + ((gridNNEdges Vs).card : ℝ) * exp (-(forwardT d))) ≤
      forwardAlpha d * ((1 + 192 * b * d : ℝ) + 2 * ((120 * d * K_of_d d : ℝ) ^ 2) * exp (-(forwardT d))) := by
    apply mul_le_mul_of_nonneg_left _ halpha.le
    exact add_le_add hrootsR (mul_le_mul_of_nonneg_right hER (exp_pos _).le)
  linarith

/-! ## 5. Backward Inner Rectangle `V_circ` & Concrete Black/White `StrictBoxes` (SM Sec. II.D) -/

/-- Inner rectangle `V_circ` formed by removing a strip of `2 * d` sites from each artificial side
of `boxSites L x0 x1 y0 y1`, while keeping outer physical boundaries intact (SM line 255)! -/
def innerX0 (x0 d : ℕ) : ℕ := if 0 < x0 then x0 + 2 * d else 0
def innerX1 (L x1 d : ℕ) : ℕ := if x1 + 1 < L then x1 - 2 * d else x1
def innerY0 (y0 d : ℕ) : ℕ := if 0 < y0 then y0 + 2 * d else 0
def innerY1 (L y1 d : ℕ) : ℕ := if y1 + 1 < L then y1 - 2 * d else y1

def innerRect (L x0 x1 y0 y1 d : ℕ) : Finset (Site L) :=
  boxSites L (innerX0 x0 d) (innerX1 L x1 d) (innerY0 y0 d) (innerY1 L y1 d)

/-- Both sides of `innerRect` have length `≥ 16 * d`, and `innerRect ⊆ V`! -/
theorem innerRect_props {L x0 x1 y0 y1 d : ℕ} (hd : 1 ≤ d)
    (hx_len : 20 * d ≤ x1 - x0 + 1) (hy_len : 20 * d ≤ y1 - y0 + 1)
    (hxL : x1 < L) (hyL : y1 < L) :
    innerX0 x0 d ≤ innerX1 L x1 d ∧ innerY0 y0 d ≤ innerY1 L y1 d ∧
    innerX1 L x1 d < L ∧ innerY1 L y1 d < L ∧
    16 * d ≤ innerX1 L x1 d - innerX0 x0 d + 1 ∧
    16 * d ≤ innerY1 L y1 d - innerY0 y0 d + 1 ∧
    innerRect L x0 x1 y0 y1 d ⊆ boxSites L x0 x1 y0 y1 := by
  unfold innerX0 innerX1 innerY0 innerY1 innerRect
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega, fun x hx => ?_⟩
  simp only [boxSites, mem_filter, mem_univ, true_and] at hx ⊢
  unfold innerX0 innerX1 innerY0 innerY1 at hx
  split_ifs at hx <;> omega

/-- Every site in `innerRect` has distance `≥ 2 * d > d` from `artSides V` (hence from `Pstar`)!
Therefore EVERY internal edge of `innerRect` lies in `G` at EVERY layer `0 .. d - 1`! -/
theorem innerRect_farFrom_artSides {L x0 x1 y0 y1 d : ℕ} (hd : 1 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hx_len : 20 * d ≤ x1 - x0 + 1) (hy_len : 20 * d ≤ y1 - y0 + 1)
    {x : Site L} (hxI : x ∈ innerRect L x0 x1 y0 y1 d) :
    farFrom (artSides (boxSites L x0 x1 y0 y1)) d x := by
  intro p hp
  have hp' := (artSides_boxSites_iff hx hy hxL hyL p).mp hp
  have hx' := (mem_filter.mp hxI).2
  rw [gridDist_eq_natDist]; unfold natDist
  unfold innerX0 innerX1 innerY0 innerY1 at hx'
  rcases hp'.2 with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨h0, he⟩ | ⟨h1, he⟩
  · rw [if_pos h0] at hx'; rw [he]; omega
  · rw [if_pos h1] at hx'; rw [he]; omega
  · rw [if_pos h0] at hx'; rw [he]; omega
  · rw [if_pos h1] at hx'; rw [he]; omega

theorem innerRect_edges_in_G {L x0 x1 y0 y1 d t : ℕ} (hd : 1 ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hxL : x1 < L) (hyL : y1 < L)
    (hx_len : 20 * d ≤ x1 - x0 + 1) (hy_len : 20 * d ≤ y1 - y0 + 1)
    (A_star : Finset (Site L)) {e : Site L × Site L}
    (he1 : e.1 ∈ innerRect L x0 x1 y0 y1 d) (he2 : e.2 ∈ innerRect L x0 x1 y0 y1 d) :
    inTerminalG (boxSites L x0 x1 y0 y1) (Pstar (boxSites L x0 x1 y0 y1) A_star d) d t e := by
  have hsub := (innerRect_props hd hx_len hy_len hxL hyL).2.2.2.2.2.2
  have hP_sub : Pstar (boxSites L x0 x1 y0 y1) A_star d ⊆ artSides (boxSites L x0 x1 y0 y1) :=
    filter_subset _ _
  have hf1 := innerRect_farFrom_artSides hd hx hy hxL hyL hx_len hy_len he1
  have hf2 := innerRect_farFrom_artSides hd hx hy hxL hyL hx_len hy_len he2
  exact ⟨hsub he1, hsub he2,
    fun p hp => lt_of_le_of_lt (Nat.sub_le d _) (hf1 p (hP_sub hp)),
    fun p hp => lt_of_le_of_lt (Nat.sub_le d _) (hf2 p (hP_sub hp))⟩

/-- Radius-`d` `ℓ_∞`-box centered at `w : Point`, clipped to `[ix0, ix1] × [iy0, iy1]`. -/
def clippedWitnessBox (ix0 ix1 iy0 iy1 d : ℕ) (w : Point) : Labels :=
  Icc (max ix0 (w.1 - d)) (min ix1 (w.1 + d)) ×ˢ Icc (max iy0 (w.2 - d)) (min iy1 (w.2 + d))

theorem clippedWitnessBox_props {ix0 ix1 iy0 iy1 d : ℕ}
    (hx_len : 2 * d + 1 ≤ ix1 - ix0 + 1) (hy_len : 2 * d + 1 ≤ iy1 - iy0 + 1)
    {w : Point} (hw : w ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1) :
    let B := clippedWitnessBox ix0 ix1 iy0 iy1 d w
    w ∈ B ∧
    B ⊆ Icc ix0 ix1 ×ˢ Icc iy0 iy1 ∧
    island strictSide B ∧
    ∀ b : Bool, d < (B.image (coord b)).card := by
  intro B
  have ⟨hw1, hw2⟩ := mem_product.mp hw
  have hw1' := mem_Icc.mp hw1; have hw2' := mem_Icc.mp hw2
  have ha1 : max ix0 (w.1 - d) ≤ min ix1 (w.1 + d) := by omega
  have ha2 : max iy0 (w.2 - d) ≤ min iy1 (w.2 + d) := by omega
  refine ⟨?_, ?_, box_island_strictSide ha1 ha2, ?_⟩
  · exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro p hp
    have ⟨hp1, hp2⟩ := mem_product.mp hp
    have hp1' := mem_Icc.mp hp1; have hp2' := mem_Icc.mp hp2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro b
    cases b
    · -- `coord false = Prod.snd`
      have hsub : Icc (max iy0 (w.2 - d)) (min iy1 (w.2 + d)) ⊆ B.image (coord false) := fun y hy =>
        mem_image.mpr ⟨(w.1, y), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hy⟩, rfl⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    · -- `coord true = Prod.fst`
      have hsub : Icc (max ix0 (w.1 - d)) (min ix1 (w.1 + d)) ⊆ B.image (coord true) := fun x hx =>
        mem_image.mpr ⟨(x, w.2), mem_product.mpr ⟨hx, mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega

private lemma nat_tri_3d {p w x d : ℕ} (h1 : p ≤ w + d) (h2 : w - d ≤ p)
    (h3 : (x - w) + (w - x) ≤ 2 * d) : p ≤ x + 3 * d ∧ x ≤ p + 3 * d := by omega

private lemma sep_disj_aux {p x1 x2 b1 a2 d : ℕ}
    (hp1 : p ≤ x1 + 3 * d) (hx1 : x1 ≤ b1 - 1) (hp2 : x2 ≤ p + 3 * d) (hx2 : a2 ≤ x2)
    (hgap : b1 + 40 * d ≤ a2) (hd : 1 ≤ d) : False := by omega

/-- **Concrete Type 1 (Black) Witness Boxes `StrictBoxes V_circ S_t d k True` (SM line 259, 262):**
Given a cell rectangle `V_cells = Icc r0 r1 ×ˢ Icc c0 c1`, occupied cells `A_cells ⊆ V_cells`
with `k = A_cells.card`, `b = (A_cells ∩ artificialCells M V_cells).card`, `2 * b ≤ k`,
and a swap coloring `S_t : Labels` such that every non-artificial occupied cell `u ∈ A_cells \ artificialCells`
has a black site `w_u ∈ S_t` within physical `gridDist ≤ 2 * d` of `cellSites L d u`:
taking the largest mod-3 residue class of `u` yields `StrictBoxes V_circ S_t d k True`! -/
theorem black_witness_boxes {L d r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (A_cells : Finset Point) (hA_sub : A_cells ⊆ Icc r0 r1 ×ˢ Icc c0 c1)
    (hb_half : 2 * (A_cells ∩ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1)).card ≤
      A_cells.card)
    (S_t : Labels)
    (hwit : ∀ u ∈ A_cells \ artificialCells (N_of_Ld L d * K_of_d d) (Icc r0 r1 ×ˢ Icc c0 c1),
      ∃ x ∈ cellSites L d u, ∃ w : Site L, siteToPoint w ∈ S_t ∧ gridDist x w ≤ 2 * d) :
    let M := N_of_Ld L d * K_of_d d
    let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
    let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
    let V_circ := (innerRect L x0 x1 y0 y1 d).image siteToPoint
    Nonempty (StrictBoxes V_circ S_t d A_cells.card True) := by
  set M := N_of_Ld L d * K_of_d d
  set x0 := axisStart L M r0
  set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0
  set y1 := axisStart L M (c1 + 1) - 1
  set ix0 := innerX0 x0 d
  set ix1 := innerX1 L x1 d
  set iy0 := innerY0 y0 d
  set iy1 := innerY1 L y1 d
  have hK : 1 ≤ K_of_d d := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hx_len : 20 * d ≤ x1 - x0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x0, x1]; omega
  have hy_len : 20 * d ≤ y1 - y0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hir := innerRect_props hd hx_len hy_len hxL hyL
  have hix_len : 2 * d + 1 ≤ ix1 - ix0 + 1 := by omega
  have hiy_len : 2 * d + 1 ≤ iy1 - iy0 + 1 := by omega
  have hVc_eq : (innerRect L x0 x1 y0 y1 d).image siteToPoint = Icc ix0 ix1 ×ˢ Icc iy0 iy1 :=
    boxSites_image_eq hir.2.2.1 hir.2.2.2.1
  -- Non-artificial occupied cells `Int_occ := A_cells \ artificialCells`:
  let Int_occ := A_cells \ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)
  have hInt_card : A_cells.card ≤ 2 * Int_occ.card := by
    have hsplit : Int_occ.card + (A_cells ∩ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1)).card = A_cells.card :=
      card_sdiff_add_card_inter _ _
    omega
  -- Choose a 3-separated subset `T ⊆ Int_occ` with `Int_occ.card ≤ 9 * T.card` via `FinalLayer.choose_residue`!
  obtain ⟨T, hT_sub, hT_sep, hT_card⟩ := choose_residue Int_occ 3 (by norm_num)
  -- For each `u ∈ T`, pick its black witness `w(u) : Point` (from `hwit`)!
  let pickW (u : Point) : Point :=
    if hu : u ∈ Int_occ then siteToPoint (hwit u hu).choose_spec.2.choose else (0, 0)
  have hpickW_spec : ∀ (u : Point) (hu : u ∈ Int_occ), ∃ x ∈ cellSites L d u,
      pickW u ∈ S_t ∧ gridDist x (hwit u hu).choose_spec.2.choose ≤ 2 * d ∧
      pickW u = siteToPoint (hwit u hu).choose_spec.2.choose := fun u hu => by
    refine ⟨(hwit u hu).choose, (hwit u hu).choose_spec.1, ?_, (hwit u hu).choose_spec.2.choose_spec.2, ?_⟩
    · simp only [pickW, hu, ↓reduceDIte]; exact (hwit u hu).choose_spec.2.choose_spec.1
    · simp only [pickW, hu, ↓reduceDIte]
  -- Every non-artificial cell `u ∈ Int_occ` has `u.1 > r0` (whenever `0 < x0`), etc., so its sites are at
  -- distance `≥ 20 * d` from every artificial side of `V`, hence `pickW u ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1`!
  have hpickW_in_Vc : ∀ u ∈ Int_occ, pickW u ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1 := by
    intro u hu
    have hu_in_A : u ∈ A_cells := (mem_sdiff.mp hu).1
    have hu_not_art : u ∉ artificialCells M (Icc r0 r1 ×ˢ Icc c0 c1) := (mem_sdiff.mp hu).2
    have hu_rect := mem_product.mp (hA_sub hu_in_A)
    have hu1 := mem_Icc.mp hu_rect.1; have hu2 := mem_Icc.mp hu_rect.2
    obtain ⟨x, hx_cell, _, hdist_xw, hpw_eq⟩ := hpickW_spec u hu
    set w := (hwit u hu).choose_spec.2.choose
    rw [cellSites_eq_boxSites hd hN u] at hx_cell
    have hx' := (mem_filter.mp hx_cell).2
    rw [gridDist_eq_natDist] at hdist_xw; unfold natDist at hdist_xw
    have hpw1 : (pickW u).1 = w.1.1 := congrArg Prod.fst hpw_eq
    have hpw2 : (pickW u).2 = w.2.1 := congrArg Prod.snd hpw_eq
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · -- `ix0 ≤ (pickW u).1`
      dsimp only [ix0, innerX0]
      split_ifs with h0
      · have hr0_pos : 0 < r0 := Classical.byContradiction fun h => by
          have hr0 : r0 = 0 := by omega
          have hx0_zero : x0 = 0 := by dsimp only [x0]; rw [hr0, axisStart_zero]
          omega
        have hu_gt : r0 < u.1 := Classical.byContradiction fun hle => by
          have heq : u.1 = r0 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (r0 - 1, u.2),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, by simp [mem_product, mem_Icc]; omega⟩, ?_⟩
          rw [strictSide_iff]; left; exact ⟨Or.inr (by omega), rfl⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ u.1 by omega)
        have h1 : 1 * (L / M) ≤ (u.1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [x0, M] at hx' hgap h1 hwb ⊢; omega
      · omega
    · -- `(pickW u).1 ≤ ix1`
      dsimp only [ix1, innerX1]
      split_ifs with h1
      · have hr1_lt : r1 + 1 < M := Classical.byContradiction fun hge => by
          have hr1 : r1 + 1 = M := by omega
          have hL : axisStart L M (r1 + 1) = L := by rw [hr1, axisStart_end hM]
          dsimp only [x1] at h1; omega
        have hu_lt : u.1 < r1 := Classical.byContradiction fun hge => by
          have heq : u.1 = r1 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (r1 + 1, u.2),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨hr1_lt, by omega⟩, by simp [mem_product, mem_Icc]⟩, ?_⟩
          rw [strictSide_iff]; left; exact ⟨Or.inl (by omega), rfl⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
        have h1' : 1 * (L / M) ≤ (r1 + 1 - (u.1 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hpos : 1 ≤ axisStart L M (u.1 + 1) := by rw [axisStart_step]; omega
        dsimp only [x1, M] at hx' hgap h1' hpos hwb ⊢; omega
      · have hw_lt : w.1.1 < L := w.1.2
        dsimp only [x1] at h1 ⊢; omega
    · -- `iy0 ≤ (pickW u).2`
      dsimp only [iy0, innerY0]
      split_ifs with h0
      · have hc0_pos : 0 < c0 := Classical.byContradiction fun h => by
          have hc0 : c0 = 0 := by omega
          have hy0_zero : y0 = 0 := by dsimp only [y0]; rw [hc0, axisStart_zero]
          omega
        have hu_gt : c0 < u.2 := Classical.byContradiction fun hle => by
          have heq : u.2 = c0 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (u.1, c0 - 1),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, by omega⟩, by simp [mem_product, mem_Icc]; omega⟩, ?_⟩
          rw [strictSide_iff]; right; exact ⟨rfl, Or.inr (by omega)⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ u.2 by omega)
        have h1 : 1 * (L / M) ≤ (u.2 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [y0, M] at hx' hgap h1 hwb ⊢; omega
      · omega
    · -- `(pickW u).2 ≤ iy1`
      dsimp only [iy1, innerY1]
      split_ifs with h1
      · have hc1_lt : c1 + 1 < M := Classical.byContradiction fun hge => by
          have hc1 : c1 + 1 = M := by omega
          have hL : axisStart L M (c1 + 1) = L := by rw [hc1, axisStart_end hM]
          dsimp only [y1] at h1; omega
        have hu_lt : u.2 < c1 := Classical.byContradiction fun hge => by
          have heq : u.2 = c1 := by omega
          apply hu_not_art
          refine mem_filter.mpr ⟨hA_sub hu_in_A, (u.1, c1 + 1),
            mem_sdiff.mpr ⟨grid_mem.mpr ⟨by omega, hc1_lt⟩, by simp [mem_product, mem_Icc]⟩, ?_⟩
          rw [strictSide_iff]; right; exact ⟨rfl, Or.inl (by omega)⟩
        have hgap := axisStart_gap_ge (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
        have h1' : 1 * (L / M) ≤ (c1 + 1 - (u.2 + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
        have hpos : 1 ≤ axisStart L M (u.2 + 1) := by rw [axisStart_step]; omega
        dsimp only [y1, M] at hx' hgap h1' hpos hwb ⊢; omega
      · have hw_lt : w.2.1 < L := w.2.2
        dsimp only [y1] at h1 ⊢; omega
  -- Pairwise disjointness of `clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u)` for distinct `u₁, u₂ ∈ T`!
  have hboxes_disj : ∀ u₁ ∈ T, ∀ u₂ ∈ T, u₁ ≠ u₂ →
      ∀ p, p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u₁) →
           p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u₂) → False := by
    intro u₁ hu₁ u₂ hu₂ hne p hp₁ hp₂
    have hsep := hT_sep u₁ hu₁ u₂ hu₂ hne
    obtain ⟨x₁, hx₁c, _, hd₁, hpw₁⟩ := hpickW_spec u₁ (hT_sub hu₁)
    obtain ⟨x₂, hx₂c, _, hd₂, hpw₂⟩ := hpickW_spec u₂ (hT_sub hu₂)
    rw [cellSites_eq_boxSites hd hN u₁] at hx₁c
    rw [cellSites_eq_boxSites hd hN u₂] at hx₂c
    have hx₁' := (mem_filter.mp hx₁c).2
    have hx₂' := (mem_filter.mp hx₂c).2
    rw [gridDist_eq_natDist] at hd₁ hd₂; unfold natDist at hd₁ hd₂
    have hp₁' := mem_product.mp hp₁; have hp₂' := mem_product.mp hp₂
    have hp1a := mem_Icc.mp hp₁'.1; have hp1b := mem_Icc.mp hp₁'.2
    have hp2a := mem_Icc.mp hp₂'.1; have hp2b := mem_Icc.mp hp₂'.2
    have hpw1a : (pickW u₁).1 = (hwit u₁ (hT_sub hu₁)).choose_spec.2.choose.1.1 := congrArg Prod.fst hpw₁
    have hpw1b : (pickW u₁).2 = (hwit u₁ (hT_sub hu₁)).choose_spec.2.choose.2.1 := congrArg Prod.snd hpw₁
    have hpw2a : (pickW u₂).1 = (hwit u₂ (hT_sub hu₂)).choose_spec.2.choose.1.1 := congrArg Prod.fst hpw₂
    have hpw2b : (pickW u₂).2 = (hwit u₂ (hT_sub hu₂)).choose_spec.2.choose.2.1 := congrArg Prod.snd hpw₂
    have h1x := nat_tri_3d (le_trans hp1a.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp1a.1)
      (by rw [hpw1a]; exact le_trans (Nat.le_add_right _ _) hd₁)
    have h1y := nat_tri_3d (le_trans hp1b.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp1b.1)
      (by rw [hpw1b]; exact le_trans (Nat.le_add_left _ _) hd₁)
    have h2x := nat_tri_3d (le_trans hp2a.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp2a.1)
      (by rw [hpw2a]; exact le_trans (Nat.le_add_right _ _) hd₂)
    have h2y := nat_tri_3d (le_trans hp2b.2 (min_le_right _ _)) (le_trans (le_max_right _ _) hp2b.1)
      (by rw [hpw2b]; exact le_trans (Nat.le_add_left _ _) hd₂)
    have hgap3 : ∀ a b : ℕ, a + 3 ≤ b → axisStart L M (a + 1) + 40 * d ≤ axisStart L M b := by
      intro a b hab
      have hg := axisStart_gap_ge (L := L) (M := M) (show a + 1 ≤ b by omega)
      have hm : 2 * (L / M) ≤ (b - (a + 1)) * (L / M) := Nat.mul_le_mul_right _ (by omega)
      have hmo := axisStart_mono (L := L) (M := M) (show a + 1 ≤ b by omega)
      omega
    dsimp only [M] at hgap3
    rcases hsep with h | h | h | h
    · exact sep_disj_aux h1x.1 hx₁'.2.1 h2x.2 hx₂'.1 (hgap3 u₁.1 u₂.1 h) hd
    · exact sep_disj_aux h2x.1 hx₂'.2.1 h1x.2 hx₁'.1 (hgap3 u₂.1 u₁.1 h) hd
    · exact sep_disj_aux h1y.1 hx₁'.2.2.2 h2y.2 hx₂'.2.2.1 (hgap3 u₁.2 u₂.2 h) hd
    · exact sep_disj_aux h2y.1 hx₂'.2.2.2 h1y.2 hx₁'.2.2.1 (hgap3 u₂.2 u₁.2 h) hd
  have hpickW_inj : Set.InjOn pickW (↑T : Set Point) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact Classical.byContradiction fun hne => by
      have h1 := (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u₁ (hT_sub hu₁))).1
      have h2 : pickW u₁ ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (pickW u₂) := by
        rw [heq]; exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u₂ (hT_sub hu₂))).1
      exact hboxes_disj u₁ hu₁ u₂ hu₂ hne (pickW u₁) h1 h2
  -- Assemble `StrictBoxes` with `indices = T.image pickW`!
  refine ⟨{
    indices := T.image pickW
    box := clippedWitnessBox ix0 ix1 iy0 iy1 d
    count := by
      rw [card_image_of_injOn hpickW_inj]
      have : 3 ^ 2 = 9 := by norm_num
      rw [this] at hT_card
      omega
    inside := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      rw [hVc_eq]
      exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).2.1
    shape := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).2.2.1
    size := fun i hi b => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).2.2.2 b
    apart := fun i hi j hj p hpi hpj => by
      rcases mem_image.mp hi with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp hj with ⟨u₂, hu₂, rfl⟩
      exact Classical.byContradiction fun hne =>
        hboxes_disj u₁ hu₁ u₂ hu₂ (fun he => hne (congrArg pickW he)) p hpi hpj
    witness := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact ⟨(clippedWitnessBox_props hix_len hiy_len (hpickW_in_Vc u (hT_sub hu))).1,
        iff_of_true (hpickW_spec u (hT_sub hu)).choose_spec.2.1 trivial⟩
  }⟩

/-- Center physical coordinate of a coarse cell `u`! -/
def cellCenter (L d : ℕ) (u : Point) : Point :=
  let M := N_of_Ld L d * K_of_d d
  ((axisStart L M u.1 + axisStart L M (u.1 + 1)) / 2,
   (axisStart L M u.2 + axisStart L M (u.2 + 1)) / 2)

/-- The center `cellCenter L d u` of any empty cell `u ∈ V_cells \ A_cells` has physical
distance `≥ 10 * d > d` from EVERY site outside `cellSites L d u` (in particular from `A_star`)! -/
theorem cellCenter_dist_gt_d {L d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {u : Point} {x : Site L} (hx_not : cellOf L d x ≠ u) :
    d < natDist (cellCenter L d u).1 x.1.1 + natDist (cellCenter L d u).2 x.2.1 := by
  set M := N_of_Ld L d * K_of_d d
  have hK : 1 ≤ K_of_d d := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hq : 0 < L / M := by omega
  have hspec1 := axisIndex_spec hM hq x.1.2
  have hspec2 := axisIndex_spec hM hq x.2.2
  have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
  have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
  have hor : (cellOf L d x).1 ≠ u.1 ∨ (cellOf L d x).2 ≠ u.2 :=
    Classical.byContradiction fun h => by
      push_neg at h; exact hx_not (Prod.ext h.1 h.2)
  unfold cellCenter natDist; dsimp only
  dsimp only [M] at hspec1 hspec2 hstep1 hstep2 hwb
  rcases hor with h1 | h2
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hm := axisStart_mono (L := L) (M := M) (show (cellOf L d x).1 + 1 ≤ u.1 by omega)
      change axisStart L (N_of_Ld L d * K_of_d d) (axisIndex L (N_of_Ld L d * K_of_d d) x.1.1 + 1) ≤
        axisStart L (N_of_Ld L d * K_of_d d) u.1 at hm
      split_ifs at hstep1 <;> omega
    · have hm := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ (cellOf L d x).1 by omega)
      change axisStart L (N_of_Ld L d * K_of_d d) (u.1 + 1) ≤
        axisStart L (N_of_Ld L d * K_of_d d) (axisIndex L (N_of_Ld L d * K_of_d d) x.1.1) at hm
      split_ifs at hstep1 <;> omega
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hm := axisStart_mono (L := L) (M := M) (show (cellOf L d x).2 + 1 ≤ u.2 by omega)
      change axisStart L (N_of_Ld L d * K_of_d d) (axisIndex L (N_of_Ld L d * K_of_d d) x.2.1 + 1) ≤
        axisStart L (N_of_Ld L d * K_of_d d) u.2 at hm
      split_ifs at hstep2 <;> omega
    · have hm := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ (cellOf L d x).2 by omega)
      change axisStart L (N_of_Ld L d * K_of_d d) (u.2 + 1) ≤
        axisStart L (N_of_Ld L d * K_of_d d) (axisIndex L (N_of_Ld L d * K_of_d d) x.2.1) at hm
      split_ifs at hstep2 <;> omega

/-- **Concrete Type 2 (White) Witness Boxes `StrictBoxes V_circ S_t d k False` (SM line 260, 262):**
Given `V_cells = Icc r0 r1 ×ˢ Icc c0 c1`, `A_cells ⊆ V_cells` with at least `k / 2` empty cells
(`A_cells.card ≤ 2 * (V_cells \ A_cells).card`), and a swap coloring `S_t : Labels` such that
every empty cell center `cellCenter L d u` is NOT in `S_t`:
the radius-`d` boxes around the empty cell centers lie strictly inside their own cells AND inside
`V_circ`, hence are automatically pairwise disjoint and yield `StrictBoxes V_circ S_t d k False`! -/
theorem white_witness_boxes {L d r0 r1 c0 c1 : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hr : r0 ≤ r1) (hc : c0 ≤ c1)
    (hrM : r1 < N_of_Ld L d * K_of_d d) (hcM : c1 < N_of_Ld L d * K_of_d d)
    (A_cells : Finset Point)
    (hempty : A_cells.card ≤ 2 * ((Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells).card)
    (S_t : Labels)
    (hwhite : ∀ u ∈ (Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells, cellCenter L d u ∉ S_t) :
    let M := N_of_Ld L d * K_of_d d
    let x0 := axisStart L M r0; let x1 := axisStart L M (r1 + 1) - 1
    let y0 := axisStart L M c0; let y1 := axisStart L M (c1 + 1) - 1
    let V_circ := (innerRect L x0 x1 y0 y1 d).image siteToPoint
    Nonempty (StrictBoxes V_circ S_t d A_cells.card False) := by
  set M := N_of_Ld L d * K_of_d d
  set x0 := axisStart L M r0
  set x1 := axisStart L M (r1 + 1) - 1
  set y0 := axisStart L M c0
  set y1 := axisStart L M (c1 + 1) - 1
  set ix0 := innerX0 x0 d
  set ix1 := innerX1 L x1 d
  set iy0 := innerY0 y0 d
  set iy1 := innerY1 L y1 d
  have hK : 1 ≤ K_of_d d := K_of_d_pos hd
  have hM : 0 < M := Nat.mul_pos hN hK
  have hwb : 20 * d ≤ L / M ∧ L / M + 1 ≤ 40 * d := cell_width_bounds hd hN
  have hx_len : 20 * d ≤ x1 - x0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show r0 ≤ r1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (r1 + 1 - r0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x0, x1]; omega
  have hy_len : 20 * d ≤ y1 - y0 + 1 := by
    have hgap := axisStart_gap_ge (L := L) (M := M) (show c0 ≤ c1 + 1 by omega)
    have h1 : 1 * (L / M) ≤ (c1 + 1 - c0) * (L / M) := Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y0, y1]; omega
  have hxL : x1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show r1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (r1 + 1) := by rw [axisStart_step]; omega
    dsimp only [x1]; omega
  have hyL : y1 < L := by
    have hm := (axisStart_mono (L := L) (M := M) (show c1 + 1 ≤ M by omega)).trans_eq (axisStart_end hM)
    have hpos : 1 ≤ axisStart L M (c1 + 1) := by rw [axisStart_step]; omega
    dsimp only [y1]; omega
  have hir := innerRect_props hd hx_len hy_len hxL hyL
  have hix_len : 2 * d + 1 ≤ ix1 - ix0 + 1 := by omega
  have hiy_len : 2 * d + 1 ≤ iy1 - iy0 + 1 := by omega
  have hVc_eq : (innerRect L x0 x1 y0 y1 d).image siteToPoint = Icc ix0 ix1 ×ˢ Icc iy0 iy1 :=
    boxSites_image_eq hir.2.2.1 hir.2.2.2.1
  let Emp := (Icc r0 r1 ×ˢ Icc c0 c1) \ A_cells
  have hbox_in_cell : ∀ u ∈ Emp,
      clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d u) ⊆
      Ico (axisStart L M u.1) (axisStart L M (u.1 + 1)) ×ˢ
      Ico (axisStart L M u.2) (axisStart L M (u.2 + 1)) := by
    intro u hu p hp
    have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
    have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
    have ⟨hp1, hp2⟩ := mem_product.mp hp
    have hp1' := mem_Icc.mp hp1; have hp2' := mem_Icc.mp hp2
    have hp1_lo : (cellCenter L d u).1 - d ≤ p.1 := le_trans (le_max_right _ _) hp1'.1
    have hp1_hi : p.1 ≤ (cellCenter L d u).1 + d := le_trans hp1'.2 (min_le_right _ _)
    have hp2_lo : (cellCenter L d u).2 - d ≤ p.2 := le_trans (le_max_right _ _) hp2'.1
    have hp2_hi : p.2 ≤ (cellCenter L d u).2 + d := le_trans hp2'.2 (min_le_right _ _)
    unfold cellCenter at hp1_lo hp1_hi hp2_lo hp2_hi
    dsimp only at hp1_lo hp1_hi hp2_lo hp2_hi
    dsimp only [M] at hstep1 hstep2 hwb ⊢
    split_ifs at hstep1 hstep2 <;>
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcenter_in_Vc : ∀ u ∈ Emp, cellCenter L d u ∈ Icc ix0 ix1 ×ˢ Icc iy0 iy1 := by
    intro u hu
    have hu_rect := mem_product.mp (mem_sdiff.mp hu).1
    have hu1 := mem_Icc.mp hu_rect.1; have hu2 := mem_Icc.mp hu_rect.2
    have hstep1 := axisStart_step (L := L) (M := M) (j := u.1)
    have hstep2 := axisStart_step (L := L) (M := M) (j := u.2)
    have hm1 := axisStart_mono (L := L) (M := M) hu1.1
    have hm2 := axisStart_mono (L := L) (M := M) (show u.1 + 1 ≤ r1 + 1 by omega)
    have hm3 := axisStart_mono (L := L) (M := M) hu2.1
    have hm4 := axisStart_mono (L := L) (M := M) (show u.2 + 1 ≤ c1 + 1 by omega)
    have hgap1 : 20 * d ≤ axisStart L M (u.1 + 1) - axisStart L M u.1 := by
      split_ifs at hstep1 <;> omega
    have hgap2 : 20 * d ≤ axisStart L M (u.2 + 1) - axisStart L M u.2 := by
      split_ifs at hstep2 <;> omega
    unfold cellCenter ix0 ix1 iy0 iy1 innerX0 innerX1 innerY0 innerY1
    dsimp only [x0, x1, y0, y1]
    dsimp only [M] at hm1 hm2 hm3 hm4 hgap1 hgap2 ⊢
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩,
      mem_Icc.mpr ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩⟩
  have hcell_boxes_disj : ∀ u₁ ∈ Emp, ∀ u₂ ∈ Emp, u₁ ≠ u₂ →
      ∀ p, p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d u₁) →
           p ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d u₂) → False := by
    intro u₁ hu₁ u₂ hu₂ hne p hp₁ hp₂
    have h1 := mem_product.mp (hbox_in_cell u₁ hu₁ hp₁)
    have h2 := mem_product.mp (hbox_in_cell u₂ hu₂ hp₂)
    have h1a := mem_Ico.mp h1.1; have h1b := mem_Ico.mp h1.2
    have h2a := mem_Ico.mp h2.1; have h2b := mem_Ico.mp h2.2
    have hor : u₁.1 ≠ u₂.1 ∨ u₁.2 ≠ u₂.2 :=
      Classical.byContradiction fun h => by
        push_neg at h; exact hne (Prod.ext h.1 h.2)
    rcases hor with h | h
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have := axisStart_mono (L := L) (M := M) (show u₁.1 + 1 ≤ u₂.1 by omega); omega
      · have := axisStart_mono (L := L) (M := M) (show u₂.1 + 1 ≤ u₁.1 by omega); omega
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have := axisStart_mono (L := L) (M := M) (show u₁.2 + 1 ≤ u₂.2 by omega); omega
      · have := axisStart_mono (L := L) (M := M) (show u₂.2 + 1 ≤ u₁.2 by omega); omega
  have hcenter_inj : Set.InjOn (cellCenter L d) (↑Emp : Set Point) := by
    intro u₁ hu₁ u₂ hu₂ heq
    exact Classical.byContradiction fun hne => by
      have h1 := (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u₁ hu₁)).1
      have h2 : cellCenter L d u₁ ∈ clippedWitnessBox ix0 ix1 iy0 iy1 d (cellCenter L d u₂) := by
        rw [heq]; exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u₂ hu₂)).1
      exact hcell_boxes_disj u₁ hu₁ u₂ hu₂ hne _ h1 h2
  refine ⟨{
    indices := Emp.image (cellCenter L d)
    box := clippedWitnessBox ix0 ix1 iy0 iy1 d
    count := by
      rw [card_image_of_injOn hcenter_inj]
      dsimp only [Emp]
      omega
    inside := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      rw [hVc_eq]
      exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).2.1
    shape := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).2.2.1
    size := fun i hi b => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact (clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).2.2.2 b
    apart := fun i hi j hj p hpi hpj => by
      rcases mem_image.mp hi with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp hj with ⟨u₂, hu₂, rfl⟩
      exact Classical.byContradiction fun hne =>
        hcell_boxes_disj u₁ hu₁ u₂ hu₂ (fun he => hne (congrArg (cellCenter L d) he)) p hpi hpj
    witness := fun i hi => by
      rcases mem_image.mp hi with ⟨u, hu, rfl⟩
      exact ⟨(clippedWitnessBox_props hix_len hiy_len (hcenter_in_Vc u hu)).1,
        iff_of_false (hwhite u hu) id⟩
  }⟩

end
end Paper.Seeded.LocalGeometry
