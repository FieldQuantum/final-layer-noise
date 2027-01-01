import Paper.ArxivBoxSparse

/-!
# A rectangle at a defect

SM, lines 1117–1171. Occupancy of a block is tested on the union. Both
counts on the selected rectangle use just one copy. The sparse bound
uses every radius from ⌈K/2⌉ through ⌊3K/4⌋ and the least minimizer.
Only after summing do we estimate the shell count by the real K/4 − 1.
-/
set_option autoImplicit false
namespace Paper.ArxivRectangle
open scoped Classical
open Finset Real FinalLayer Paper.CoarseGrid
open Paper.ArxivBoundaryMark (defects Mixed Sparse Dense hits)
open Paper.ArxivBox.Sparse (First first_copy Least fraction square shells radii denominator
  in_grid sparse_square square_subset startRadius endRadius)
noncomputable section

variable {n K k b : ℕ} {A B : Labels} {v : Point}

def PairCounts (K k b : ℕ) : Prop :=
  K^2 ≤ 200*k ∧ 100*k ≤ 101*K^2 ∧ b ≤ 6*K

def ShellCounts (K k b : ℕ) : Prop :=
  100*k ≤ 9*K^2 ∧ (b : ℝ) / k ≤ log (9 * (K : ℝ)^2) / (shells K : ℝ)

/-- Forget which construction was used only when proving a common bound. -/
def Regime (K k b : ℕ) : Prop := PairCounts K k b ∨ ShellCounts K k b

/-- The numerical conditions overlap. Keep the actual neighborhood type,
the least occupied center, the priority of the first copy and the least
minimizing radius as part of the selection theorem. -/
structure Branch (n K : ℕ) (A B : Labels) (v : Point)
    (copy : Bool) (V : Labels) (k b : ℕ) : Prop where
  mixed : Mixed n K A B v → PairCounts K k b
  sparse : ¬ Mixed n K A B v → ShellCounts K k b
  blocks : ¬ Mixed n K A B v → ∀ w ∈ grid n, touch v w → Sparse K A B w
  chosen : ¬ Mixed n K A B v → ∃ (u : Point) (j : ℕ),
    First ((A ∪ B) ∩ blockCells K v) u ∧ copy = decide (u ∉ A) ∧
    u ∈ (if copy then B else A) ∧
    Least K (fraction (n*K) (if copy then B else A) u) j ∧ V = square (n*K) u j

theorem Branch.regime {copy : Bool} {V : Labels} (h : Branch n K A B v copy V k b) :
    Regime K k b := by
  by_cases hm : Mixed n K A B v
  · exact Or.inl (h.mixed hm)
  · exact Or.inr (h.sparse hm)

/-- Even if two constructions begin from different existence proofs,
the sparse tie rules force the same copy and clipped rectangle. -/
theorem Branch.unique_sparse {c c' : Bool} {V V' : Labels} {k' b' : ℕ}
    (h : Branch n K A B v c V k b) (h' : Branch n K A B v c' V' k' b')
    (hm : ¬ Mixed n K A B v) : c = c' ∧ V = V' := by
  obtain ⟨u,j,hu,hc,_,hj,rfl⟩ := h.chosen hm
  obtain ⟨u',j',hu',hc',_,hj',rfl⟩ := h'.chosen hm
  obtain rfl := hu.unique hu'
  obtain rfl := hc.trans hc'.symm
  obtain rfl := hj.unique hj'
  exact ⟨rfl,rfl⟩

def ratio_bound (K : ℕ) : ℝ :=
  max (1200 / (K : ℝ)) (log (9 * (K : ℝ)^2) / ((K : ℝ)/4 - 1))

theorem mixed_ratio (hK : 1 ≤ K) (hk : 1 ≤ k) (hlo : K^2 ≤ 200*k) (hb : b ≤ 6*K) :
    (b : ℝ) / k ≤ 1200 / (K : ℝ) := by
  have hk' : (0 : ℝ) < k := by positivity
  have hK' : (0 : ℝ) < K := by positivity
  have hlo' : (K : ℝ)^2 ≤ 200 * (k : ℝ) := by exact_mod_cast hlo
  have hb' : (b : ℝ) ≤ 6 * (K : ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ hk' hK']
  calc
    _ ≤ 6 * (K : ℝ) * K := mul_le_mul_of_nonneg_right hb' hK'.le
    _ = 6 * (K : ℝ)^2 := by ring
    _ ≤ 1200 * (k : ℝ) := by linarith only [hlo']

theorem real_bound (hK : 8 ≤ K) :
    log (9 * (K : ℝ)^2) / (shells K : ℝ) ≤
      log (9 * (K : ℝ)^2) / ((K : ℝ)/4 - 1) := by
  have hk : (8 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : 0 ≤ log (9 * (K : ℝ)^2) := log_nonneg (by nlinarith)
  exact div_le_div_of_nonneg_left hn (denominator hK).1 (denominator hK).2

/-- The mixed-pair estimate with τ = 1/100. -/
theorem PairCounts.weighted {d : ℕ} (h : PairCounts K k b) (hK : 1 ≤ K) (hk : 1 ≤ k)
    (hd : 1 ≤ d) : (b:ℝ)*log d / k ≤ 1200 * log d / K := by
  have hl : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  calc
    _ = (b : ℝ) / k * log d := by ring
    _ ≤ (1200 / (K : ℝ)) * log d :=
      mul_le_mul_of_nonneg_right (mixed_ratio hK hk h.1 h.2.2) hl
    _ = _ := by ring

/-- The clipped-square estimate with the real denominator K/4 − 1. -/
theorem ShellCounts.weighted {d : ℕ} (h : ShellCounts K k b) (hK : 8 ≤ K) (hd : 1 ≤ d) :
    (b:ℝ)*log d / k ≤ log d * log (9 * (K : ℝ)^2) / ((K : ℝ)/4 - 1) := by
  have hl : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  calc
    _ = log d * ((b : ℝ) / k) := by ring
    _ ≤ log d * (log (9 * (K : ℝ)^2) / ((K : ℝ)/4 - 1)) :=
      mul_le_mul_of_nonneg_left (h.2.trans (real_bound hK)) hl
    _ = _ := by ring

theorem Regime.weighted {d : ℕ} (h : Regime K k b) (hK : 8 ≤ K) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (K^2 ≤ 200*k ∧ 100*k ≤ 101*K^2 ∧ (b:ℝ)*log d / k ≤ 1200 * log d / K) ∨
    (100*k ≤ 9*K^2 ∧ (b:ℝ)*log d / k ≤
      log d * log (9 * (K : ℝ)^2) / ((K : ℝ)/4 - 1)) := by
  rcases h with hp | hs
  · exact Or.inl ⟨hp.1,hp.2.1,hp.weighted (by omega) hk hd⟩
  · exact Or.inr ⟨hs.1,hs.weighted hK hd⟩

/-- An upper bound independent of the pattern and the selected copy. -/
theorem ratio (hK : 8 ≤ K) (hk : 1 ≤ k) (h : Regime K k b) :
    (b : ℝ) / k ≤ ratio_bound K := by
  rcases h with ⟨hlo, _, hb⟩ | ⟨_, hr⟩
  · exact (mixed_ratio (by omega) hk hlo hb).trans (le_max_left _ _)
  · exact (hr.trans (real_bound hK)).trans (le_max_right _ _)

/-- The count hypotheses used by CoarseGrid.exists_d0_feasibility. -/
theorem Regime.feasibility (h : Regime K k b) (hK : 8 ≤ K) (hk : 1 ≤ k) :
    (K^2 ≤ 200*k ∧ b ≤ 6*K) ∨
    (1 ≤ k ∧ (b : ℝ) / k ≤ log (9 * (K : ℝ)^2) / ((K / 4 - 1 : ℕ) : ℝ)) := by
  rcases h with ⟨hlo, _, hb⟩ | ⟨_, hr⟩
  · exact Or.inl ⟨hlo, hb⟩
  · have hp : 0 < ((K/4-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K/4-1 by omega)
    have hden : ((K/4-1 : ℕ) : ℝ) ≤ (shells K : ℝ) := by
      have := (radii hK).2.2.2
      exact_mod_cast (show K/4-1 ≤ shells K by omega)
    have h₈ : (8 : ℝ) ≤ K := by exact_mod_cast hK
    exact Or.inr ⟨hk,hr.trans (div_le_div_of_nonneg_left (log_nonneg (by nlinarith)) hp hden)⟩

/-- A mixed neighborhood takes priority even if its center is occupied
and sparse. In the other case, the center itself is a sparse witness. -/
theorem select (hK : 8 ≤ K) (hv : v ∈ defects n K A B) :
    ∃ (r0 r1 c0 c1 : ℕ) (copy : Bool),
      r0 ≤ r1 ∧ c0 ≤ c1 ∧ r1 < n * K ∧ c1 < n * K ∧
      r1 - r0 + 1 ≤ 3 * K ∧ c1 - c0 + 1 ≤ 3 * K ∧
      (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells n K v ∧
      let V := Icc r0 r1 ×ˢ Icc c0 c1
      let S := if copy then B else A
      let k := (S ∩ V).card
      let b := (S ∩ artificialCells (n * K) V).card
      1 ≤ k ∧ k ≤ 2 * (V \ (S ∩ V)).card ∧ Branch n K A B v copy V k b := by
  obtain ⟨hg, hd⟩ := mem_filter.mp hv
  by_cases hm : Mixed n K A B v
  · obtain ⟨r0, r1, c0, c1, copy, hr, hc, hrn, hcn, hrk, hck, hV, hlo, hhi, he, hb⟩ :=
      select_mixed_rect (K := K) (by omega) hg A B hm.1 hm.2
    refine ⟨r0, r1, c0, c1, copy, hr, hc, hrn, hcn, hrk, hck, hV,
      ?_, he, ⟨fun _ => ⟨hlo,hhi,hb⟩,fun h => (h hm).elim,
        fun h => (h hm).elim,fun h => (h hm).elim⟩⟩
    have hpos : 0 < K^2 := by positivity
    omega
  obtain ⟨hs,ho⟩ := hd.resolve_left hm
  have hall : ∀ w ∈ grid n, touch v w → ¬ isDenseCount K ((A ∪ B) ∩ blockCells K w).card :=
    fun w hw ht h => hm ⟨⟨w,hw,ht,h⟩,⟨v,hg,by unfold touch; omega,hs⟩⟩
  obtain ⟨u,c,hmin,hcdef,hsub,hc⟩ := first_copy (card_pos.mp ho)
  have huv := (mem_inter.mp hmin.1).2
  obtain ⟨j,hj,hV,_,hk,hhi,he,hr⟩ := sparse_square hK hg huv hall hsub hc
  have hrad := (mem_Icc.mp hj.1).2.trans_lt (radii hK).2.2.1
  have hgrid := grid_mem.mp (in_grid hg huv)
  refine ⟨u.1-j,min (u.1+j) (n*K-1),u.2-j,min (u.2+j) (n*K-1),c,
    ?_,?_,?_,?_,?_,?_,hV,hk,he,
    ⟨fun h => (hm h).elim,fun _ => ⟨hhi,hr⟩,fun _ => hall,
      fun _ => ⟨u,j,hmin,hcdef,hc,hj,rfl⟩⟩⟩ <;> omega

theorem restrict_inter {T S U V : Labels} (h : T ∩ U = S ∩ U) (hv : V ⊆ U) :
    T ∩ V = S ∩ V := by
  have he := congrArg (fun A : Labels => A ∩ V) h
  simpa only [Finset.inter_assoc, Finset.inter_eq_right.mpr hv] using he

/-- All candidate fractions agree under an extension, including the
ones at radii that do not minimize the fraction. -/
private theorem least_extend {u : Point} {j : ℕ} {S T : Labels}
    (hK : 8 ≤ K) (hv : v ∈ grid n) (hu : u ∈ blockCells K v)
    (he : T ∩ nhbdCells n K v = S ∩ nhbdCells n K v)
    (hj : Least K (fraction (n*K) S u) j) : Least K (fraction (n*K) T u) j := by
  have eq (r : ℕ) (hr : r ∈ Icc (startRadius K) (endRadius K)) :
      fraction (n*K) T u r = fraction (n*K) S u r := by
    have hV := square_subset hv hu ((mem_Icc.mp hr).2.trans_lt (radii hK).2.2.1)
    have ha : artificialCells (n*K) (square (n*K) u r) ⊆ nhbdCells n K v :=
      fun _ hx => hV (mem_filter.mp hx).1
    unfold fraction ArxivBox.Sparse.hits ArxivBox.Sparse.sides
    rw [restrict_inter he ha,restrict_inter he hV]
  refine ⟨hj.1,fun r hr => ?_⟩
  rw [eq j hj.1,eq r hr]
  exact hj.2 r hr

/-- The branch and all tie-breaking witnesses depend only on the local
pattern. In particular a different occupancy outside the neighborhood
cannot change a sparse minimizer into a different one. -/
theorem Branch.extend {A' B' V : Labels} {copy : Bool}
    (h : Branch n K A B v copy V k b) (hK : 8 ≤ K) (hv : v ∈ grid n)
    (ha : A' ∩ nhbdCells n K v = A ∩ nhbdCells n K v)
    (hb : B' ∩ nhbdCells n K v = B ∩ nhbdCells n K v) :
    Branch n K A' B' v copy V k b := by
  have hu : (A' ∪ B') ∩ nhbdCells n K v = (A ∪ B) ∩ nhbdCells n K v := by
    rw [union_inter_distrib_right,ha,hb,union_inter_distrib_right]
  have sub (w : Point) (hw : w ∈ grid n) (ht : touch v w) :
      blockCells K w ⊆ nhbdCells n K v :=
    fun _ hx => mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,ht⟩,hx⟩
  have dense (w : Point) (hw : w ∈ grid n) (ht : touch v w) :
      Dense K A' B' w ↔ Dense K A B w := by
    unfold ArxivBoundaryMark.Dense hits
    rw [restrict_inter hu (sub w hw ht)]
  have mix : Mixed n K A' B' v ↔ Mixed n K A B v := by
    unfold Mixed Sparse
    exact and_congr (exists_congr fun w => and_congr_right fun hw =>
      and_congr_right fun ht => dense w hw ht) (exists_congr fun w => and_congr_right fun hw =>
      and_congr_right fun ht => not_congr (dense w hw ht))
  refine ⟨fun hm => h.mixed (mix.mp hm),fun hm => h.sparse (mt mix.mpr hm),
    fun hm w hw ht => mt (dense w hw ht).mp (h.blocks (mt mix.mpr hm) w hw ht),?_⟩
  intro hm
  obtain ⟨u,j,hmin,hc,hmem,hj,hV⟩ := h.chosen (mt mix.mpr hm)
  have hcentral := sub v hv (by unfold touch; omega)
  have huv := (mem_inter.mp hmin.1).2
  have hin := hcentral huv
  have hcopy : (if copy then B' else A') ∩ nhbdCells n K v =
      (if copy then B else A) ∩ nhbdCells n K v := by cases copy <;> assumption
  have hA : u ∈ A' ↔ u ∈ A := by
    simpa only [mem_inter,and_iff_left hin] using
      (show u ∈ A' ∩ nhbdCells n K v ↔ u ∈ A ∩ nhbdCells n K v by rw [ha])
  refine ⟨u,j,?_,?_,?_,least_extend hK hv huv hcopy hj,hV⟩
  · rwa [restrict_inter hu hcentral]
  · simpa only [hA] using hc
  · have h' : u ∈ (if copy then B' else A') ∩ nhbdCells n K v := by
      rw [hcopy]
      exact mem_inter.mpr ⟨hmem,hin⟩
    exact (mem_inter.mp h').1

/-- The same rectangle and copy work for all extensions of the two bits
per cell in the neighborhood. The witnesses precede the quantifiers over
the extensions. No tie-breaking outside the neighborhood is needed. -/
theorem select_local (hK : 8 ≤ K) (hv : v ∈ defects n K A B) :
    ∃ (r0 r1 c0 c1 : ℕ) (copy : Bool),
      r0 ≤ r1 ∧ c0 ≤ c1 ∧ r1 < n * K ∧ c1 < n * K ∧
      r1 - r0 + 1 ≤ 3 * K ∧ c1 - c0 + 1 ≤ 3 * K ∧
      (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells n K v ∧
      ∀ A' B' : Labels,
        A' ∩ nhbdCells n K v = A ∩ nhbdCells n K v →
        B' ∩ nhbdCells n K v = B ∩ nhbdCells n K v →
        let V := Icc r0 r1 ×ˢ Icc c0 c1
        let S := if copy then B' else A'
        let k := (S ∩ V).card
        let b := (S ∩ artificialCells (n * K) V).card
        1 ≤ k ∧ k ≤ 2 * (V \ (S ∩ V)).card ∧ Branch n K A' B' v copy V k b := by
  obtain ⟨r0, r1, c0, c1, copy, hr, hc, hrn, hcn, hrk, hck, hV, hk, he, hb⟩ := select hK hv
  refine ⟨r0, r1, c0, c1, copy, hr, hc, hrn, hcn, hrk, hck, hV, ?_⟩
  intro A' B' ha hb'
  have hs : (if copy then B' else A') ∩ nhbdCells n K v =
      (if copy then B else A) ∩ nhbdCells n K v := by
    cases copy
    · exact ha
    · exact hb'
  have hside : artificialCells (n * K) (Icc r0 r1 ×ˢ Icc c0 c1) ⊆ nhbdCells n K v :=
    fun _ hx => hV (mem_filter.mp hx).1
  dsimp only
  rw [restrict_inter hs hV, restrict_inter hs hside]
  exact ⟨hk, he, hb.extend hK (mem_filter.mp hv).1 ha hb'⟩

end
end Paper.ArxivRectangle
