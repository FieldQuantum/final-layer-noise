import Paper.ShellTransferGeometry
import Paper.DepthGeometrySchedule
import Paper.Circuit

/-!
# A physical cell partition aligned at the last matching

Start with intervals of length ell + 1, allocating at most one extra site
to each interval. Move a cut on the last matching axis one step forward
exactly when it would split a gate.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open Finset FinalLayer Paper.Circuit Paper.DepthGeometry
noncomputable section

/-- The ceiling of 2.4d. -/
def ell (d : ℕ) : ℕ := (12*d+4)/5

/-- Number of cells on a block side. -/
def cells (d : ℕ) : ℕ := 140 * ell d

/-- Number of groups and number of blocks on one axis. -/
def groups (L d : ℕ) : ℕ := L / (3*cells d*(ell d+1))
def blocks (L d : ℕ) : ℕ := 3 * groups L d

def groupSide (d : ℕ) : ℕ := 3 * cells d * (ell d+3)

variable {L d M ℓ : ℕ}

theorem ell_bounds (d : ℕ) : 12*d ≤ 5*ell d ∧ 5*ell d < 12*d+5 := by
  unfold ell
  omega

theorem ell_lower (hd : 550 ≤ d) : 1320 ≤ ell d := by have := ell_bounds d; omega

theorem ell_gap (hd : 550 ≤ d) : 2*d < ell d := by have := ell_bounds d; omega

theorem cells_lower (hd : 550 ≤ d) : 12000 < cells d := by
  have := ell_lower hd
  unfold cells
  omega

/-- One extra site per cell suffices in the stated size regime. -/
theorem size_bounds (hd : 550 ≤ d) (hN : 3*(ell d+1) ≤ blocks L d) :
    blocks L d*cells d*(ell d+1) ≤ L ∧
    L - blocks L d*cells d*(ell d+1) ≤ blocks L d*cells d := by
  let m := 3*cells d*(ell d+1)
  have hK := cells_lower hd
  have hm : 0 < m := by unfold m; positivity
  have he : blocks L d*cells d*(ell d+1) = L/m*m := by
    change 3*(L/m)*cells d*(ell d+1) = L/m*(3*cells d*(ell d+1))
    ring
  have hmax : m ≤ blocks L d*cells d := by
    rw [show m = 3*(ell d+1)*cells d by unfold m; ring]
    exact Nat.mul_le_mul_right (cells d) hN
  rw [he]
  have := parent_interval hm L
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Before the last matching is taken into account. -/
def baseCut (L M ℓ j : ℕ) := j*(ℓ+1) + min j (L-M*(ℓ+1))

def adjusted (L M ℓ : ℕ) (m : Fin 4) (b : Bool) (j : ℕ) :=
  let t := baseCut L M ℓ j
  t + if b = !(fixedAxis m) ∧ 0 < j ∧ j < M ∧ t%2 ≠ m.val%2 then 1 else 0

theorem adjusted_range (L M ℓ : ℕ) (m : Fin 4) (b : Bool) (j : ℕ) :
    baseCut L M ℓ j ≤ adjusted L M ℓ m b j ∧
    adjusted L M ℓ m b j ≤ baseCut L M ℓ j + 1 := by
  unfold adjusted
  dsimp only
  split <;> omega

theorem adjusted_width (L M ℓ : ℕ) (m : Fin 4) (b : Bool) (j : ℕ) :
    adjusted L M ℓ m b j + ℓ ≤ adjusted L M ℓ m b (j+1) ∧
      adjusted L M ℓ m b (j+1) ≤ adjusted L M ℓ m b j + ℓ + 3 := by
  have h₁ := adjusted_range L M ℓ m b j
  have h₂ := adjusted_range L M ℓ m b (j+1)
  simp only [baseCut, Nat.add_mul, Nat.one_mul] at h₁ h₂
  omega

theorem adjusted_parity (L ℓ : ℕ) (m : Fin 4) {j : ℕ} (h : 0 < j) (h' : j < M) :
    adjusted L M ℓ m (!(fixedAxis m)) j % 2 = m.val%2 := by
  simp only [adjusted, h, h', true_and]
  split <;> omega

theorem locate_interval {f : ℕ → ℕ} (h₀ : f 0 = 0) {i : ℕ} (hi : i < f M) :
    ∃ j, j < M ∧ f j ≤ i ∧ i < f (j+1) := by
  induction M with
  | zero => omega
  | succ n ih =>
    rcases lt_or_ge i (f n) with h | h
    · obtain ⟨j,hj,hj'⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩
    · exact ⟨n, Nat.lt_succ_self _, h, hi⟩

theorem adjusted_zero (L M ℓ : ℕ) (m : Fin 4) (b : Bool) :
    adjusted L M ℓ m b 0 = 0 := by simp [adjusted, baseCut]

theorem adjusted_end (m : Fin 4) (b : Bool)
    (hL : M*(ℓ+1) ≤ L) (hR : L - M*(ℓ+1) ≤ M) :
    adjusted L M ℓ m b M = L := by
  simp only [adjusted, lt_self_iff_false, false_and, and_false, if_false,
    Nat.add_zero, baseCut, min_eq_right hR]
  omega

/-- The adjusted partition for any choice of the final matching. -/
def buildPartition (m : Fin 4) (hL : M*(ℓ+1) ≤ L) (hR : L - M*(ℓ+1) ≤ M) :
    DepthGeometry.Partition L M ℓ := by
  let cut := adjusted L M ℓ m
  have hs : ∀ b, cut b 0 = 0 := adjusted_zero L M ℓ m
  have hf : ∀ b, cut b M = L := fun b => adjusted_end m b hL hR
  have hh (b : Bool) (i : ℕ) (hi : i < L) : ∃ j, j < M ∧ cut b j ≤ i ∧ i < cut b (j+1) :=
    locate_interval (hs b) (hi.trans_eq (hf b).symm)
  refine ⟨cut, fun b i => if h : i < L then Classical.choose (hh b i h) else 0,
    hs, hf, fun b j _ => adjusted_width L M ℓ m b j, ?_⟩
  intro b i hi
  simp only [dif_pos hi]
  exact Classical.choose_spec (hh b i hi)

theorem cut_mono (P : DepthGeometry.Partition L M ℓ) (b : Bool)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) : P.cut b i ≤ P.cut b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (P.width b j hj).1)

theorem loc_mono (P : DepthGeometry.Partition L M ℓ) (b : Bool)
    {i j : ℕ} (hij : i ≤ j) (hj : j < L) : P.loc b i ≤ P.loc b j := by
  obtain ⟨hi, hi', _⟩ := P.locate b i (hij.trans_lt hj)
  obtain ⟨_, _, hj'⟩ := P.locate b j hj
  by_contra! h
  exact not_lt_of_ge (hi'.trans hij) (hj'.trans_le
    (cut_mono P b (Nat.succ_le_of_lt h) hi.le))

theorem loc_step (P : DepthGeometry.Partition L M ℓ) (b : Bool)
    {i j : ℕ} (hi : i < L) (hj : j < L) (h : i ≤ j+ℓ) : P.loc b i ≤ P.loc b j + 1 := by
  obtain ⟨hiM, hi', _⟩ := P.locate b i hi
  obtain ⟨_, _, hj'⟩ := P.locate b j hj
  by_contra! hlt
  have hgap := (P.width b (P.loc b j + 1) (by omega)).1
  have hle := cut_mono P b (Nat.succ_le_of_lt hlt) hiM.le
  have := hgap.trans (hle.trans hi')
  omega

/-- The interior cut after the first site of a last-layer edge cannot
occur between its endpoints because the cut and that site have equal parity. -/
theorem loc_pair (P : DepthGeometry.Partition L M ℓ) (b : Bool) (parity : ℕ)
    (hc : ∀ j, 0 < j → j < M → P.cut b j % 2 = parity)
    {i j : ℕ} (hi : i < L) (hj : j < L) (hp : i%2 = parity) (he : i+1 = j) :
    P.loc b i = P.loc b j := by
  have hl := loc_mono P b (show i ≤ j by omega) hj
  obtain ⟨_, _, hi'⟩ := P.locate b i hi
  obtain ⟨hjM, hj', _⟩ := P.locate b j hj
  by_contra hne
  have hnext : P.loc b i + 1 ≤ P.loc b j := by omega
  have hu := (cut_mono P b hnext hjM.le).trans hj'
  have hp' := hc (P.loc b i+1) (Nat.succ_pos _) (hnext.trans_lt hjM)
  omega

def point (p : Site L) : Point := (p.1.val, p.2.val)

theorem point_mem (p : Site L) : point p ∈ grid L := grid_mem.mpr ⟨p.1.isLt, p.2.isLt⟩

def siteCell (P : DepthGeometry.Partition L M ℓ) (p : Site L) : Point := P.cell (point p)

theorem siteCell_mem (P : DepthGeometry.Partition L M ℓ) (p : Site L) :
    siteCell P p ∈ grid M := P.cell_mem (point_mem p)

def NoSplit (P : DepthGeometry.Partition L M ℓ) (m : Fin 4) : Prop :=
  ∀ e ∈ matchingEdges L m, siteCell P e.1 = siteCell P e.2

theorem noSplit_of_parity (P : DepthGeometry.Partition L M ℓ) (m : Fin 4)
    (h : ∀ j, 0 < j → j < M → P.cut (!(fixedAxis m)) j % 2 = m.val%2) :
    NoSplit P m := by
  have hh (p : ℕ) (hc : ∀ j, 0 < j → j < M → P.cut false j % 2 = p)
      (e : Site L × Site L) (he : e ∈ horizMatching L p) : siteCell P e.1 = siteCell P e.2 := by
    obtain ⟨hr,hp,hj⟩ := mem_horizMatching.mp he
    exact Prod.ext (congrArg (fun r : Fin L => P.loc true r.val) hr)
      (loc_pair P false p hc e.1.2.isLt e.2.2.isLt hp hj)
  have hv (p : ℕ) (hc : ∀ j, 0 < j → j < M → P.cut true j % 2 = p)
      (e : Site L × Site L) (he : e ∈ vertMatching L p) : siteCell P e.1 = siteCell P e.2 := by
    obtain ⟨hr,hp,hj⟩ := mem_vertMatching.mp he
    exact Prod.ext (loc_pair P true p hc e.1.1.isLt e.2.1.isLt hp hj)
      (congrArg (fun r : Fin L => P.loc false r.val) hr)
  fin_cases m
  · exact hh 0 h
  · exact hh 1 h
  · exact hv 0 h
  · exact hv 1 h

theorem build_aligned (m : Fin 4) (hL : M*(ℓ+1) ≤ L) (hR : L-M*(ℓ+1) ≤ M) :
    NoSplit (buildPartition m hL hR) m :=
  noSplit_of_parity _ m (fun _ h h' => adjusted_parity L ℓ m h h')

/-- There is a partition of the exact prescribed size with no split
final gate. Its construction works for each of the four matchings. -/
theorem partition_exists (hd : 550 ≤ d) (hN : 3*(ell d+1) ≤ blocks L d) (m : Fin 4) :
    ∃ P : DepthGeometry.Partition L (blocks L d*cells d) (ell d), NoSplit P m := by
  obtain ⟨hL,hR⟩ := size_bounds hd hN
  exact ⟨_,build_aligned m hL hR⟩

/-- Edges in the support graph use the maximum physical coordinate distance. -/
def nearSite (d : ℕ) (p q : Site L) : Prop :=
  p.1.val ≤ q.1.val + 2*d ∧ q.1.val ≤ p.1.val + 2*d ∧
    p.2.val ≤ q.2.val + 2*d ∧ q.2.val ≤ p.2.val + 2*d

theorem nearSite_refl (d : ℕ) (p : Site L) : nearSite d p p := by
  unfold nearSite
  omega

theorem far_gridDist {p q : Site L} (h : ¬nearSite d p q) : 2*d < gridDist p q := by
  unfold nearSite at h
  unfold gridDist
  omega

theorem siteCell_touch (P : DepthGeometry.Partition L M ℓ) (hℓ : 2*d < ℓ)
    {p q : Site L} (h : nearSite d p q) : touch (siteCell P p) (siteCell P q) := by
  unfold nearSite at h
  simp only [siteCell, DepthGeometry.Partition.cell, point, touch]
  exact ⟨loc_step P true p.1.isLt q.1.isLt (by omega),
    loc_step P true q.1.isLt p.1.isLt (by omega),
    loc_step P false p.2.isLt q.2.isLt (by omega),
    loc_step P false q.2.isLt p.2.isLt (by omega)⟩

end
end Paper.ShellTransfer
