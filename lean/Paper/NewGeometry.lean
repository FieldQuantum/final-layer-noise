import Paper.LiteralPeriods

/-!
# One support and one set of shell choices at a given input label

This is the order of quantifiers of arXiv SM 2446–2448 and 2473–2493.
We first use the endpoint test obtained by Pauli transport. All histories
arriving at that label can use the same choices. In particular the parity of
the nearer physical end is decided before we inspect any aligned slice.
-/

set_option autoImplicit false

namespace Paper.NewGeometry

open FinalLayer Finset Paper.DepthGeometry Paper.ShellJoint Paper.ShellCut Paper.DepthProof
open scoped Classical

noncomputable section

variable {L N K ℓ d : ℕ} {P : Partition L (N*K) ℓ} {v : Point} {A : Finset ℕ}
  {Z H : Labels} {ξ : Record} {σ : ℕ → Fin 4}

/-- Representatives are unrestricted off their indicated domains. Descendants
need not be distinct, even for hits selected in different cells. -/
structure Sites where
  support : Labels
  cell : Point → Point
  hit : ℕ → Point
  descendant : Point → Point

def Sites.wall (s : Sites) (P : Partition L (N*K) ℓ) (v : Point) (a : ℕ) : Wall :=
  nearestWall L (normalAxis K v (P.cell (s.hit a))) (s.hit a)

/-- No swap path or time index occurs in this specification. -/
structure Selection (P : Partition L (N*K) ℓ) (σ : ℕ → Fin 4) (d : ℕ)
    (v : Point) (A : Finset ℕ) (Z : Labels) (ξ : Record) (H : Labels) (s : Sites) : Prop where
  accepted : allowed P d v A Z ξ s.support
  cell : ∀ c ∈ innerCells P v s.support ξ.j,
    s.cell c ∈ s.support ∧ P.cell (s.cell c) = c ∧ Interior N K v ξ.j c
  shell : ∀ a ∈ A, s.hit a ∈ s.support ∧
    blockDist K v (P.cell (s.hit a)) = 2*a ∧ Interior N K v ξ.j (P.cell (s.hit a))
  endpoint : ∀ x ∈ s.support, Interior N K v ξ.j (P.cell x) →
    x ∉ idle σ L d (region P v ξ.j) ξ.I (eligible P v Z ξ) ∧
    s.descendant x ∈ H ∧ Reach (fun _ => d/2+1) x (s.descendant x)

/-- A single endpoint passing the relaxed input test supplies every
representative. The stopping test is imposed on their common support. -/
theorem fixed_support (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hσ : Cyclic σ) (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000)
    (hξ : ξ ∈ records P d v A Z)
    (hg : Good d (idle σ L d (region P v ξ.j) ξ.I (eligible P v Z ξ))
      (allowed P d v A Z ξ) H) :
    ∃ s, Selection P σ d v A Z ξ H s := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨hj,_,hI⟩ := record_facts hl hk hv hξ
  obtain ⟨X,hX,hdesc⟩ := hg
  have hgrid : X ⊆ grid L := fun _ hx =>
    region_sub_grid P hl hk hv ξ.j (eligible_sub _ _ _ _ (hX.1 hx))
  have hcell (c) (hc : c ∈ innerCells P v X ξ.j) : ∃ x ∈ X, P.cell x = c := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_sdiff.mp hc).1
    exact ⟨x,(mem_inter.mp hx).1,he⟩
  choose! cell hm he using hcell
  choose! hit hs hb using hX.2.1
  choose! descendant hy hr using hdesc
  refine ⟨⟨X,cell,hit,descendant⟩,hX,?_,?_,?_⟩
  · exact fun c hc => ⟨hm c hc,he c hc,inner_mem P hl hk hv hc⟩
  · intro a ha
    exact ⟨hs a ha,hb a ha,shell_interior hk hv hj (P.cell_mem (hgrid (hs a ha)))
      (mem_Icc.mp (hA ha)).2 (hb a ha)⟩
  · intro x hx hi
    have ht := (P.tile_mem hl (P.cell_mem (hgrid hx))).mpr ⟨hgrid hx,rfl⟩
    have hn := hi.not_idle P hσ hd hℓ hK hv hI (eligible P v Z ξ) ht
    exact ⟨hn,hy x (mem_sdiff.mpr ⟨hx,hn⟩),hr x (mem_sdiff.mpr ⟨hx,hn⟩)⟩

variable {s : Sites} {S : ℕ → Labels} {t : ℕ}

/-- Only the witness in the core depends on the swap history and slice.
It comes from the fixed descendant and has no artificial clipping. -/
theorem Selection.visit (hs : Selection P σ d v A Z ξ H s)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d S)
    (hend : S d = H) (ht : t ≤ d)
    {x : Point} (hx : x ∈ s.support) (hi : Interior N K v ξ.j (P.cell x)) :
    let B := core L d (region P v ξ.j)
    ∃ y ∈ B.sites, y ∈ S t ∧ Reach (fun _ => d/2+1) (s.descendant x) y ∧
      Reach (fun _ => d+2) x y ∧
      ∀ q, q ∈ (B.clip y 100).sites ↔ q ∈ grid L ∧ Reach (fun _ => 100) y q := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hV := region_sub_grid P hl hk hv ξ.j
  have hg := hV (eligible_sub _ _ _ _ (hs.accepted.1 hx))
  have ht' := (P.tile_mem hl (P.cell_mem hg)).mpr ⟨hg,rfl⟩
  obtain ⟨_,hy,hr⟩ := hs.endpoint x hx hi
  rw [← hend] at hy
  obtain ⟨y,hy',hu⟩ := history_displacement hh hσ hV ht le_rfl hy
  have hxy : Reach (fun _ => d+2) x y :=
    (hr.trans hu).mono fun b => by simp only [Pi.add_apply]; omega
  have hyg := hV (mem_powerset.mp (hh.inside t ht) hy')
  exact ⟨y,hi.core_witness P (by omega) hk hv ht' hyg hxy,hy',hu,hxy,
    hi.clip_physical P (by omega) hk hv ht' hxy⟩

/-- Physical nearest-end parity and shell normals are fixed by the original
hits. Disjointness is checked on the axis of the outer shell, including at
corners where either normal would witness the same shell distance. -/
theorem Selection.squares (hs : Selection P σ d v A Z ξ H s)
    (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hσ : Cyclic σ) (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000)
    (hξ : ξ ∈ records P d v A Z)
    (hh : History (region P v ξ.j).sites (reverseLayers σ L d (region P v ξ.j) ξ.I) d S)
    (hend : S d = H) (ht : 1 ≤ t) (hu : t ≤ d) :
    let B := core L d (region P v ξ.j)
    ∃ R, SquareFamily B (S t) (preceding σ d 0 t) A (s.wall P v) R := by
  intro B
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hj := (record_facts hl hk hv hξ).1
  have hg (i) (hi : i ∈ A) : s.hit i ∈ grid L :=
    region_sub_grid P hl hk hv ξ.j (eligible_sub _ _ _ _ (hs.accepted.1 (hs.shell i hi).1))
  have hal : Aligned B.sites (S t) (preceding σ d 0 t) := by
    simpa only [Nat.zero_add] using record_aligned hd hℓ hK hσ hv hξ hh
      (n := 0) (t := t) (by omega) (by omega)
  have hwide : 2*(d+2)+2 ≤ L := by
    have hw := record_wide P hd hℓ hK hv ξ.j false
    have hh' := (region_limits P hl hk hv false ξ.j).2.2
    rw [Box.card_axis] at hw
    omega
  choose! p hp hb _ hr hc using fun i hi =>
    hs.visit hd hℓ hK hσ hv hh hend hu (hs.shell i hi).1 (hs.shell i hi).2.2
  let R := fun i => B.clip (p i) 100
  let n := fun i => normalAxis K v (P.cell (s.hit i))
  have sep (i) (hi : i ∈ A) (j) (hj' : j ∈ A) (hij : i < j) :
      Disjoint ((R i).axis (n j)) ((R j).axis (n j)) := by
    apply projection_gap (P := P) (K := K) (v := v) (hg i hi) (hg j hj')
      (hr i hi) (hr j hj') (by omega)
    unfold n
    rw [(hs.shell i hi).2.1, normal_eq, (hs.shell j hj').2.1]
    omega
  refine ⟨R,fun i _ => B.clip_subset (p i) 100,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hA hi)
    have hb' := hit_buffer (P := P) (d := d) (by omega) (by omega)
      hv (hg i hi) hlo hhi hj (hs.shell i hi).2.1
    exact nearest_hitSquare hal (hp i hi) (hb i hi) (n i) hb'
      (core_width P hd hℓ hK hv ξ.j) hwide (hr i hi) (hc i hi)
  · intro i hi j hj' hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact Box.disjoint_of_axis (sep i hi j hj' h)
    · exact (Box.disjoint_of_axis (sep j hj' i hi h)).symm
  · intro i hi j hj' hne heq
    change n i = n j at heq
    change Disjoint ((R i).axis (n i)) ((R j).axis (n j))
    rcases lt_or_gt_of_ne hne with h|h
    · rw [heq]; exact sep i hi j hj' h
    · rw [← heq]; exact (sep j hj' i hi h).symm

/-- SM S9. For each accepted endpoint choose the representatives once.
At each positive slice the corresponding nearest-end demand holds, and its
four-step sum gives the exact unrounded coefficient 384/101 on average.
The stopping population bound includes the initial slice. -/
theorem nearest_period (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z) (hξ : ξ ∈ records P d v A Z)
    (hg : Good d (idle σ L d (region P v ξ.j) ξ.I (eligible P v Z ξ))
      (allowed P d v A Z ξ) H) :
    let V := region P v ξ.j
    let B := core L d V
    ∃ s, Selection P σ d v A Z ξ H s ∧
      ∀ S, History V.sites (reverseLayers σ L d V ξ.I) d S →
      S 0 ⊆ eligible P v Z ξ → S d = H →
      let u := fun i => disagreements B.sites (S i)
      (ξ.I.Nonempty → ∀ i ≤ d, 996/1000 * score P v ξ ≤ (u i : ℝ)) ∧
      (∀ i, 1 ≤ i → i ≤ d →
        96 * (∑ a ∈ A, (s.wall P v a).demand (preceding σ d 0 i)) ≤ 101 * u i) ∧
      ∀ t, 1 ≤ t → t+3 ≤ d → 1536 * A.card ≤ 101 * ∑ i ∈ range 4, u (t+i) := by
  intro V B
  obtain ⟨s,hs⟩ := fixed_support hd hℓ hK hσ hv hA hξ hg
  refine ⟨s,hs,?_⟩
  intro S hh h₀ hend u
  have hw (i) (hi : i ≤ d) : Witnesses P v d ξ.j s.support (S i) := by
    intro x hx hint
    obtain ⟨y,hy,hy',_,hr,_⟩ := hs.visit hd hℓ hK hσ hv hh hend hi hx hint
    exact ⟨y,hy',region_sub_grid P (by omega) (by omega) hv ξ.j (core_sub L d V hy),hr⟩
  have hz := LiteralPeriods.record_common_zero hd hℓ hK hN hσ hv hZ hξ hh h₀
  have hdemand (i) (ht : 1 ≤ i) (hi : i ≤ d) :
      96 * (∑ a ∈ A, (s.wall P v a).demand (preceding σ d 0 i)) ≤ 101 * u i := by
    obtain ⟨_,hq⟩ := hs.squares hd hℓ hK hσ hv hA hξ hh hend ht hi
    exact (LiteralPeriods.slice_cost hd hℓ hK hN hv hA hs.accepted (hw i hi) hq (hz i hi)).2
  refine ⟨?_,hdemand,?_⟩
  · intro hB i hi
    have hm := record_miss hd hℓ hK hN hσ hv hZ hξ hh
      (J := ∅) (by simpa using h₀) hi
    apply record_cells hd hℓ hK hN hv hs.accepted (hw i hi) hm
    exact_mod_cast (card_pos.mpr hB).ne'
  · intro t ht hu
    obtain ⟨π,hπ⟩ := preceding_cyclic hσ d 0 t
    have hc (i : Fin 4) :
        96 * (∑ a ∈ A, (s.wall P v a).demand (π i)) ≤ 101 * u (t+i.val) := by
      rw [← hπ i]
      exact hdemand _ (by omega) (by omega)
    have hsum := sum_le_sum (s := univ) fun i _ => hc i
    rw [← mul_sum,← mul_sum,sum_comm,Fin.sum_univ_eq_sum_range (fun i => u (t+i)) 4] at hsum
    simp only [Wall.demand_cycle,sum_const,smul_eq_mul] at hsum
    omega

end
end Paper.NewGeometry
