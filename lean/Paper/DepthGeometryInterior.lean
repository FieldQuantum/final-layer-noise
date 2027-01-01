import Paper.DepthGeometryReady
import Paper.DepthGeometryCellScore
import Paper.DepthGeometryHits

/-!
# Interior cells, the core and clearance of all assigned shell witnesses
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {L N K ℓ d j : ℕ} {P : Partition L (N*K) ℓ}
  {v c x p : Point} {X : Finset Point}

def Interior (N K : ℕ) (v : Point) (j : ℕ) (c : Point) : Prop :=
  c ∈ (window N K v j).sites ∧ ∀ f, ¬ onFace N K v j f c

def innerCells (P : Partition L (N*K) ℓ) (v : Point) (X : Finset Point) (j : ℕ) :
    Finset Point :=
  occupied P v X j \ boundaryCells N K v j (occupied P v X j)

theorem inner_mem (P : Partition L (N*K) ℓ) (hℓ : 0 < ℓ) (hK : 0 < K)
    (hv : v ∈ grid N) (hc : c ∈ innerCells P v X j) : Interior N K v j c := by
  obtain ⟨ho,hb⟩ := mem_sdiff.mp hc
  exact ⟨occupied_sub P hℓ hK hv X j ho,fun f hf => hb (mem_filter.mpr ⟨ho,f,hf⟩)⟩

theorem inner_card (P : Partition L (N*K) ℓ) (v : Point) (X : Finset Point) (j : ℕ) :
    (innerCells P v X j).card = (occupied P v X j).card -
      (boundaryCells N K v j (occupied P v X j)).card :=
  card_sdiff (filter_subset _ _)

theorem shell_interior (hK : 0 < K) (hv : v ∈ grid N)
    (hj : 12003 ≤ j) (hc : c ∈ grid (N*K))
    {a : ℕ} (ha : a ≤ 6000) (hs : blockDist K v c = 2*a) :
    Interior N K v j c := by
  refine ⟨(mem_window hK hv).mpr ⟨hc,by omega⟩,fun f hf => ?_⟩
  have hh : onFace N K v (j-1+1) f c := by rwa [Nat.sub_add_cancel (by omega)]
  exact onFace_new hK hh ((mem_window hK hv).mpr ⟨hc,by omega⟩)

theorem Interior.clearance (hi : Interior N K v j c) (P : Partition L (N*K) ℓ)
    (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N) (b : Bool) :
    let V := region P v j
    (0 < V.lo b → V.lo b + ℓ ≤ (P.tile c).lo b) ∧
    (V.hi b + 1 < L → (P.tile c).hi b + ℓ ≤ V.hi b) := by
  have hm := Box.mem_axis.mp (Box.mem_sites.mp hi.1 b)
  have hg := coord_lt b (window_sub_grid hK hv j hi.1)
  have hu := (block_bounds hK (coord_lt b hv) j).2.2.2
  constructor
  · intro hh
    have hn : coord b c ≠ (window N K v j).lo b := fun he =>
      hi.2 ⟨b,false⟩ ⟨(artificial_iff P hℓ hK hv ⟨b,false⟩ j).mp hh,he⟩
    exact P.strict b (lt_of_le_of_ne hm.1 hn.symm) hg.le
  · intro hh
    have hn : coord b c ≠ (window N K v j).hi b := fun he =>
      hi.2 ⟨b,true⟩ ⟨(artificial_iff P hℓ hK hv ⟨b,true⟩ j).mp hh,he⟩
    have hlt := lt_of_le_of_ne hm.2 hn
    simp only [window] at hlt
    have ht := P.strict b (show coord b c+1 < upperCell N K (coord b v) j by omega) hu
    have hw := P.width b _ hg
    simp only [Partition.tile,region]
    omega



theorem Interior.core_enlargement (hi : Interior N K v j c) (P : Partition L (N*K) ℓ)
    (hℓ : 2*d+7 ≤ ℓ) (hK : 0 < K) (hv : v ∈ grid N) :
    (enlargement P (d+7) c).sites ⊆ (core L d (region P v j)).sites := by
  apply Box.subset
  intro b y hy
  have hh := hi.clearance P (by omega) hK hv b
  have hl := (region_limits P (by omega) hK hv b j).2.2
  simp only [Box.mem_axis,enlargement,Box.enlarge] at hy
  simp only [Box.mem_axis,core]
  split_ifs <;> omega

theorem Interior.core_witness (hi : Interior N K v j c) (P : Partition L (N*K) ℓ)
    (hℓ : 2*d+7 ≤ ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    (hx : x ∈ (P.tile c).sites) (hp : p ∈ grid L)
    (hr : Reach (fun _ => d+2) x p) : p ∈ (core L d (region P v j)).sites :=
  hi.core_enlargement P hℓ hK hv
    (Box.mem_enlarge hx hp (hr.mono fun _ => by omega))

theorem Interior.not_idle (hi : Interior N K v j c) (P : Partition L (N*K) ℓ)
    {σ : ℕ → Fin 4} (hσ : Cyclic σ) (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hv : v ∈ grid N)
    {I : Finset Incidence} (hI : I ⊆ incidences P v j) (U : Finset Point)
    (hx : x ∈ (P.tile c).sites) : x ∉ Paper.ShellCut.idle σ L d (region P v j) I U := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hgrid := ((P.tile_mem hl (window_sub_grid hk hv j hi.1)).mp hx).1
  have hc := hi.core_witness P (by omega : 2*d+7 ≤ ℓ) hk hv hx hgrid (Reach.refl _ x)
  have hw := record_wide P hd hℓ hK hv j
  intro h
  apply idle_not_active hσ (by omega) (region_sub_grid P hl hk hv j)
    ((by omega : 2 ≤ d*2+200).trans (hw false)) h
  exact core_active_time (fun b => (by omega : d < d*2+200).trans_le (hw b))
    (fun _ hi' => incidence_artificial hl hk hv (hI hi')) σ _ hc



theorem hit_index_inside {w i a : ℕ} (hK : 2*a < K) (hw : w < N) (hi : i < N*K)
    (ha : 1 ≤ a) (hs : axisDist K w i = 2*a) : 0 < i ∧ i+1 < N*K := by
  have hlo : w*K = 0 ∨ K ≤ w*K := by
    rcases Nat.eq_zero_or_pos w with h | h
    · left; rw [h,zero_mul]
    · right; simpa using Nat.mul_le_mul_right K (show 1 ≤ w from h)
  have hhi : (w+1)*K = N*K ∨ (w+1)*K+K ≤ N*K := by
    rcases (show w+1 ≤ N from hw).eq_or_lt with h | h
    · left; rw [h]
    · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K h
  unfold axisDist at hs
  rw [Nat.succ_mul] at hs hhi
  omega

theorem hit_buffer {a : ℕ} (hℓ : 2*d+8 ≤ ℓ) (hK : 2*a < K)
    (hv : v ∈ grid N) (hx : x ∈ grid L) (ha : 1 ≤ a) (ha' : a ≤ 6000)
    (hj : 12003 ≤ j) (hs : blockDist K v (P.cell x) = 2*a) :
    Buffer (core L d (region P v j)) (normalAxis K v (P.cell x)) x (d+2+6) := by
  let b := normalAxis K v (P.cell x)
  let c := P.cell x
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hc : c ∈ grid (N*K) := P.cell_mem hx
  have hnorm : axisDist K (coord b v) (coord b c) = 2*a := (normal_eq K v c).trans hs
  obtain ⟨h₁,h₂⟩ := hit_index_inside hK (coord_lt b hv) (coord_lt b hc) ha hnorm
  have hp₁ := P.strict b h₁ (coord_lt b hc).le
  have hp₂ := P.strict b h₂ le_rfl
  rw [P.finish] at hp₂
  have ht : x ∈ (P.tile c).sites := (P.tile_mem hl hc).mpr ⟨hx,rfl⟩
  have htm := Box.mem_axis.mp (Box.mem_sites.mp ht b)
  have hi : Interior N K v j c := shell_interior hk hv hj hc ha' hs
  have hclear := hi.clearance P hl hk hv b
  have hv' := (region_limits P hl hk hv b j).2.2
  change Buffer (core L d (region P v j)) b x _
  simp only [Buffer,core,Partition.tile] at htm hclear ⊢
  split_ifs <;> omega


end

end Paper.DepthGeometry
