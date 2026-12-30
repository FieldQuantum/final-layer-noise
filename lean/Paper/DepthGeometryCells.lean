import Paper.DepthGeometryInterior

/-!
# Applying the quadratic cost to a fixed stopping record
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.ShellJoint
variable {L N K ℓ d j : ℕ} {P : Partition L (N*K) ℓ}
  {v : Point} {X Z S : Finset Point} {A : Finset ℕ} {ξ : Record}

/-- Interior hits of one fixed support have nearby witnesses on this slice. -/
def Witnesses (P : Partition L (N*K) ℓ) (v : Point) (d j : ℕ) (X S : Finset Point) : Prop :=
  ∀ x ∈ X, Interior N K v j (P.cell x) →
    ∃ p ∈ S, p ∈ grid L ∧ Reach (fun _ => d+2) x p

theorem Witnesses.interior_tile (hw : Witnesses P v d j X S)
    (hℓ : 0 < ℓ) (hK : 0 < K) (hv : v ∈ grid N)
    {c : Point} (hc : c ∈ innerCells P v X j) :
    ∃ x ∈ (P.tile c).sites, ∃ p ∈ S, p ∈ grid L ∧ Reach (fun _ => d+2) x p := by
  have hi := inner_mem P hℓ hK hv hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp hc).1
  obtain ⟨hX,hxv⟩ := mem_inter.mp hx
  have hg := region_sub_grid P hℓ hK hv j hxv
  exact ⟨x,(P.tile_mem hℓ (P.cell_mem hg)).mpr ⟨hg,rfl⟩,hw x hX hi⟩

theorem Witnesses.quadratic (hw : Witnesses P v d j X S) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hv : v ∈ grid N)
    (hz : Common (core L d (region P v j)) S False) :
    let u := disagreements (core L d (region P v j)).sites S
    4*((innerCells P v X j).card*(ℓ-3)^2) ≤ 4*(u*(ℓ-3)^2) + u^2 := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  have hI : ∀ c ∈ innerCells P v X j, Interior N K v j c :=
    fun _ hc => inner_mem P hl hk hv hc
  exact cells_bound (by omega : 2*(d+2+5)+10 < ℓ)
    (fun c hc => window_sub_grid hk hv j (hI c hc).1)
    (fun c hc => (hI c hc).core_enlargement P (by omega) hk hv)
    (fun _ hc => hw.interior_tile hl hk hv hc) hz



theorem record_cells (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hN : 3 ≤ N) (hv : v ∈ grid N)
    (hX : allowed P d v A Z ξ X) (hw : Witnesses P v d ξ.j X S)
    (hm : Miss (core L d (region P v ξ.j)) S (ceilingCap L (region P v ξ.j)))
    (hB : (ξ.I.card:ℝ) ≠ 0) :
    996/1000 * score P v ξ ≤ (disagreements (core L d (region P v ξ.j)).sites S : ℝ) := by
  let V := region P v ξ.j
  let R := core L d V
  let u := disagreements R.sites S
  obtain ⟨_,_,_,hj,he⟩ := hX
  by_cases hu : u < ceilingCap L V
  · have hI : (record P v X ξ.j).I ≠ ∅ := by
      rw [he]
      intro hn
      exact hB (by rw [hn,card_empty,Nat.cast_zero])
    have hz := hm.common_zero (cap_core P hd hℓ hK hN hv hj.1 hj.2.1).1 hu
    have hq := hw.quadratic hd hℓ hK hv hz
    rw [inner_card] at hq
    have hb := pass_boundary_ratio hd hℓ (by omega) hv hj.2.2.1 hI
    have hh := cell_score (by omega : 3 < ℓ) hb hq
    have hk : ξ.k = (occupied P v X ξ.j).card :=
      (congrArg Record.k he).symm.trans (if_neg hI)
    unfold score
    rw [hk]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 996/1000)).trans hh
  · have he' : cap L V ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (show ceilingCap L V ≤ u by omega))
    have hf : score P v ξ ≤ (u:ℝ) := (min_le_right _ _).trans he'
    change 996/1000 * score P v ξ ≤ (u:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) u]



theorem core_width (P : Partition L (N*K) ℓ) (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hv : v ∈ grid N) (j : ℕ) (b : Bool) :
    2*(d+2)+101 ≤ ((core L d (region P v j)).axis b).card := by
  have hl := core_lo L d (region P v j) b
  have hh := core_hi L d (region P v j) b
  have ht := (Nat.mul_le_mul_right ℓ (by omega : 2 ≤ K)).trans
    (region_wide P (by omega) (by omega) hv j b)
  rw [Box.card_axis] at ht ⊢
  omega

theorem cap_hits (P : Partition L (N*K) ℓ) (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hN : 3 ≤ N) (hv : v ∈ grid N) (hj : 12003 ≤ j)
    (hu : j ≤ 49*K/100) (hA : A ⊆ Icc 1 6000) :
    5*A.card ≤ ceilingCap L (region P v j) := by
  have hh := card_le_card hA
  rw [Nat.card_Icc] at hh
  have hx := one_le_pow₀ (scale_widths hd hℓ).1 (n := 2)
  have hc := (cap_bounds P hd hℓ hK hN hv hj hu).1.trans (Nat.le_ceil _)
  have hbig : (30000 : ℝ) ≤ (ceilingCap L (region P v j) : ℝ) := by
    unfold ceilingCap
    linarith
  have hnat : 30000 ≤ ceilingCap L (region P v j) := by exact_mod_cast hbig
  omega

theorem record_hits (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5)
    (hK : K = 140*ℓ) (hv : v ∈ grid N) (hA : A ⊆ Icc 1 6000)
    (hX : allowed P d v A Z ξ X) :
    let R := core L d (region P v ξ.j)
    ∃ loc, LocatedHits P R K (d+2) v A loc ∧
      ∀ S, Witnesses P v d ξ.j X S → ∀ a ∈ A,
        ∃ p ∈ R.sites, p ∈ S ∧ Reach (fun _ => d+2) (loc a) p := by
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨hsub,hh,_,hj,_⟩ := hX
  choose! loc hx hs using hh
  have hg (a) (ha : a ∈ A) : loc a ∈ grid L :=
    region_sub_grid P hl hk hv ξ.j (eligible_sub _ _ _ _ (hsub (hx a ha)))
  refine ⟨loc,⟨hg, hs,?_⟩,?_⟩
  · intro a ha
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hA ha)
    exact hit_buffer (by omega) (by omega) hv (hg a ha) hlo hhi hj.1 (hs a ha)
  · intro S hW a ha
    have hi := shell_interior hk hv hj.1 (P.cell_mem (hg a ha))
      (mem_Icc.mp (hA ha)).2 (hs a ha)
    obtain ⟨p,hp,hpg,hr⟩ := hW _ (hx a ha) hi
    have ht := (P.tile_mem hl (P.cell_mem (hg a ha))).mpr ⟨hg a ha,rfl⟩
    exact ⟨p,hi.core_witness P (by omega) hk hv ht hpg hr,hp,hr⟩


end

end Paper.DepthGeometry
