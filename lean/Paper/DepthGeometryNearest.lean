import Paper.DepthGeometryMiddle

/-!
# Witness squares with a fixed nearest physical end
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {L N K ℓ d j a r : ℕ} {v x p c : Point} {S : Finset Point}
  {P : Partition L (N*K) ℓ} {b : Bool} {B : Box} {m : Fin 4}

/-- Physical clipping suffices. No artificial side of the core cuts a
radius-100 square about a witness. -/
theorem Interior.clip_physical (hi : Interior N K v j c) (P : Partition L (N*K) ℓ)
    (hℓ : 2*d+102 ≤ ℓ) (hK : 0 < K) (hv : v ∈ grid N) (hx : x ∈ (P.tile c).sites)
    (hr : Reach (fun _ => d+2) x p) :
    let R := core L d (region P v j)
    ∀ q, q ∈ (R.clip p 100).sites ↔ q ∈ grid L ∧ Reach (fun _ => 100) p q := by
  intro R q
  rw [Box.mem_clip]
  constructor
  · rintro ⟨hq,hd⟩
    exact ⟨region_sub_grid P (by omega) hK hv j (core_sub _ _ _ hq),hd⟩
  · rintro ⟨hq,hd⟩
    refine ⟨Box.mem_sites.mpr ?_,hd⟩
    intro b
    have hh := hi.clearance P (by omega) hK hv b
    have h₁ := Box.mem_axis.mp (Box.mem_sites.mp hx b)
    have h₂ := coord_lt b hq
    have h₃ := hr.trans hd b
    have h₄ := (region_limits P (by omega) hK hv b j).2.2
    simp only [Nat.dist,Pi.add_apply] at h₃
    simp only [Box.mem_axis,R,core]
    split_ifs <;> omega

/-- Ties at equal physical distance select the low end. -/
def nearestWall (L : ℕ) (n : Bool) (x : Point) : Wall :=
  ⟨n,(if coord (!n) x ≤ L-1-coord (!n) x then 0 else L-2) % 2,
    Nat.mod_lt _ (by decide)⟩

/-- For a matching that pairs the nearest end the far end cannot make
a witness unpaired. The choice uses only the original hit. -/
theorem nearestWall_partner (ha : Aligned B.sites S m)
    (hp : p ∈ B.sites) (hone : p ∈ S) (n : Bool)
    (hwide : 2*r+2 ≤ L) (hr : Reach (fun _ => r) x p)
    (hclip : ∀ q, q ∈ (B.clip p 100).sites ↔ q ∈ grid L ∧ Reach (fun _ => 100) p q)
    (hbuf : Buffer B n p 6) (hneed : 3 < (nearestWall L n x).demand m) :
    ∃ q ∈ B.sites, q ∈ S ∧ Reach (fun _ => 1) p q ∧
      coord (!(fixedAxis m)) p ≠ coord (!(fixedAxis m)) q := by
  by_cases he : fixedAxis m = n
  · have hd := hr (!n)
    simp only [Nat.dist] at hd
    have ht := coord_lt (!n) ((hclip p).mp (Box.center_clip hp 100)).1
    simp only [Wall.demand,nearestWall,he,↓reduceIte] at hneed
    have aux (k : ℕ) (hk : k < L) (hpk : Nat.dist (coord (!n) p) k ≤ 1) :
        k ∈ B.axis (!n) := by
      let q := atLine n (coord n p) k
      have hqn : coord n q = coord n p := coord_line ..
      have hqt : coord (!n) q = k := coord_other ..
      have hg := (hclip p).mp (Box.center_clip hp 100)
      have hq : q ∈ grid L := by
        have h₁ := hqn.trans_lt (coord_lt n hg.1)
        have h₂ := hqt.trans_lt hk
        cases n
        · exact grid_mem.mpr ⟨h₂,h₁⟩
        · exact grid_mem.mpr ⟨h₁,h₂⟩
      have hr' : Reach (fun _ => 100) p q := by
        intro b
        rcases show b = n ∨ b = !n by cases b <;> cases n <;> decide with h|h
        · subst b; simp [hqn,Nat.dist]
        · subst b; rw [hqt]; exact hpk.trans (by decide : 1 ≤ 100)
      exact (Box.mem_line.mp ((Box.mem_clip.mp ((hclip q).mpr ⟨hq,hr'⟩)).1)).2
    apply aligned_partner ha hp hone
    · rw [he]
      intro hqa
      have hlt : coord (!n) p+1 < L := by split_ifs at hneed <;> omega
      exact (Box.mem_axis.mp (aux _ hlt (by simp [Nat.dist]))).2
    · rw [he]
      intro hqa
      have hlt : 0 < coord (!n) p := by split_ifs at hneed <;> omega
      have := (Box.mem_axis.mp (aux (coord (!n) p-1) (by omega) (by unfold Nat.dist; omega))).1
      omega
  · have he' : (!(fixedAxis m)) = n := (Bool.eq_not_of_ne (Ne.symm he)).symm
    apply aligned_partner ha hp hone
    · rw [he']
      have := hbuf.2
      omega
    · rw [he']
      have := hbuf.1
      omega


/-- A nearest-end allocation can be used with the same local square and
the very same demand and partner test. -/
theorem nearest_hitSquare (ha : Aligned B.sites S m) (hp : p ∈ B.sites)
    (hone : p ∈ S) (n : Bool) (hbuf : Buffer B n x (r+6))
    (hwidth : ∀ b, 2*r+101 ≤ (B.axis b).card) (hwide : 2*r+2 ≤ L)
    (hr : Reach (fun _ => r) x p)
    (hclip : ∀ q, q ∈ (B.clip p 100).sites ↔ q ∈ grid L ∧ Reach (fun _ => 100) p q) :
    HitSquare (B.clip p 100) S (nearestWall L n x) m := by
  have hb := hbuf.of_reach hr
  have hc := hb.clip (show 6 ≤ 100 by decide)
  refine ⟨fun b => ?_,p,Box.center_clip hp 100,hone,?_,?_⟩
  · exact (by decide : 100 ≤ 101).trans (Box.clip_width hp b 100 (by
      have := hwidth b
      omega))
  · exact ⟨by change (B.clip p 100).lo n + 5 ≤ coord n p; have := hc.1; omega,
      by change coord n p + 5 ≤ (B.clip p 100).hi n; have := hc.2; omega⟩
  · intro hneed
    obtain ⟨q,hq,hbq,hd,hne⟩ := nearestWall_partner ha hp hone n hwide hr hclip hb hneed
    exact ⟨q,Box.mem_clip.mpr ⟨hq,hd.mono (fun _ => by decide)⟩,hbq,
      Buffer.of_reach (r := 1) (k := 5) hc hd,hne⟩

theorem cap_strict_hits (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (hj : 12003 ≤ j) (hu : j ≤ 49*K/100) :
    5*6000 < cap L (region P v j) := by
  have hh := (cap_bounds P hd hℓ hK hN hv hj hu).1
  have hx := one_le_pow₀ (scale_widths hd hℓ).1 (n := 2)
  linarith

end

end Paper.DepthGeometry
