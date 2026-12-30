import Paper.DepthProofCoins

/-!
# Pairing facing gates into connectors

A tile is indexed by the quotient after a parity shift along each axis.
The two parity bits identify a corner within the tile. The definition also
works on a physical end line, where some corners have no corresponding
point in the region.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthGeometry Paper.DepthCount FinalLayer Finset
open scoped Classical
noncomputable section

namespace Tile

def index (m : Fin 4) (p : Point) := (coord (!(fixedAxis m)) p + m.val % 2)/2
def high (m : Fin 4) (p : Point) := decide ((coord (!(fixedAxis m)) p + m.val % 2)%2 = 1)
def cell (m n : Fin 4) (p : Point) : Point := (index m p,index n p)

def facing (m n : Fin 4) : Prop := fixedAxis m ≠ fixedAxis n

variable {m n : Fin 4} {p q : Point} {b a : Bool} {e f : Edge} {W V S : Labels}

theorem facing.symm (h : facing m n) : facing n m := Ne.symm h

theorem facing.other (h : facing m n) : (!(fixedAxis n)) = fixedAxis m :=
  (Bool.eq_not_of_ne h).symm

theorem tag_injective (i : index m p = index m q) (b : high m p = high m q) :
    coord (!(fixedAxis m)) p = coord (!(fixedAxis m)) q := by
  unfold index at i
  unfold high at b
  simp only [decide_eq_decide] at b
  omega

theorem point_injective (h : facing m n) (hc : cell m n p = cell m n q)
    (hm : high m p = high m q) (hn : high n p = high n q) : p = q := by
  have h₁ := tag_injective (congrArg Prod.fst hc) hm
  have h₂ := tag_injective (congrArg Prod.snd hc) hn
  rw [h.other] at h₂
  rw [← line_coord (fixedAxis m) p, ← line_coord (fixedAxis m) q, h₁, h₂]

theorem primary (he : e ∈ bonds W m) :
    index m e.1 = index m e.2 ∧ high m e.1 = false ∧ high m e.2 = true := by
  obtain ⟨_,_,hi,hp⟩ := mem_bonds.mp he
  unfold index high
  rw [hi, coord_inc_other]
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem secondary (h : facing m n) (he : e ∈ bonds W m) :
    index n e.1 = index n e.2 ∧ high n e.1 = high n e.2 := by
  unfold index high
  rw [h.other, (mem_bonds.mp he).2.2.1, coord_inc]
  exact ⟨rfl,rfl⟩

theorem same_cell (h : facing m n) (he : e ∈ bonds W m) : cell m n e.1 = cell m n e.2 :=
  Prod.ext (primary he).1 (secondary h he).1


theorem pair_in_cell (h : facing m n) (hp : p ∈ W) (hq : q ∈ W)
    (hc : cell m n p = cell m n q) (hb : high n p = high n q)
    (hl : high m p = false) (hr : high m q = true) : (p,q) ∈ bonds W m := by
  have h₁ : index m p = index m q := congrArg Prod.fst hc
  have h₂ := tag_injective (congrArg Prod.snd hc) hb
  rw [h.other] at h₂
  unfold index at h₁
  unfold high at hl hr
  simp only [decide_eq_false_iff_not,decide_eq_true_eq] at hl hr
  have hstep : coord (!(fixedAxis m)) p + 1 = coord (!(fixedAxis m)) q := by omega
  apply mem_bonds.mpr
  change p ∈ W ∧ q ∈ W ∧ q = inc (fixedAxis m) p ∧ _
  refine ⟨hp,hq,?_,?_⟩
  · unfold inc
    rw [h₂,hstep,line_coord]
  · dsimp only
    omega

theorem cell_swap (m n : Fin 4) (p : Point) : cell n m p = (cell m n p).swap := rfl

/-- At a fixed location in a tile there is at most one site of S. -/
def present (m n : Fin 4) (S : Labels) (c : Point) (b a : Bool) : Bool :=
  decide (∃ p ∈ S, cell m n p = c ∧ high n p = b ∧ high m p = a)

def pair (m n : Fin 4) (S : Labels) (c : Point) (b : Bool) : DepthCount.Bits :=
  (present m n S c b false,present m n S c b true)

def gate (m n : Fin 4) (W : Labels) (c : Point) (b : Bool) : Bool :=
  (pair m n W c b).1 && (pair m n W c b).2


theorem present_mono (h : V ⊆ W) {c : Point} (hp : present m n V c b a = true) :
    present m n W c b a = true := by
  obtain ⟨p,hp,hc⟩ := of_decide_eq_true hp
  exact decide_eq_true ⟨p,h hp,hc⟩

theorem present_swap (m n : Fin 4) (S : Labels) (c : Point) (b a : Bool) :
    present n m S c.swap a b = present m n S c b a := by
  unfold present
  congr 1
  apply propext
  simp only [cell_swap m n, Prod.swap_inj, and_comm]

theorem present_at (h : facing m n) (S : Labels) (p : Point) :
    present m n S (cell m n p) (high n p) (high m p) = labelBit S p := by
  apply Bool.eq_iff_iff.mpr
  rw [labelBit_iff, present, decide_eq_true_eq]
  constructor
  · rintro ⟨q,hq,hc,hn,hm⟩
    rwa [← point_injective h hc hm hn]
  · exact fun hp => ⟨p,hp,rfl,rfl,rfl⟩

theorem pair_at (h : facing m n) (he : e ∈ bonds W m) (S : Labels) :
    pair m n S (cell m n e.1) (high n e.1) = readBits S e := by
  have h₁ := present_at h S e.1
  have h₂ := present_at h S e.2
  rw [(primary he).2.1] at h₁
  rw [← same_cell h he, ← (secondary h he).2, (primary he).2.2] at h₂
  exact Prod.ext h₁ h₂

theorem gate_iff (h : facing m n) (c : Point) (b : Bool) :
    gate m n W c b = true ↔ ∃ e ∈ bonds W m, cell m n e.1 = c ∧ high n e.1 = b := by
  constructor
  · intro hg
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp hg
    obtain ⟨p,hp,hcp,hbp,hl⟩ := of_decide_eq_true hl
    obtain ⟨q,hq,hcq,hbq,hr⟩ := of_decide_eq_true hr
    exact ⟨(p,q),pair_in_cell h hp hq (hcp.trans hcq.symm) (hbp.trans hbq.symm) hl hr,hcp,hbp⟩
  · rintro ⟨e,he,rfl,rfl⟩
    rw [gate,pair_at h he]
    simp only [Bool.and_eq_true,readBits,labelBit_iff]
    exact ⟨(mem_bonds.mp he).1,(mem_bonds.mp he).2.1⟩


/-- m is being updated in W. The perpendicular matching n is counted in
the smaller region V, which can be the full slice or its fixed core. -/
def connector (m n : Fin 4) (W V S : Labels) (c : Point) : Connector :=
  ⟨(gate m n W c false,gate m n W c true),
    (gate n m V c.swap false, gate n m V c.swap true),
    pair m n S c false, pair m n S c true⟩

theorem valid (h : V ⊆ W) (m n : Fin 4) (S : Labels) (c : Point) :
    (connector m n W V S c).valid := by
  unfold Connector.valid connector gate pair
  simp only [Bool.and_eq_true,present_swap]
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨present_mono h h₁,present_mono h h₃⟩,present_mono h h₂,present_mono h h₄⟩

def key (m n : Fin 4) (e : Edge) := (cell m n e.1, high n e.1)

theorem key_injective (h : facing m n) (he : e ∈ bonds W m) (hf : f ∈ bonds W m)
    (hk : key m n e = key m n f) : e = f := by
  have hp := point_injective h (congrArg Prod.fst hk)
    ((primary he).2.1.trans (primary hf).2.1.symm) (congrArg Prod.snd hk)
  exact Prod.ext hp ((mem_bonds.mp he).2.2.1.trans
    ((congrArg _ hp).trans (mem_bonds.mp hf).2.2.1.symm))

def monitored (m n : Fin 4) (W S : Labels) (c : Point) (b : Bool) :=
  Connector.mixed (gate m n W c b) (pair m n S c b)

theorem monitored_iff (h : facing m n) (W S : Labels) (c : Point) (b : Bool) :
    monitored m n W S c b = true ↔
    (c,b) ∈ (changes W S m).image (key m n) := by
  simp only [monitored,Connector.mixed,Bool.and_eq_true,gate_iff h,
    bne_iff_ne, mem_image, mem_changes]
  constructor
  · rintro ⟨⟨e,he,rfl,rfl⟩,hneq⟩
    rw [pair_at h he, ne_eq, readBits_eq] at hneq
    exact ⟨e,⟨he,hneq⟩,rfl⟩
  · rintro ⟨e,⟨he,hneq⟩,hk⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
    exact ⟨⟨e,he,rfl,rfl⟩,by rwa [pair_at h he,ne_eq,readBits_eq]⟩


def pairCount (m n : Fin 4) (W S : Labels) (c : Point) : ℕ :=
  (monitored m n W S c false).toNat + (monitored m n W S c true).toNat

theorem sum_count (h : facing m n) (S : Labels) {C : Labels}
    (hc : ∀ p ∈ W, cell m n p ∈ C) :
    ∑ c ∈ C, pairCount m n W S c = (changes W S m).card := by
  let R := (changes W S m).image (key m n)
  have hinj : Set.InjOn (key m n) (changes W S m) :=
    fun _ he _ hf => key_injective h (mem_changes.mp he).1 (mem_changes.mp hf).1
  have hsub : R ⊆ C ×ˢ (univ : Finset Bool) := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨hc _ (mem_bonds.mp (mem_changes.mp he).1).1,mem_univ _⟩
  have he (c : Point) : pairCount m n W S c =
      ∑ b : Bool, if (c,b) ∈ R then 1 else 0 := by
    rw [Fintype.sum_bool,add_comm]
    unfold pairCount
    have hb (b : Bool) : (monitored m n W S c b).toNat =
        if (c,b) ∈ R then 1 else 0 := by
      simp only [← show monitored m n W S c b = true ↔ (c,b) ∈ R from monitored_iff h W S c b]
      cases monitored m n W S c b <;> rfl
    rw [hb,hb]
  simp_rw [he]
  rw [← sum_product', ← sum_filter, sum_const, smul_eq_mul,mul_one]
  have heq : (C ×ˢ (univ : Finset Bool)).filter (fun i => i ∈ R) = R :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr hsub)
  rw [heq]
  exact card_image_of_injOn hinj

theorem charge_sum (h : facing m n) (W V S : Labels) :
    ∑ c ∈ W.image (cell m n), (connector m n W V S c).charge = (changes W S m).card :=
  sum_count h S fun _ hp => mem_image_of_mem _ hp


theorem other_sum (h : facing m n) (S : Labels) (hv : V ⊆ W) :
    ∑ c ∈ W.image (cell m n), pairCount n m V S c.swap = (changes V S n).card := by
  let C := W.image (cell m n)
  have he := sum_count (W := V) (C := C.image Prod.swap) h.symm S
    (fun p hp => mem_image_of_mem Prod.swap (mem_image_of_mem (cell m n) (hv hp)))
  rw [sum_image (show Set.InjOn (Prod.swap : Point → Point) C from Prod.swap_injective.injOn)] at he
  exact he

theorem connector_count (m n : Fin 4) (V S : Labels) (c : Point) :
    Connector.count (gate n m V c.swap false,gate n m V c.swap true)
      (pair m n S c false) (pair m n S c true) = (pairCount n m V S c.swap:ℤ) := by
  simp only [Connector.count,pairCount,monitored,Connector.mixed,pair,present_swap,Nat.cast_add]

end Tile
end
end Paper.DepthProof
