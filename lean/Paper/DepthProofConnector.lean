import Paper.DepthProofTiles

/-!
# Perpendicular moments for a matching on an arbitrary active region

The finite connector bound is used after identifying every adjacent pair
of parallel gates, including both geometric and physical boundary cases.
-/
set_option autoImplicit false

namespace Paper.DepthProof
open Paper.DepthGeometry Paper.DepthCount FinalLayer Finset
open scoped Classical
noncomputable section

namespace Tile

def choose (b : Bool) (v : DepthCount.Bits) := if b then v.2 else v.1

def assign (m n : Fin 4) (z : Point → DepthCount.Bits) (e : Edge) : Bool :=
  choose (high n e.1) (z (cell m n e.1))

variable {W V S : Labels} {m n : Fin 4} {es : List Edge} {c p : Point} {b : Bool}

theorem unused (h : facing m n) (g : IsLayer W m es) (hg : gate m n W c b ≠ true)
    (hp : cell m n p = c) (hb : high n p = b) (S : Labels) (coin : Edge → Bool) :
    p ∈ run es coin S ↔ p ∈ S := by
  apply run_skip
  intro e he
  have ha := g.mem.mp he
  constructor
  · intro heq
    subst p
    exact hg ((gate_iff h c b).mpr ⟨e,ha,hp,hb⟩)
  · intro heq
    subst p
    exact hg ((gate_iff h c b).mpr ⟨e,ha,(same_cell h ha).trans hp,
      (secondary h ha).2.trans hb⟩)

theorem unused_corner (h : facing m n) (g : IsLayer W m es)
    (hg : gate m n W c b ≠ true) (S : Labels) (coin : Edge → Bool) (a : Bool) :
    present m n (run es coin S) c b a = present m n S c b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [present,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,hc,hb,ha⟩
    exact ⟨p,(unused h g hg hc hb S coin).mp hp,hc,hb,ha⟩
  · rintro ⟨p,hp,hc,hb,ha⟩
    exact ⟨p,(unused h g hg hc hb S coin).mpr hp,hc,hb,ha⟩


theorem pair_update (h : facing m n) (g : IsLayer W m es)
    (z : Point → DepthCount.Bits) (S : Labels) (c : Point) (b : Bool) :
    pair m n (run es (assign m n z) S) c b =
      Connector.update (gate m n W c b) (pair m n S c b) (choose b (z c)) := by
  by_cases hg : gate m n W c b = true
  · rw [hg]
    obtain ⟨e,he,rfl,rfl⟩ := (gate_iff h c b).mp hg
    rw [pair_at h he, pair_at h he, g.serial.run_gate (g.mem.mpr he)]
    rfl
  · rw [Bool.eq_false_iff.mpr hg]
    simp only [Connector.update,Connector.mixed,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact Prod.ext (unused_corner h g hg _ _ _) (unused_corner h g hg _ _ _)

theorem gain_pos (h : facing m n) (g : IsLayer W m es) (V S : Labels)
    (z : Point → DepthCount.Bits) (c : Point) :
    (connector m n W V S c).gain true (z c) =
      (pairCount n m V (run es (assign m n z) S) c.swap:ℤ) - pairCount n m V S c.swap := by
  rw [← connector_count, ← connector_count, pair_update h g, pair_update h g]
  rfl

theorem gain_sum (h : facing m n) (g : IsLayer W m es) (hv : V ⊆ W)
    (S : Labels) (z : Point → DepthCount.Bits) :
    (∑ c ∈ W.image (cell m n), ((connector m n W V S c).gain true (z c):ℝ)) =
      count V (run es (assign m n z) S) n - count V S n := by
  simp only [gain_pos h g,Int.cast_sub,Int.cast_natCast,sum_sub_distrib,← Nat.cast_sum]
  rw [other_sum h _ hv,other_sum h _ hv]
  rfl

def delta (V S : Labels) (n : Fin 4) (sign : Bool) (T : Labels) : ℝ :=
  if sign then count V T n - count V S n else count V S n - count V T n

theorem signed_gain (h : facing m n) (g : IsLayer W m es) (hv : V ⊆ W)
    (S : Labels) (z : Point → DepthCount.Bits) (sign : Bool) :
    (∑ c ∈ W.image (cell m n), ((connector m n W V S c).gain sign (z c):ℝ)) =
      delta V S n sign (run es (assign m n z) S) := by
  cases sign with
  | true => exact gain_sum h g hv S z
  | false =>
    have hneg (C : Connector) (v : DepthCount.Bits) : C.gain false v = -C.gain true v := rfl
    simp only [hneg,Int.cast_neg,sum_neg_distrib,gain_sum h g hv,neg_sub]
    rfl


private def invert (b : Bool) (t : DepthCount.Bits) : DepthCount.Bits :=
  if b then (t.1,!t.2) else (!t.1,t.2)

private theorem invert_inv (b : Bool) (t : DepthCount.Bits) : invert b (invert b t) = t := by
  cases b <;> simp [invert]

private def flip {r : ℕ} (i : Fin r) (b : Bool) : Equiv.Perm (Fin r → DepthCount.Bits) where
  toFun t := Function.update t i (invert b (t i))
  invFun t := Function.update t i (invert b (t i))
  left_inv t := by simp [invert_inv]
  right_inv t := by simp [invert_inv]

private theorem flip_same {r : ℕ} (i : Fin r) (b : Bool) (t : Fin r → DepthCount.Bits) :
    choose b (flip i b t i) = !(choose b (t i)) := by
  cases b <;> simp [flip,choose,invert]

private theorem flip_other {r : ℕ} {i j : Fin r} {b b' : Bool} (h : j = i → b' ≠ b)
    (t : Fin r → DepthCount.Bits) :
    choose b' (flip i b t j) = choose b' (t j) := by
  by_cases he : j = i
  · subst j
    have hb := h rfl
    cases b' <;> cases b <;> simp_all [flip,choose,invert]
  · simp [flip,Function.update_of_ne he]

variable {r : ℕ} {C : Labels}

def extend (π : ↥C ≃ Fin r) (t : Fin r → DepthCount.Bits) (c : Point) : DepthCount.Bits :=
  if hc : c ∈ C then t (π ⟨c,hc⟩) else (false,false)

theorem uniform (r : ℕ) : ∑ _ : Fin r → DepthCount.Bits, (1/4:ℝ)^r = 1 := by
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, DepthCount.Bits,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow, ← mul_pow]
  norm_num


theorem tile_fair (h : facing m n) (g : IsLayer W m es)
    (π : ↥(W.image (cell m n)) ≃ Fin r) :
    FairCoins es (fun _ : Fin r → DepthCount.Bits => (1/4:ℝ)^r)
      (fun t => assign m n (extend π t)) := by
  refine ⟨fun _ => by positivity, uniform r, ?_⟩
  intro e he
  have hb := g.mem.mp he
  have hc := mem_image_of_mem (cell m n) (mem_bonds.mp hb).1
  refine ⟨flip (π ⟨_,hc⟩) (high n e.1), fun _ => rfl, ?_, ?_⟩
  · intro k
    simp only [assign,extend,dif_pos hc,flip_same]
  · intro k f hf hne
    have hf' := g.mem.mp hf
    have hd := mem_image_of_mem (cell m n) (mem_bonds.mp hf').1
    simp only [assign,extend,dif_pos hd]
    apply flip_other
    intro hij hside
    exact hne (key_injective h hf' hb
      (Prod.ext (congrArg Subtype.val (π.injective hij)) hside))

theorem reindex {α : Type*} [AddCommMonoid α] (π : ↥C ≃ Fin r) (f : Point → α) :
    ∑ i, f (π.symm i) = ∑ c ∈ C, f c := by
  rw [← sum_coe_sort C f]
  exact Equiv.sum_comp π.symm (fun c => f c)

theorem signed_reindex (h : facing m n) (g : IsLayer W m es) (hv : V ⊆ W)
    (π : ↥(W.image (cell m n)) ≃ Fin r) (S : Labels) (t : Fin r → DepthCount.Bits)
    (sign : Bool) :
    (∑ i, ((connector m n W V S (π.symm i)).gain sign (t i):ℝ)) =
      delta V S n sign (run es (assign m n (extend π t)) S) := by
  rw [← signed_gain h g hv S (extend π t) sign, ← reindex π]
  apply sum_congr rfl
  intro i _
  simp only [extend,dif_pos (π.symm i).property,Subtype.coe_eta,Equiv.apply_symm_apply]


/-- Exact distributional realization of the perpendicular change, with
either sign and any smaller monitored region. -/
theorem perpendicular {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {coin : Ω → Edge → Bool}
    (h : facing m n) (g : IsLayer W m es) (hv : V ⊆ W) (hf : FairCoins es w coin)
    (S : Labels) (sign : Bool) :
    Perpendicular w (fun k => delta V S n sign (run es (coin k) S)) (charge es S) := by
  let R := W.image (cell m n)
  let π : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  refine ⟨R.card,fun i => connector m n W V S (π.symm i),sign,
    fun _ => valid hv m n S _,?_,?_⟩
  · rw [reindex π (fun c => (connector m n W V S c).charge), charge_sum h, charge, g.all]
    rfl
  · intro f
    have he := hf.same (tile_fair h g π) g.serial (fun T => f (delta V S n sign T)) S
    rw [he]
    exact sum_congr rfl fun t _ => by rw [signed_reindex h g hv π S t sign]

end Tile
end
end Paper.DepthProof
