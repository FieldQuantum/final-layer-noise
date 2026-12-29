import Unconditional.DepthThreshold
import Unconditional.SingleSiteBridge
import Unconditional.Chain

/-! Concrete row-major sequential sampler and `RegionalSite` bridge (SM Sec. VI.D–VII.A):
1. Conditional expectation and exact Walsh-pair covariance identity linking `History`
   covariances to `pairMean` and `PairRecords`.
2. `residErr_regionalHistory`: bounds the expected residual of an arbitrary unread-block
   set `P` (with distinct first coordinates) via `concrete_layerBoxes`.
3. Row-major ordering `rowMajor L`, exact retained marginal vs. width-`w` windowed
   sequential law `winLaw`, and `PrefixChange` hybrid chain.
4. `rowSampler_regionalSite`: discharges `RegionalSite` at every site (upper-half future
   unread blocks and lower-half past block-rows with independent uniform representative
   selection and single-site deletion). -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

/-! ### 1. Marginal Born law, conditional expectation, and Walsh-pair covariance -/

theorem marginalBorn_eq_sum_bits {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d)
    (y : ↥Y → Bool) :
    marginalBorn Y u y =
      ∑ x : Site L → Bool, if ∀ i : ↥Y, x i.1 = y i then circuitBorn u x else 0 := by
  let eB : (Site L → Bool) ≃ Config (Site L) :=
    Equiv.piCongrRight fun _ => bitQubitEquiv
  rw [marginalBorn, ← Equiv.sum_comp eB]
  refine sum_congr rfl fun x _ => ?_
  have hiff : (∀ i : ↥Y, qubitToBit (eB x i.1) = y i) ↔ (∀ i : ↥Y, x i.1 = y i) :=
    forall_congr' fun i => by simp [eB, bitQubitEquiv, qubitToBit, bitToQubit]; cases x i.1 <;> rfl
  simp only [hiff]
  split_ifs
  · rfl
  · rfl

theorem marginalBorn_empty {L d : ℕ} (u : CircuitSpace L d) (y : ↥(∅ : Finset (Site L)) → Bool) :
    marginalBorn ∅ u y = 1 := by
  rw [marginalBorn_eq_sum_bits]
  simpa using circuitBorn_sum_one u

theorem marginalBorn_le_one {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d)
    (y : ↥Y → Bool) : marginalBorn Y u y ≤ 1 := by
  rw [← marginalBorn_sum_one Y u]
  exact single_le_sum (fun z _ => marginalBorn_nonneg Y u z) (mem_univ y)

theorem walsh_marginalBorn {L d : ℕ} (Y : Finset (Site L)) (u : CircuitSpace L d)
    (S : Finset ↥Y) :
    walsh (marginalBorn Y u) S = walsh (circuitBorn u) (S.image Subtype.val) := by
  simp only [walsh, marginalBorn_eq_sum_bits, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (fun i : ↥Y => x i.1)]
  · simp only [eq_self_iff_true, implies_true, ↓reduceIte]
    congr 1
    unfold character; rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
  · intro y _ hne
    rw [if_neg (fun h => hne (funext fun i => (h i).symm)), zero_mul]
  · intro h; exact absurd (mem_univ _) h

theorem marginalBorn_localMoments {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (Y : Finset (Site L)) (u : CircuitSpace L d) :
    LocalMoments (fun i : ↥Y => siteBlock L d i.1) (walsh (marginalBorn Y u)) := by
  intro S T hsep
  rw [walsh_marginalBorn, walsh_marginalBorn, walsh_marginalBorn, Finset.image_union]
  refine circuitWalsh_block_localMoments hd hL u _ _ fun a ha b hb => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  exact hsep i hi j hj

/-- Empirical conditional expectation of `X` given the partition induced by `F` (0 on null cells). -/
def condMean {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (p : Ω → ℝ) (F : Ω → T) (X : Ω → ℝ) (x : Ω) : ℝ :=
  let den := ∑ y, if F y = F x then p y else 0
  if den = 0 then 0 else (∑ y, if F y = F x then p y * X y else 0) / den

theorem given_condMean {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (F : Ω → T) (X : Ω → ℝ) :
    given p F X (condMean p F X) := by
  refine ⟨fun x y h => by simp only [condMean, h], fun f hf => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := univ.image F)
    (fun x _ => mem_image_of_mem F (mem_univ x))]
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨x₀, _, rfl⟩ := mem_image.mp ht
  have hconst : ∀ x ∈ univ.filter (fun y => F y = F x₀),
      p x * ((X x - condMean p F X x) * f x) =
      (p x * X x - p x * condMean p F X x₀) * f x₀ := fun x hx => by
    have hfx : F x = F x₀ := (mem_filter.mp hx).2
    rw [hf x x₀ hfx, show condMean p F X x = condMean p F X x₀ by simp only [condMean, hfx]]
    ring
  rw [sum_congr rfl hconst, ← Finset.sum_mul, sum_sub_distrib, ← Finset.sum_mul]
  let den := ∑ y, if F y = F x₀ then p y else 0
  have hden_eq : (∑ x ∈ univ.filter (fun y => F y = F x₀), p x) = den := by
    simp [den, Finset.sum_filter]
  have hnum_eq : (∑ x ∈ univ.filter (fun y => F y = F x₀), p x * X x) =
      ∑ y, if F y = F x₀ then p y * X y else 0 := by
    simp [Finset.sum_filter]
  rw [hden_eq, hnum_eq]
  by_cases h0 : den = 0
  · have hpx0 : ∀ y, F y = F x₀ → p y = 0 := fun y hy => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => by
        split_ifs; exact hp z; exact le_rfl).mp h0 y (mem_univ y)
      simpa [hy] using this
    have hnum0 : (∑ y, if F y = F x₀ then p y * X y else 0) = 0 :=
      sum_eq_zero fun y _ => by split_ifs with hy; rw [hpx0 y hy, zero_mul]; rfl
    rw [h0, hnum0]; ring
  · have hcm : condMean p F X x₀ = (∑ y, if F y = F x₀ then p y * X y else 0) / den := by
      simp only [condMean, den, if_neg h0]
    rw [hcm, mul_div_cancel₀ _ h0, sub_self, zero_mul]

/-- Mask a bitstring to a finite set `S` (padding outside `S` with `false`). -/
def maskBits {L : ℕ} (S : Finset (Site L)) (x : Site L → Bool) : Site L → Bool :=
  fun v => if v ∈ S then x v else false

theorem maskBits_eq_iff {L : ℕ} (S : Finset (Site L)) (x y : Site L → Bool) :
    maskBits S x = maskBits S y ↔ ∀ v ∈ S, x v = y v := by
  constructor
  · intro h v hv
    have := congrFun h v; simpa [maskBits, hv] using this
  · intro h; funext v; simp only [maskBits]; split_ifs with hv; exact h v hv; rfl

theorem residErr_eq_condMean_diff {L d : ℕ} (i_tgt : Site L) (B R : Finset (Site L))
    (u : CircuitSpace L d) :
    let X : (Site L → Bool) → ℝ := fun x => signBit (x i_tgt)
    let M0 := condMean (circuitBorn u) (maskBits B) X
    let Mm := condMean (circuitBorn u) (maskBits (B ∪ R)) X
    residErr i_tgt B R ∅ u = ∑ x : Site L → Bool, circuitBorn u x * |Mm x - M0 x| := by
  intro X M0 Mm
  rw [residErr_empty_eq]
  have hM0_eq : ∀ x : Site L → Bool, M0 x = windowMean i_tgt B u (fun j => x j.1) := by
    intro x
    have hiff : ∀ y : Site L → Bool, maskBits B y = maskBits B x ↔ ∀ j : ↥B, y j.1 = x j.1 :=
      fun y => (maskBits_eq_iff B y x).trans ⟨fun h j => h j.1 j.2, fun h v hv => h ⟨v, hv⟩⟩
    have hden : (∑ y : Site L → Bool, if maskBits B y = maskBits B x then circuitBorn u y else 0) =
        marginalBorn B u (fun j => x j.1) := by
      rw [marginalBorn_eq_sum_bits]; exact sum_congr rfl fun y _ => by simp only [hiff y]
    have hnum : (∑ y : Site L → Bool,
          if maskBits B y = maskBits B x then circuitBorn u y * X y else 0) =
        ∑ y : Site L → Bool,
          if ∀ j : ↥B, y j.1 = x j.1 then circuitBorn u y * signBit (y i_tgt) else 0 :=
      sum_congr rfl fun y _ => by simp only [hiff y, X]
    simp only [M0, condMean, windowMean, hden, hnum]
  have hrhs_split : (∑ x : Site L → Bool, circuitBorn u x * |Mm x - M0 x|) =
      ∑ zB : ↥B → Bool, ∑ zR : ↥R → Bool, ∑ x : Site L → Bool,
        if (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)
        then circuitBorn u x * |Mm x - M0 x| else 0 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (univ : Finset (↥R → Bool)))]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun j : ↥B => x j.1)]
    · rw [Finset.sum_eq_single (fun j : ↥R => x j.1)]
      · simp
      · intro zR _ hne; exact if_neg fun h => hne (funext fun j => (h.2 j).symm)
      · intro h; exact absurd (mem_univ _) h
    · intro zB _ hne; exact sum_eq_zero fun zR _ => if_neg fun h => hne (funext fun j => (h.1 j).symm)
    · intro h; exact absurd (mem_univ _) h
  rw [hrhs_split]
  refine sum_congr rfl fun zB _ => sum_congr rfl fun zR _ => ?_
  by_cases hex : ∃ x₀ : Site L → Bool, (∀ j : ↥B, x₀ j.1 = zB j) ∧ (∀ j : ↥R, x₀ j.1 = zR j)
  · obtain ⟨x₀, hxB, hxR⟩ := hex
    have hfib : ∀ x : Site L → Bool,
        ((∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)) ↔
          maskBits (B ∪ R) x = maskBits (B ∪ R) x₀ := fun x => by
      rw [maskBits_eq_iff]; constructor
      · rintro ⟨h1, h2⟩ v hv
        rcases mem_union.mp hv with hvB | hvR
        · exact (h1 ⟨v, hvB⟩).trans (hxB ⟨v, hvB⟩).symm
        · exact (h2 ⟨v, hvR⟩).trans (hxR ⟨v, hvR⟩).symm
      · intro h; exact ⟨fun j => (h j.1 (mem_union_left R j.2)).trans (hxB j),
          fun j => (h j.1 (mem_union_right B j.2)).trans (hxR j)⟩
    have hM0_x₀ : M0 x₀ = windowMean i_tgt B u zB := by
      rw [hM0_eq]; congr 1; funext j; exact hxB j
    have hconst : (∑ x : Site L → Bool,
          if (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)
          then circuitBorn u x * |Mm x - M0 x| else 0) =
        (∑ x : Site L → Bool,
          if maskBits (B ∪ R) x = maskBits (B ∪ R) x₀ then circuitBorn u x else 0) *
          |Mm x₀ - windowMean i_tgt B u zB| := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)
      · have hmx := (hfib x).mp hx
        have hmB : maskBits B x = maskBits B x₀ := (maskBits_eq_iff B x x₀).mpr fun v hv =>
          (hx.1 ⟨v, hv⟩).trans (hxB ⟨v, hv⟩).symm
        rw [if_pos hx, if_pos hmx, show Mm x = Mm x₀ by simp only [Mm, condMean, hmx],
          show M0 x = M0 x₀ by simp only [M0, condMean, hmB], hM0_x₀]
      · rw [if_neg hx, if_neg (mt (hfib x).mpr hx), zero_mul]
    rw [hconst]
    let den := ∑ x : Site L → Bool,
      if maskBits (B ∪ R) x = maskBits (B ∪ R) x₀ then circuitBorn u x else 0
    have hden_nn : 0 ≤ den := sum_nonneg fun x _ => by split_ifs; exact circuitBorn_nonneg u x; exact le_rfl
    have hlhs : residEntry i_tgt B R u zB zR =
        (∑ x : Site L → Bool,
          if maskBits (B ∪ R) x = maskBits (B ∪ R) x₀ then circuitBorn u x * X x else 0) -
        den * windowMean i_tgt B u zB := by
      simp only [residEntry, den, Finset.sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : (∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)
      · rw [if_pos hx, if_pos ((hfib x).mp hx), if_pos ((hfib x).mp hx)]; simp only [X]; ring
      · rw [if_neg hx, if_neg (mt (hfib x).mpr hx), if_neg (mt (hfib x).mpr hx)]; ring
    rw [hlhs, show (∑ x, if maskBits (B ∪ R) x = maskBits (B ∪ R) x₀ then circuitBorn u x else 0) *
        |Mm x₀ - windowMean i_tgt B u zB| = |den| * |Mm x₀ - windowMean i_tgt B u zB| by
        rw [abs_of_nonneg hden_nn], ← abs_mul, mul_sub]
    congr 1
    by_cases h0 : den = 0
    · have hpx0 : ∀ x, maskBits (B ∪ R) x = maskBits (B ∪ R) x₀ → circuitBorn u x = 0 := fun x hx => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
          split_ifs; exact circuitBorn_nonneg u y; exact le_rfl).mp h0 x (mem_univ x)
        simpa [hx] using this
      have hnum0 : (∑ x, if maskBits (B ∪ R) x = maskBits (B ∪ R) x₀
          then circuitBorn u x * X x else 0) = 0 :=
        sum_eq_zero fun x _ => by split_ifs with hx; rw [hpx0 x hx, zero_mul]; rfl
      rw [hnum0, h0]; ring
    · have hMm : Mm x₀ = (∑ x, if maskBits (B ∪ R) x = maskBits (B ∪ R) x₀
          then circuitBorn u x * X x else 0) / den := by
        simp only [Mm, condMean, den, if_neg h0]
      rw [hMm, mul_div_cancel₀ _ h0]
  · push_neg at hex
    have hnone : ∀ x : Site L → Bool, ¬ ((∀ j : ↥B, x j.1 = zB j) ∧ (∀ j : ↥R, x j.1 = zR j)) :=
      fun x h => by obtain ⟨j, hj⟩ := hex x h.1; exact hj (h.2 j)
    simp only [residEntry, hnone, ↓reduceIte, sum_const_zero, abs_zero]

private theorem mass_abs_spinCov_scale {c a b c' d' : ℝ} (hc : 0 < c) :
    mass (c * a) (c * b) (c * c') (c * d') * |spinCov (c * a) (c * b) (c * c') (c * d')| =
      c * (mass a b c' d' * |spinCov a b c' d'|) := by
  rw [weighted_cov, weighted_cov]
  have hm : mass (c * a) (c * b) (c * c') (c * d') = c * mass a b c' d' := by
    simp only [mass]; ring
  have hd : det4 (c * a) (c * b) (c * c') (c * d') = (c * c) * det4 a b c' d' := by
    simp only [det4]; ring
  rw [hm, hd, abs_mul, abs_of_pos (mul_pos hc hc)]
  have hc0 : c ≠ 0 := hc.ne'
  by_cases hm0 : mass a b c' d' = 0
  · rw [hm0, mul_zero, div_zero, div_zero, mul_zero]
  · field_simp; ring

private theorem mass_abs_spinCov_swap_row (a b c d : ℝ) :
    mass c d a b * |spinCov c d a b| = mass a b c d * |spinCov a b c d| := by
  rw [weighted_cov, weighted_cov]
  have hm : mass c d a b = mass a b c d := by simp only [mass]; ring
  have hd : det4 c d a b = -det4 a b c d := by simp only [det4]; ring
  rw [hm, hd, abs_neg]

private theorem mass_abs_spinCov_swap_col (a b c d : ℝ) :
    mass b a d c * |spinCov b a d c| = mass a b c d * |spinCov a b c d| := by
  rw [weighted_cov, weighted_cov]
  have hm : mass b a d c = mass a b c d := by simp only [mass]; ring
  have hd : det4 b a d c = -det4 a b c d := by simp only [det4]; ring
  rw [hm, hd, abs_neg]

private theorem cellEntries_cov_eq_condMean {L d : ℕ}
    (i_tgt r_tgt : Site L) (S : Finset (Site L))
    (hir : i_tgt ≠ r_tgt) (hiS : i_tgt ∉ S) (hrS : r_tgt ∉ S)
    (u : CircuitSpace L d) :
    let Y : Finset (Site L) := insert i_tgt (insert r_tgt S)
    let i₀ : ↥Y := ⟨i_tgt, mem_insert_self _ _⟩
    let j₀ : ↥Y := ⟨r_tgt, mem_insert_of_mem (mem_insert_self _ _)⟩
    let X : (Site L → Bool) → ℝ := fun x => signBit (x i_tgt)
    let Z : (Site L → Bool) → ℝ := fun x => signBit (x r_tgt)
    let M := condMean (circuitBorn u) (maskBits S) X
    let C := condMean (circuitBorn u) (maskBits S) (fun x => (X x - M x) * Z x)
    (∑ x : Site L → Bool, circuitBorn u x * |C x|) =
      ∫ z, cellEntries (fun q : CircuitSpace L d × (↥Y → Bool) => marginalBorn Y q.1)
        Prod.snd i₀ j₀ mass (u, z) *
        |cellEntries (fun q : CircuitSpace L d × (↥Y → Bool) => marginalBorn Y q.1)
        Prod.snd i₀ j₀ spinCov (u, z)| ∂uniformBits ↥Y := by
  intro Y i₀ j₀ X Z M C
  rw [integral_uniformBits]
  have hij : i₀ ≠ j₀ := fun h => hir (congrArg Subtype.val h)
  let eqvY : (↥S → Bool) × Bool × Bool ≃ (↥Y → Bool) :=
    { toFun := fun ⟨zS, bi, br⟩ v =>
        if v.1 = i_tgt then bi else if h : v.1 ∈ S then zS ⟨v.1, h⟩ else br
      invFun := fun z => (fun v => z ⟨v.1, mem_insert_of_mem (mem_insert_of_mem v.2)⟩, z i₀, z j₀)
      left_inv := fun ⟨zS, bi, br⟩ => by
        refine Prod.ext (funext fun v => ?_) (Prod.ext ?_ ?_)
        · have hvi : v.1 ≠ i_tgt := fun h => hiS (h ▸ v.2)
          simp [hvi, v.2]
        · simp [i₀]
        · simp [j₀, hir.symm, hrS]
      right_inv := fun z => funext fun ⟨v, hv⟩ => by
        rcases mem_insert.mp hv with rfl | hv'
        · simp [i₀]
        · rcases mem_insert.mp hv' with rfl | hvS
          · simp [j₀, hir.symm, hrS]
          · have hvi : v ≠ i_tgt := fun h => hiS (h ▸ hvS)
            simp [hvi, hvS] }
  let mkZ (zS : ↥S → Bool) (bi br : Bool) : ↥Y → Bool := eqvY (zS, bi, br)
  have hscale_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ↥Y / 4 := by positivity
  have hcell_eq : ∀ (zS : ↥S → Bool) (bi br : Bool),
      let z := mkZ zS bi br
      let p00 := marginalBorn Y u (mkZ zS false false)
      let p01 := marginalBorn Y u (mkZ zS false true)
      let p10 := marginalBorn Y u (mkZ zS true false)
      let p11 := marginalBorn Y u (mkZ zS true true)
      mass (entry (marginalBorn Y u) z)
           (entry (marginalBorn Y u) (invertBit z j₀))
           (entry (marginalBorn Y u) (invertBit z i₀))
           (entry (marginalBorn Y u) (invertBit (invertBit z i₀) j₀)) *
      |spinCov (entry (marginalBorn Y u) z)
           (entry (marginalBorn Y u) (invertBit z j₀))
           (entry (marginalBorn Y u) (invertBit z i₀))
           (entry (marginalBorn Y u) (invertBit (invertBit z i₀) j₀))| =
      ((2 : ℝ) ^ Fintype.card ↥Y / 4) * (mass p00 p01 p10 p11 * |spinCov p00 p01 p10 p11|) := by
    intro zS bi br z p00 p01 p10 p11
    have hinv_j : ∀ a b : Bool, invertBit (mkZ zS a b) j₀ = mkZ zS a (!b) := fun a b =>
      eqvY.symm.injective (by
        refine Prod.ext (funext fun v => ?_) (Prod.ext ?_ ?_)
        · have hvj : (⟨v.1, mem_insert_of_mem (mem_insert_of_mem v.2)⟩ : ↥Y) ≠ j₀ :=
            fun h => hrS (by have hv : v.1 = r_tgt := congrArg Subtype.val h; exact hv ▸ v.2)
          have hvi : v.1 ≠ i_tgt := fun h => hiS (h ▸ v.2)
          simp [eqvY, mkZ, invertBit, Function.update_of_ne hvj, hvi, v.2]
        · simp [eqvY, mkZ, invertBit, Function.update_of_ne hij, i₀]
        · simp [eqvY, mkZ, invertBit, j₀, hir.symm, hrS])
    have hinv_i : ∀ a b : Bool, invertBit (mkZ zS a b) i₀ = mkZ zS (!a) b := fun a b =>
      eqvY.symm.injective (by
        refine Prod.ext (funext fun v => ?_) (Prod.ext ?_ ?_)
        · have hvi : (⟨v.1, mem_insert_of_mem (mem_insert_of_mem v.2)⟩ : ↥Y) ≠ i₀ :=
            fun h => hiS (by have hv : v.1 = i_tgt := congrArg Subtype.val h; exact hv ▸ v.2)
          have hvi' : v.1 ≠ i_tgt := fun h => hiS (h ▸ v.2)
          simp [eqvY, mkZ, invertBit, Function.update_of_ne hvi, hvi', v.2]
        · simp [eqvY, mkZ, invertBit, i₀]
        · simp [eqvY, mkZ, invertBit, Function.update_of_ne hij.symm, j₀, hir.symm, hrS])
    simp only [entry, mul_div_right_comm, mass_abs_spinCov_scale hscale_pos]
    congr 1
    dsimp only [z]
    rw [hinv_j, hinv_i, hinv_j]
    cases bi <;> cases br
    · rfl
    · exact mass_abs_spinCov_swap_col p00 p01 p10 p11
    · exact mass_abs_spinCov_swap_row p00 p01 p10 p11
    · exact (mass_abs_spinCov_swap_col p10 p11 p00 p01).trans (mass_abs_spinCov_swap_row p00 p01 p10 p11)
  have hRHS : (∑ z : ↥Y → Bool,
        cellEntries (fun q : CircuitSpace L d × (↥Y → Bool) => marginalBorn Y q.1)
          Prod.snd i₀ j₀ mass (u, z) *
        |cellEntries (fun q : CircuitSpace L d × (↥Y → Bool) => marginalBorn Y q.1)
          Prod.snd i₀ j₀ spinCov (u, z)|) / (2 : ℝ) ^ Fintype.card ↥Y =
      ∑ zS : ↥S → Bool,
        mass (marginalBorn Y u (mkZ zS false false)) (marginalBorn Y u (mkZ zS false true))
             (marginalBorn Y u (mkZ zS true false)) (marginalBorn Y u (mkZ zS true true)) *
        |spinCov (marginalBorn Y u (mkZ zS false false)) (marginalBorn Y u (mkZ zS false true))
             (marginalBorn Y u (mkZ zS true false)) (marginalBorn Y u (mkZ zS true true))| := by
    rw [← Equiv.sum_comp eqvY, Fintype.sum_prod_type]
    simp only [cellEntries, Fintype.sum_prod_type, Fintype.sum_bool]
    have hterm : ∀ zS : ↥S → Bool,
        (mass (entry (marginalBorn Y u) (mkZ zS true true))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true true) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true true) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS true true) i₀) j₀)) *
         |spinCov (entry (marginalBorn Y u) (mkZ zS true true))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true true) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true true) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS true true) i₀) j₀))| +
         mass (entry (marginalBorn Y u) (mkZ zS true false))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true false) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true false) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS true false) i₀) j₀)) *
         |spinCov (entry (marginalBorn Y u) (mkZ zS true false))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true false) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS true false) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS true false) i₀) j₀))|) +
        (mass (entry (marginalBorn Y u) (mkZ zS false true))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false true) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false true) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS false true) i₀) j₀)) *
         |spinCov (entry (marginalBorn Y u) (mkZ zS false true))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false true) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false true) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS false true) i₀) j₀))| +
         mass (entry (marginalBorn Y u) (mkZ zS false false))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false false) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false false) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS false false) i₀) j₀)) *
         |spinCov (entry (marginalBorn Y u) (mkZ zS false false))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false false) j₀))
              (entry (marginalBorn Y u) (invertBit (mkZ zS false false) i₀))
              (entry (marginalBorn Y u) (invertBit (invertBit (mkZ zS false false) i₀) j₀))|) =
        (2 : ℝ) ^ Fintype.card ↥Y *
          (mass (marginalBorn Y u (mkZ zS false false)) (marginalBorn Y u (mkZ zS false true))
                (marginalBorn Y u (mkZ zS true false)) (marginalBorn Y u (mkZ zS true true)) *
           |spinCov (marginalBorn Y u (mkZ zS false false)) (marginalBorn Y u (mkZ zS false true))
                (marginalBorn Y u (mkZ zS true false)) (marginalBorn Y u (mkZ zS true true))|) := by
      intro zS
      rw [hcell_eq zS true true, hcell_eq zS true false, hcell_eq zS false true, hcell_eq zS false false]
      ring
    rw [sum_congr rfl fun zS _ => hterm zS, ← Finset.mul_sum, mul_div_cancel_left₀ _ (by positivity)]
  rw [hRHS]
  -- Partition LHS by `zS : ↥S → Bool`
  have hLHS : (∑ x : Site L → Bool, circuitBorn u x * |C x|) =
      ∑ zS : ↥S → Bool, ∑ x : Site L → Bool,
        if ∀ v : ↥S, x v.1 = zS v then circuitBorn u x * |C x| else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun v : ↥S => x v.1)]
    · simp
    · intro zS _ hne; exact if_neg fun h => hne (funext fun v => (h v).symm)
    · intro h; exact absurd (mem_univ _) h
  rw [hLHS]
  refine sum_congr rfl fun zS _ => ?_
  let x₀ : Site L → Bool := fun v => if h : v ∈ S then zS ⟨v, h⟩ else false
  have hx₀ : ∀ v : ↥S, x₀ v.1 = zS v := fun v => by simp [x₀, v.2]
  have hfib : ∀ x : Site L → Bool, (∀ v : ↥S, x v.1 = zS v) ↔ maskBits S x = maskBits S x₀ :=
    fun x => by rw [maskBits_eq_iff]; exact ⟨fun h v hv => (h ⟨v, hv⟩).trans (hx₀ ⟨v, hv⟩).symm,
      fun h v => (h v.1 v.2).trans (hx₀ v)⟩
  have hmom : ∀ (f : Bool → Bool → ℝ),
      (∑ x : Site L → Bool, if maskBits S x = maskBits S x₀
        then circuitBorn u x * f (x i_tgt) (x r_tgt) else 0) =
      marginalBorn Y u (mkZ zS false false) * f false false +
      marginalBorn Y u (mkZ zS false true) * f false true +
      marginalBorn Y u (mkZ zS true false) * f true false +
      marginalBorn Y u (mkZ zS true true) * f true true := by
    intro f
    have hp_iff : ∀ (x : Site L → Bool) (bi br : Bool),
        (∀ v : ↥Y, x v.1 = mkZ zS bi br v) ↔
          (maskBits S x = maskBits S x₀ ∧ x i_tgt = bi ∧ x r_tgt = br) := fun x bi br => by
      rw [← hfib x]; constructor
      · intro h
        exact ⟨fun v => by
            have := h ⟨v.1, mem_insert_of_mem (mem_insert_of_mem v.2)⟩
            have hvi : v.1 ≠ i_tgt := fun he => hiS (he ▸ v.2)
            simpa [mkZ, eqvY, hvi, v.2] using this,
          by simpa [mkZ, eqvY, i₀] using h i₀,
          by simpa [mkZ, eqvY, j₀, hir.symm, hrS] using h j₀⟩
      · rintro ⟨hS, hi, hr⟩ ⟨v, hv⟩
        rcases mem_insert.mp hv with rfl | hv'
        · simpa [mkZ, eqvY] using hi
        · rcases mem_insert.mp hv' with rfl | hvS
          · simpa [mkZ, eqvY, hir.symm, hrS] using hr
          · have hvi : v ≠ i_tgt := fun he => hiS (he ▸ hvS)
            simpa [mkZ, eqvY, hvi, hvS] using hS ⟨v, hvS⟩
    simp only [marginalBorn_eq_sum_bits, Finset.sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [hp_iff]
    cases hx1 : x i_tgt <;> cases hx2 : x r_tgt <;>
      by_cases hm : maskBits S x = maskBits S x₀ <;> simp [hm]
  set p00 := marginalBorn Y u (mkZ zS false false)
  set p01 := marginalBorn Y u (mkZ zS false true)
  set p10 := marginalBorn Y u (mkZ zS true false)
  set p11 := marginalBorn Y u (mkZ zS true true)
  have hden : (∑ x : Site L → Bool, if maskBits S x = maskBits S x₀ then circuitBorn u x else 0) =
      mass p00 p01 p10 p11 := by
    simpa [mass] using hmom (fun _ _ => 1)
  have hconst : (∑ x : Site L → Bool,
        if ∀ v : ↥S, x v.1 = zS v then circuitBorn u x * |C x| else 0) =
      mass p00 p01 p10 p11 * |C x₀| := by
    rw [← hden, Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ v : ↥S, x v.1 = zS v
    · have hmx := (hfib x).mp hx
      rw [if_pos hx, if_pos hmx, show C x = C x₀ by simp only [C, condMean, hmx]]
    · rw [if_neg hx, if_neg (mt (hfib x).mpr hx), zero_mul]
  rw [hconst]
  by_cases hm0 : mass p00 p01 p10 p11 = 0
  · rw [hm0, zero_mul, zero_mul]
  · congr 1
    have hX : (∑ x : Site L → Bool,
          if maskBits S x = maskBits S x₀ then circuitBorn u x * X x else 0) =
        p00 + p01 - p10 - p11 := by
      have := hmom (fun a _ => signBit a)
      simp only [signBit, Bool.false_eq_true, ↓reduceIte] at this; dsimp only [X, signBit]; linarith only [this]
    have hZ : (∑ x : Site L → Bool,
          if maskBits S x = maskBits S x₀ then circuitBorn u x * Z x else 0) =
        p00 - p01 + p10 - p11 := by
      have := hmom (fun _ b => signBit b)
      simp only [signBit, Bool.false_eq_true, ↓reduceIte] at this; dsimp only [Z, signBit]; linarith only [this]
    have hXZ : (∑ x : Site L → Bool,
          if maskBits S x = maskBits S x₀ then circuitBorn u x * (X x * Z x) else 0) =
        p00 - p01 - p10 + p11 := by
      have := hmom (fun a b => signBit a * signBit b)
      simp only [signBit, Bool.false_eq_true, ↓reduceIte] at this; dsimp only [X, Z, signBit]; linarith only [this]
    have hMx₀ : M x₀ = (p00 + p01 - p10 - p11) / mass p00 p01 p10 p11 := by
      simp only [M, condMean, hden, if_neg hm0, hX]
    have hnum : (∑ x : Site L → Bool,
          if maskBits S x = maskBits S x₀ then circuitBorn u x * ((X x - M x) * Z x) else 0) =
        (p00 - p01 - p10 + p11) - M x₀ * (p00 - p01 + p10 - p11) := by
      rw [← hXZ, ← hZ, Finset.mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hmx : maskBits S x = maskBits S x₀
      · rw [if_pos hmx, if_pos hmx, if_pos hmx, show M x = M x₀ by simp only [M, condMean, hmx]]
        ring
      · rw [if_neg hmx, if_neg hmx, if_neg hmx]; ring
    simp only [C, condMean, hden, if_neg hm0, hnum, hMx₀, spinCov, sub_div]
    congr 1; ring

private theorem cellEntries_mass_props {L d : ℕ} (Y : Finset (Site L)) (i₀ j₀ : ↥Y) :
    let ν := (circuitMeasure L d).prod (uniformBits ↥Y)
    let p : CircuitSpace L d × (↥Y → Bool) → (↥Y → Bool) → ℝ := fun q => marginalBorn Y q.1
    Integrable (cellEntries p Prod.snd i₀ j₀ mass) ν ∧
      (∫ q, cellEntries p Prod.snd i₀ j₀ mass q ∂ν) = 1 := by
  intro ν p
  have hmeas_entry : ∀ (f : (↥Y → Bool) → (↥Y → Bool)),
      Measurable (fun q : CircuitSpace L d × (↥Y → Bool) => entry (marginalBorn Y q.1) (f q.2)) := by
    intro f
    have heq : (fun q : CircuitSpace L d × (↥Y → Bool) => entry (marginalBorn Y q.1) (f q.2)) =
        fun q => ∑ z : ↥Y → Bool, if f q.2 = z then entry (marginalBorn Y q.1) z else 0 := by
      funext q; simp
    rw [heq]
    refine Finset.measurable_sum _ fun z _ => Measurable.ite ?_ ?_ measurable_const
    · have hS : MeasurableSet {y : ↥Y → Bool | f y = z} := MeasurableSet.of_discrete
      exact hS.preimage measurable_snd
    · exact ((measurable_const.mul ((marginalBorn_continuous Y z).measurable.comp measurable_fst)).div_const _)
  have hmeas : Measurable (cellEntries p Prod.snd i₀ j₀ mass) :=
    (((hmeas_entry id).add (hmeas_entry (fun z => invertBit z j₀))).add
      (hmeas_entry (fun z => invertBit z i₀))).add
      (hmeas_entry (fun z => invertBit (invertBit z i₀) j₀))
  have hbd : ∀ q, |cellEntries p Prod.snd i₀ j₀ mass q| ≤ (2 : ℝ) ^ Fintype.card ↥Y := by
    intro ⟨u, z⟩
    have he : ∀ y, 0 ≤ entry (marginalBorn Y u) y ∧ entry (marginalBorn Y u) y ≤ (2 : ℝ) ^ Fintype.card ↥Y / 4 :=
      fun y => ⟨div_nonneg (mul_nonneg (by positivity) (marginalBorn_nonneg Y u y)) (by norm_num),
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (marginalBorn_le_one Y u y)) (by norm_num)⟩
    have hnn : 0 ≤ cellEntries p Prod.snd i₀ j₀ mass (u, z) := by
      unfold cellEntries mass
      linarith [(he z).1, (he (invertBit z j₀)).1, (he (invertBit z i₀)).1,
        (he (invertBit (invertBit z i₀) j₀)).1]
    rw [abs_of_nonneg hnn]
    unfold cellEntries mass
    linarith [(he z).2, (he (invertBit z j₀)).2, (he (invertBit z i₀)).2,
      (he (invertBit (invertBit z i₀) j₀)).2]
  have hint : Integrable (cellEntries p Prod.snd i₀ j₀ mass) ν := bounded_int hmeas hbd
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have hinv_inv : ∀ (k : ↥Y) (z : ↥Y → Bool), invertBit (invertBit z k) k = z := fun k z => by
    funext v; by_cases h : v = k
    · subst h; simp [invertBit]
    · simp [invertBit, h]
  have hinner : ∀ u : CircuitSpace L d,
      (∫ z : ↥Y → Bool, cellEntries p Prod.snd i₀ j₀ mass (u, z) ∂uniformBits ↥Y) = 1 := by
    intro u
    rw [integral_uniformBits]
    simp only [cellEntries, mass, sum_add_distrib]
    have hs : ∀ (e : (↥Y → Bool) ≃ (↥Y → Bool)),
        (∑ z : ↥Y → Bool, entry (marginalBorn Y u) (e z)) = (2 : ℝ) ^ Fintype.card ↥Y / 4 := fun e => by
      rw [Equiv.sum_comp e (fun z => entry (marginalBorn Y u) z)]
      simp only [entry, ← sum_div, ← Finset.mul_sum, marginalBorn_sum_one, mul_one]
    let ej : (↥Y → Bool) ≃ (↥Y → Bool) := ⟨fun z => invertBit z j₀, fun z => invertBit z j₀, hinv_inv j₀, hinv_inv j₀⟩
    let ei : (↥Y → Bool) ≃ (↥Y → Bool) := ⟨fun z => invertBit z i₀, fun z => invertBit z i₀, hinv_inv i₀, hinv_inv i₀⟩
    dsimp only [p]
    rw [show (∑ x, entry (marginalBorn Y u) x) = (2 : ℝ) ^ Fintype.card ↥Y / 4 from hs (Equiv.refl _),
      show (∑ x, entry (marginalBorn Y u) (invertBit x j₀)) = _ from hs ej,
      show (∑ x, entry (marginalBorn Y u) (invertBit x i₀)) = _ from hs ei,
      show (∑ x, entry (marginalBorn Y u) (invertBit (invertBit x i₀) j₀)) = _ from hs (ei.trans ej)]
    have hpos : (2 : ℝ) ^ Fintype.card ↥Y ≠ 0 := by positivity
    field_simp; ring
  simp_rw [hinner, integral_const, measureReal_univ_eq_one, one_smul]

theorem block_fst_span_ge {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {x y : Site L} {w : ℕ} (hgap : y.1.1 + w ≤ x.1.1) :
    (w : ℝ) / ((40 * d * blockSide d : ℕ) : ℝ) - 1 ≤
      ((siteBlock L d x).1 - (siteBlock L d y).1 : ℕ) :=
  block_row_span_ge hd hL (x := (x.2, x.1)) (y := (y.2, y.1)) hgap

/-- Expected residual bound `RegionalHistory` for fixed target `i_tgt`, window `B`,
old history `R` separated by at least `w` in the first coordinate, and unread block set `P`
with distinct first coordinates. -/
theorem residErr_regionalHistory {L d w : ℕ} (hd : depthThreshold ≤ d)
    (hL : 20 * d * blockSide d ≤ L)
    (i_tgt : Site L) (B R : Finset (Site L))
    (hiB : i_tgt ∉ B) (hiR : i_tgt ∉ R) (hBR : Disjoint B R)
    (hgap : ∀ r ∈ R, r.1.1 + w ≤ i_tgt.1.1)
    (P : Labels) (hP : P ⊆ grid (numBlocks L d))
    (hPdist : Set.InjOn Prod.fst (P : Set Point))
    (hPunread : ∀ v ∈ insert i_tgt (B ∪ R), siteBlock L d v ∉ P) :
    RegionalHistory (L * L) (numBlocks L d) w P.card ((40 * d * blockSide d : ℕ) : ℝ)
      (∫ u, residErr (d := d) i_tgt B R ∅ u ∂circuitMeasure L d) := by
  have hd1 : 1 ≤ d := depthThreshold_ge_one.trans hd
  set N := numBlocks L d
  have hN1 : 1 ≤ N := numBlocks_pos hd1 hL
  let eqvR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let rOf : ℕ → Site L := fun j => if h : j < R.card then (eqvR ⟨j, h⟩).1 else i_tgt
  let Sseq : ℕ → Finset (Site L) := fun j =>
    B ∪ ((univ : Finset (Fin R.card)).filter fun t => t.1 < j).image fun t => (eqvR t).1
  have hS0 : Sseq 0 = B := by ext v; simp [Sseq]
  have hSm : Sseq R.card = B ∪ R := by
    ext v; simp only [Sseq, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨t, _, rfl⟩); exact Or.inl h; exact Or.inr (eqvR t).2
    · rintro (h | h); exact Or.inl h
      exact Or.inr ⟨eqvR.symm ⟨v, h⟩, (eqvR.symm ⟨v, h⟩).2, by simp⟩
  have hSsucc : ∀ j (hj : j < R.card), Sseq (j + 1) = insert (eqvR ⟨j, hj⟩).1 (Sseq j) := by
    intro j hj; ext v
    simp only [Sseq, mem_insert, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with heq | hlt
        · exact Or.inl (congrArg (fun a => (eqvR a).1) (Fin.ext heq))
        · exact Or.inr (Or.inr ⟨t, hlt, rfl⟩)
    · rintro (rfl | h | ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, rfl⟩
  let p : CircuitSpace L d → (Site L → Bool) → ℝ := circuitBorn
  let X : CircuitSpace L d → (Site L → Bool) → ℝ := fun _ x => signBit (x i_tgt)
  let F : ℕ → (Site L → Bool) → (Site L → Bool) := fun j x => maskBits (Sseq j) x
  let M : CircuitSpace L d → ℕ → (Site L → Bool) → ℝ := fun u j => condMean (p u) (F j) (X u)
  let Yv : CircuitSpace L d → ℕ → (Site L → Bool) → ℝ := fun _ j x => signBit (x (rOf j))
  let C : CircuitSpace L d → ℕ → (Site L → Bool) → ℝ :=
    fun u j => condMean (p u) (F j) (fun x => (X u x - M u j x) * Yv u j x)
  let Rdist : ℕ → ℕ := fun j => (siteBlock L d i_tgt).1 - (siteBlock L d (rOf j)).1
  have hres_eq : (fun u => residErr (d := d) i_tgt B R ∅ u) =
      fun u => ∑ x, p u x * |M u R.card x - M u 0 x| := by
    funext u
    have := residErr_eq_condMean_diff i_tgt B R u
    simpa only [p, X, M, F, hS0, hSm] using this
  rw [hres_eq]
  have hmeas_cm : ∀ (S : Finset (Site L)) (f : CircuitSpace L d → (Site L → Bool) → ℝ)
      (_hf : ∀ x, Measurable fun u => f u x) (x : Site L → Bool),
      Measurable fun u : CircuitSpace L d => condMean (p u) (maskBits S) (f u) x := by
    intro S f hf x
    have hden : Measurable fun u : CircuitSpace L d =>
        ∑ y : Site L → Bool, if maskBits S y = maskBits S x then p u y else 0 :=
      Finset.measurable_sum _ fun y _ => by
        split_ifs; exact (circuitBorn_continuous y).measurable; exact measurable_const
    have hnum : Measurable fun u : CircuitSpace L d =>
        ∑ y : Site L → Bool, if maskBits S y = maskBits S x then p u y * f u y else 0 :=
      Finset.measurable_sum _ fun y _ => by
        split_ifs; exact (circuitBorn_continuous y).measurable.mul (hf y); exact measurable_const
    exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const (hnum.div hden)
  have hcm_bd : ∀ (S : Finset (Site L)) (f : (Site L → Bool) → ℝ) (B0 : ℝ) (hB0 : 0 ≤ B0)
      (_hf : ∀ x, |f x| ≤ B0) (u : CircuitSpace L d) (x : Site L → Bool),
      |condMean (p u) (maskBits S) f x| ≤ B0 := by
    intro S f B0 hB0 hf u x
    unfold condMean; dsimp only
    split_ifs with h0
    · simpa using hB0
    · have hden_pos : 0 < ∑ y : Site L → Bool, if maskBits S y = maskBits S x then p u y else 0 :=
        lt_of_le_of_ne (sum_nonneg fun y _ => by split_ifs; exact circuitBorn_nonneg u y; exact le_rfl)
          (Ne.symm h0)
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, Finset.mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      split_ifs
      · rw [abs_mul, abs_of_nonneg (circuitBorn_nonneg u y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hf y) (circuitBorn_nonneg u y)
      · simp
  refine RegionalHistory.history (circuitMeasure L d) p X F M Yv C R.card Rdist ?_ ?_ ?_ ?_ ?_ ?_
  · calc R.card ≤ (univ : Finset (Site L)).card := card_le_univ R
      _ = L * L := by simp
  · intro j hj
    have hr : rOf j ∈ R := by simp [rOf, hj]
    exact block_fst_span_ge hd1 hL (hgap _ hr)
  · intro u
    refine ⟨circuitBorn_nonneg u, fun j hj => ⟨fun x => by cases hx : x (rOf j) <;> simp [Yv, signBit, hx],
      fun x y => by
        simp only [F, Yv, rOf, dif_pos hj, hSsucc j hj, maskBits_eq_iff]
        have hsb : ∀ a b : Bool, signBit a = signBit b ↔ a = b := fun a b => by
          cases a <;> cases b <;> norm_num [signBit]
        rw [hsb]; constructor
        · intro h; exact ⟨fun v hv => h v (mem_insert_of_mem hv), h _ (mem_insert_self _ _)⟩
        · rintro ⟨h1, h2⟩ v hv; rcases mem_insert.mp hv with rfl | hv'; exact h2; exact h1 v hv'⟩,
      fun j _ => given_condMean (p u) (circuitBorn_nonneg u) (F j) (X u),
      fun j _ => given_condMean (p u) (circuitBorn_nonneg u) (F j) (fun x => (X u x - M u j x) * Yv u j x)⟩
  · rw [← hres_eq]; exact stat_int (residErr_stat i_tgt B R ∅)
  · intro j _
    refine bounded_int ?_ (B := 2) ?_
    · refine Finset.measurable_sum _ fun x _ =>
        (circuitBorn_continuous x).measurable.mul (meas_abs ?_)
      refine hmeas_cm (Sseq j) _ (fun y =>
        (measurable_const.sub (hmeas_cm (Sseq j) X (fun _ => measurable_const) y)).mul measurable_const) x
    · intro u
      have hnn : 0 ≤ ∑ x, p u x * |C u j x| :=
        sum_nonneg fun x _ => mul_nonneg (circuitBorn_nonneg u x) (abs_nonneg _)
      rw [abs_of_nonneg hnn]
      have hcb : ∀ x, |C u j x| ≤ 2 := fun x => hcm_bd (Sseq j) _ 2 (by norm_num) (fun y => by
        have hsb1 : |signBit (y i_tgt)| = 1 := by cases y i_tgt <;> simp [signBit]
        have hsb2 : |signBit (y (rOf j))| = 1 := by cases y (rOf j) <;> simp [signBit]
        have hMb : |M u j y| ≤ 1 := hcm_bd (Sseq j) _ 1 zero_le_one (fun z => by
          cases hz : z i_tgt <;> simp [X, signBit, hz]) u y
        rw [abs_mul, hsb2, mul_one]
        linarith [abs_sub (signBit (y i_tgt)) (M u j y)]) u x
      calc ∑ x, p u x * |C u j x|
          ≤ ∑ x, p u x * 2 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcb x) (circuitBorn_nonneg u x)
        _ = 2 := by rw [← Finset.sum_mul, circuitBorn_sum_one, one_mul]
  · intro j hj
    let r_j : Site L := (eqvR ⟨j, hj⟩).1
    have hr_mem : r_j ∈ R := (eqvR ⟨j, hj⟩).2
    have hir : i_tgt ≠ r_j := fun h => hiR (h ▸ hr_mem)
    have hSj_sub : Sseq j ⊆ B ∪ R := fun v hv => by
      rcases mem_union.mp hv with h | h
      · exact mem_union_left R h
      · obtain ⟨t, _, rfl⟩ := mem_image.mp h; exact mem_union_right B (eqvR t).2
    have hiS : i_tgt ∉ Sseq j := fun h => by
      rcases mem_union.mp (hSj_sub h) with hB | hR; exact hiB hB; exact hiR hR
    have hrS : r_j ∉ Sseq j := fun h => by
      rcases mem_union.mp h with hB | hI
      · exact disjoint_left.mp hBR hB hr_mem
      · obtain ⟨t, ht, heq⟩ := mem_image.mp hI
        have ht' : t.1 < j := (mem_filter.mp ht).2
        have : t = ⟨j, hj⟩ := eqvR.injective (Subtype.ext heq)
        subst this; dsimp only at ht'; omega
    let Yset : Finset (Site L) := insert i_tgt (insert r_j (Sseq j))
    let i₀ : ↥Yset := ⟨i_tgt, mem_insert_self _ _⟩
    let j₀ : ↥Yset := ⟨r_j, mem_insert_of_mem (mem_insert_self _ _)⟩
    let νY := (circuitMeasure L d).prod (uniformBits ↥Yset)
    let pY : CircuitSpace L d × (↥Yset → Bool) → (↥Yset → Bool) → ℝ := fun q => marginalBorn Yset q.1
    have hmp := cellEntries_mass_props (d := d) Yset i₀ j₀
    have hcov_int : Integrable (fun q : CircuitSpace L d × (↥Yset → Bool) =>
        cellEntries pY Prod.snd i₀ j₀ mass q * |cellEntries pY Prod.snd i₀ j₀ spinCov q|) νY := by
      refine hmp.1.mono' ?_ (Filter.Eventually.of_forall fun ⟨u, z⟩ => ?_)
      · have he_m : ∀ (f : (↥Yset → Bool) → (↥Yset → Bool)),
            Measurable (fun q : CircuitSpace L d × (↥Yset → Bool) => entry (marginalBorn Yset q.1) (f q.2)) := by
          intro f
          rw [show (fun q : CircuitSpace L d × (↥Yset → Bool) => entry (marginalBorn Yset q.1) (f q.2)) =
              fun q => ∑ z : ↥Yset → Bool, if f q.2 = z then entry (marginalBorn Yset q.1) z else 0 from by
                funext q; simp]
          refine Finset.measurable_sum _ fun z _ => Measurable.ite
            ((MeasurableSet.of_discrete (s := {y : ↥Yset → Bool | f y = z})).preimage measurable_snd)
            ((measurable_const.mul ((marginalBorn_continuous Yset z).measurable.comp measurable_fst)).div_const _)
            measurable_const
        have h1 := he_m id
        have h2 := he_m (fun z => invertBit z j₀)
        have h3 := he_m (fun z => invertBit z i₀)
        have h4 := he_m (fun z => invertBit (invertBit z i₀) j₀)
        have hm := ((h1.add h2).add h3).add h4
        exact (hm.mul (meas_abs (((((h1.sub h2).sub h3).add h4).div hm).sub
          ((((((h1.add h2).sub h3).sub h4).div hm)).mul (((((h1.sub h2).add h3).sub h4).div hm)))))).aestronglyMeasurable
      · have he : ∀ y, 0 ≤ entry (marginalBorn Yset u) y :=
          fun y => div_nonneg (mul_nonneg (by positivity) (marginalBorn_nonneg Yset u y)) (by norm_num)
        have hnn : 0 ≤ cellEntries pY Prod.snd i₀ j₀ mass (u, z) := by
          unfold cellEntries mass; linarith [he z, he (invertBit z j₀), he (invertBit z i₀),
            he (invertBit (invertBit z i₀) j₀)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (abs_nonneg _))]
        exact weighted_le (he _) (he _) (he _) (he _)
    have heq_pm : (∫ u, ∑ x, p u x * |C u j x| ∂circuitMeasure L d) =
        pairMean νY pY Prod.snd i₀ j₀ := by
      rw [pairMean, integral_prod _ hcov_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hro : rOf j = r_j := dif_pos hj
      simpa only [p, X, Yv, M, C, F, hro] using cellEntries_cov_eq_condMean i_tgt r_j (Sseq j) hir hiS hrS u
    rw [heq_pm]
    have hlayout : BlockLayout (fun v : ↥Yset => siteBlock L d v.1) N (Rdist j) P (defectSet d) i₀ j₀ :=
      { inside := fun v => siteBlock_mem_grid hd1 hL v.1
        holes := hP
        unread := fun v => by
          apply hPunread v.1
          rcases mem_insert.mp v.2 with h1 | hv'
          · exact h1 ▸ mem_insert_self _ _
          · rcases mem_insert.mp hv' with h2 | hS
            · exact mem_insert_of_mem (h2 ▸ mem_union_right B hr_mem)
            · exact mem_insert_of_mem (hSj_sub hS)
        distinct := hPdist
        distance := ⟨true, Or.inr (by
          simp only [coord, ↓reduceIte, Rdist, i₀, j₀, rOf, dif_pos hj]
          have hle : (siteBlock L d r_j).1 ≤ (siteBlock L d i_tgt).1 := by
            have hg := hgap r_j hr_mem
            exact Nat.div_le_div_right (partIdx_mono (numCells_pos hd1 hL) (numCells_le_L hd1 hL)
              (by omega) i_tgt.1.2)
          dsimp only [r_j] at hle ⊢; omega)⟩
        marked := fun S => defectSet_markedBoundary hd1 hL S }
    exact PairRecords.region hlayout pY Prod.snd (fun q y => marginalBorn_nonneg Yset q.1 y)
      hmp.1 hmp.2 (fun q => marginalBorn_localMoments hd1 hL Yset q.1)
      (signedWalsh_flipLaw Yset).bounded
      (Classical.choice (concrete_layerBoxes hd hL Yset i₀ j₀)) rfl

/-! ### 2. Row-major ordering and hybrid sequential sampler -/

/-- Row-major enumeration of `Site L` with first coordinate as row index (`k / L`). -/
def rowMajor (L : ℕ) : Fin (L * L) ≃ Site L where
  toFun k :=
    have hL : 0 < L := by
      cases L with
      | zero => exact absurd k.2 (by simp)
      | succ _ => exact Nat.succ_pos _
    (⟨k.1 / L, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % L, Nat.mod_lt _ hL⟩)
  invFun v := ⟨v.1.1 * L + v.2.1, by
    have h1 : (v.1.1 + 1) * L ≤ L * L := Nat.mul_le_mul_right L v.1.2
    linarith [v.2.2]⟩
  left_inv k := by
    apply Fin.ext
    have h := Nat.div_add_mod k.1 L
    dsimp only; linarith
  right_inv v := by
    have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) v.1.2
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt v.2.2, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2.2]

/-- Sites strictly preceding index `k` in row-major order. -/
def preSet (L k : ℕ) : Finset (Site L) :=
  univ.filter fun v => ((rowMajor L).symm v).1 < k

/-- Recent-window sites preceding `k` (row gap `≤ w`). -/
def winSet (L w : ℕ) (k : Fin (L * L)) : Finset (Site L) :=
  (preSet L k.1).filter fun v => (rowMajor L k).1.1 ≤ v.1.1 + w

/-- Old-history sites preceding `k` (row gap `> w`). -/
def oldSet (L w : ℕ) (k : Fin (L * L)) : Finset (Site L) :=
  (preSet L k.1).filter fun v => v.1.1 + w < (rowMajor L k).1.1

/-- Retained bit-probability `Pr[x v = false | x|_A = zA]` (`1/2` on null records). -/
def condProb {L d : ℕ} (u : CircuitSpace L d) (A : Finset (Site L))
    (v : Site L) (zA : ↥A → Bool) : ℝ :=
  (1 + windowMean v A u zA) / 2

theorem condProb_bounds {L d : ℕ} (u : CircuitSpace L d) (A : Finset (Site L))
    (v : Site L) (zA : ↥A → Bool) :
    0 ≤ condProb u A v zA ∧ condProb u A v zA ≤ 1 := by
  have hb := abs_le.mp (windowMean_abs_le_one v A u zA)
  unfold condProb; constructor <;> linarith

theorem condProb_continuous_meas {L d : ℕ} (A : Finset (Site L)) (v : Site L) (zA : ↥A → Bool) :
    Measurable fun u : CircuitSpace L d => condProb u A v zA :=
  (measurable_const.add (windowMean_measurable v A zA)).div_const _

private theorem marginalBorn_step_eq {L d : ℕ} (u : CircuitSpace L d)
    (A : Finset (Site L)) (v : Site L) (hv : v ∉ A) (zA : ↥A → Bool) (b : Bool) :
    marginalBorn A u zA * bit (condProb u A v zA) b =
      marginalBorn (insert v A) u (fun j => if h : j.1 ∈ A then zA ⟨j.1, h⟩ else b) := by
  let p0 := marginalBorn (insert v A) u (fun j => if h : j.1 ∈ A then zA ⟨j.1, h⟩ else false)
  let p1 := marginalBorn (insert v A) u (fun j => if h : j.1 ∈ A then zA ⟨j.1, h⟩ else true)
  have hiff : ∀ (x : Site L → Bool) (c : Bool),
      (∀ j : ↥(insert v A), x j.1 = if h : j.1 ∈ A then zA ⟨j.1, h⟩ else c) ↔
        ((∀ j : ↥A, x j.1 = zA j) ∧ x v = c) := fun x c => by
    constructor
    · intro h
      exact ⟨fun j => by simpa [j.2] using h ⟨j.1, mem_insert_of_mem j.2⟩,
        by simpa [hv] using h ⟨v, mem_insert_self v A⟩⟩
    · rintro ⟨hA, hxv⟩ ⟨w, hw⟩
      rcases mem_insert.mp hw with rfl | hwA
      · simpa [hv] using hxv
      · simpa [hwA] using hA ⟨w, hwA⟩
  have hsum : marginalBorn A u zA = p0 + p1 := by
    simp only [p0, p1, marginalBorn_eq_sum_bits, ← sum_add_distrib, hiff]
    refine sum_congr rfl fun x _ => ?_
    cases hx : x v <;> by_cases hA : ∀ j : ↥A, x j.1 = zA j <;> simp [hA, hx]
  have hdiff : (∑ x : Site L → Bool,
        if ∀ j : ↥A, x j.1 = zA j then circuitBorn u x * signBit (x v) else 0) = p0 - p1 := by
    simp only [p0, p1, marginalBorn_eq_sum_bits, ← sum_sub_distrib, hiff]
    refine sum_congr rfl fun x _ => ?_
    by_cases hA : ∀ j : ↥A, x j.1 = zA j
    · cases hx : x v
      · rw [if_pos hA, if_pos ⟨hA, rfl⟩, if_neg (fun h => Bool.false_ne_true h.2)]
        simp only [signBit, Bool.false_eq_true, ↓reduceIte, mul_one, sub_zero]
      · rw [if_pos hA, if_neg (fun h => Bool.false_ne_true h.2.symm), if_pos ⟨hA, rfl⟩]
        simp only [signBit, ↓reduceIte, mul_neg, mul_one, zero_sub]
    · simp only [hA, false_and, ↓reduceIte, sub_self]
  have hp0_nn : 0 ≤ p0 := marginalBorn_nonneg _ _ _
  have hp1_nn : 0 ≤ p1 := marginalBorn_nonneg _ _ _
  by_cases h0 : marginalBorn A u zA = 0
  · rw [h0, zero_mul]
    have hp0z : p0 = 0 := by linarith
    have hp1z : p1 = 0 := by linarith
    cases b; exact hp0z.symm; exact hp1z.symm
  · have hwm : windowMean v A u zA = (p0 - p1) / (p0 + p1) := by
      have hs0 : p0 + p1 ≠ 0 := hsum ▸ h0
      simp only [windowMean, hsum, if_neg hs0, hdiff]
    have hcp : condProb u A v zA = p0 / (p0 + p1) := by
      rw [condProb, hwm]
      have : p0 + p1 ≠ 0 := hsum ▸ h0
      field_simp; ring
    rw [hsum, hcp]
    have hsne : p0 + p1 ≠ 0 := hsum ▸ h0
    cases b <;> simp only [bit, Bool.false_eq_true, ↓reduceIte]
    · exact mul_div_cancel₀ _ hsne
    · rw [mul_sub, mul_one, mul_div_cancel₀ _ hsne]; ring

/-- Single factor at row-major position `k` in the `t`-th hybrid retained-bitstring law
(positions `< L*L - t` use exact full-prefix conditionals; positions `≥ L*L - t` use
width-`w` windowed conditionals). -/
def hybFactor {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L)) (w t : ℕ)
    (k : Fin (L * L)) (z : ↥((univ \ S : Finset (Site L))) → Bool) : ℝ :=
  if hk : rowMajor L k ∈ S then 1
  else
    let v := rowMajor L k
    let p := if k.1 < L * L - t
      then condProb u (preSet L k.1 \ S) v (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
      else condProb u (winSet L w k \ S) v (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    bit p (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hk⟩⟩)

/-- `t`-th hybrid distribution on retained sites `univ \ S`. -/
def hybLaw {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L)) (w t : ℕ)
    (z : ↥((univ \ S : Finset (Site L))) → Bool) : ℝ :=
  ∏ k : Fin (L * L), hybFactor u S w t k z

/-- Width-`w` windowed sequential sampler on retained sites `univ \ S`. -/
def winLaw {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L)) (w : ℕ)
    (z : ↥((univ \ S : Finset (Site L))) → Bool) : ℝ :=
  hybLaw u S w (L * L) z

/-- Single-step truncation error at hybrid index `t` (flipping site `L*L - 1 - t`). -/
def stepErr {L d : ℕ} (w t : ℕ) (u : CircuitSpace L d) (S : Finset (Site L)) : ℝ :=
  if h : t < L * L then
    let k : Fin (L * L) := ⟨L * L - 1 - t, by omega⟩
    if rowMajor L k ∈ S then 0
    else residErr (rowMajor L k) (winSet L w k \ S) (oldSet L w k \ S) ∅ u
  else 0

private theorem preSet_zero (L : ℕ) : preSet L 0 = ∅ := by ext v; simp [preSet]

private theorem preSet_all (L : ℕ) : preSet L (L * L) = univ := by
  ext v; simp [preSet, ((rowMajor L).symm v).2]

private theorem preSet_succ (L : ℕ) (k : ℕ) (hk : k < L * L) :
    preSet L (k + 1) = insert (rowMajor L ⟨k, hk⟩) (preSet L k) := by
  ext v; simp only [preSet, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with heq | hlt
    · left; have : (rowMajor L).symm v = ⟨k, hk⟩ := Fin.ext heq
      exact ((rowMajor L).apply_symm_apply v).symm.trans (congrArg (rowMajor L) this)
    · exact Or.inr hlt
  · rintro (rfl | hlt); simp; omega

private theorem hyb_prefix_prod {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L))
    (w : ℕ) : ∀ (m : ℕ) (_hm : m ≤ L * L) (t : ℕ) (_hmt : m ≤ L * L - t)
    (z : ↥((univ \ S : Finset (Site L))) → Bool),
    (∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => k.1 < m), hybFactor u S w t k z) =
      marginalBorn (preSet L m \ S) u (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩) := by
  intro m; induction m with
  | zero =>
    intro _ t _ z
    have hfilt : ((univ : Finset (Fin (L * L))).filter fun k => k.1 < 0) = ∅ := by ext k; simp
    rw [hfilt, prod_empty]
    have hpe : preSet L 0 \ S = ∅ := by simp [preSet_zero]
    rw [marginalBorn_eq_sum_bits]
    simpa [hpe] using (circuitBorn_sum_one u).symm
  | succ m ih =>
    intro hm t hmt z
    let km : Fin (L * L) := ⟨m, by omega⟩
    have hfilt : ((univ : Finset (Fin (L * L))).filter fun k => k.1 < m + 1) =
        insert km ((univ : Finset (Fin (L * L))).filter fun k => k.1 < m) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, km, Fin.ext_iff]; omega
    have hnm : km ∉ (univ : Finset (Fin (L * L))).filter fun k => k.1 < m := by simp [km]
    rw [hfilt, prod_insert hnm, ih (by omega) t (by omega) z, mul_comm]
    by_cases hS : rowMajor L km ∈ S
    · simp only [hybFactor, dif_pos hS, mul_one]
      have hset : preSet L (m + 1) \ S = preSet L m \ S := by
        ext v; simp only [preSet_succ L m km.2, mem_sdiff, mem_insert]
        constructor
        · rintro ⟨rfl | hv, hvn⟩; exact absurd hS hvn; exact ⟨hv, hvn⟩
        · rintro ⟨hv, hvn⟩; exact ⟨Or.inr hv, hvn⟩
      simp only [marginalBorn_eq_sum_bits]
      refine sum_congr rfl fun x _ => ?_
      have hiff : (∀ i : ↥(preSet L m \ S), x i.1 = z ⟨i.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp i.2).2⟩⟩) ↔
          (∀ i : ↥(preSet L (m + 1) \ S), x i.1 = z ⟨i.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp i.2).2⟩⟩) :=
        ⟨fun h i => h ⟨i.1, hset ▸ i.2⟩, fun h i => h ⟨i.1, hset.symm ▸ i.2⟩⟩
      simp only [hiff]
    · have hlt : km.1 < L * L - t := by dsimp [km]; omega
      simp only [hybFactor, dif_neg hS, if_pos hlt]
      have hnv : rowMajor L km ∉ preSet L m \ S := by simp [preSet, km]
      rw [marginalBorn_step_eq u (preSet L m \ S) (rowMajor L km) hnv _ _]
      have hset : insert (rowMajor L km) (preSet L m \ S) = preSet L (m + 1) \ S := by
        ext v; simp only [preSet_succ L m km.2, mem_insert, mem_sdiff]
        constructor
        · rintro (rfl | ⟨hv, hvn⟩); exact ⟨Or.inl rfl, hS⟩; exact ⟨Or.inr hv, hvn⟩
        · rintro ⟨rfl | hv, hvn⟩; exact Or.inl rfl; exact Or.inr ⟨hv, hvn⟩
      simp only [marginalBorn_eq_sum_bits]
      refine sum_congr rfl fun x _ => ?_
      have hiff : (∀ i : ↥(insert (rowMajor L km) (preSet L m \ S)),
            x i.1 = if h : i.1 ∈ preSet L m \ S
              then z ⟨i.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩⟩
              else z ⟨rowMajor L km, mem_sdiff.mpr ⟨mem_univ _, hS⟩⟩) ↔
          (∀ i : ↥(preSet L (m + 1) \ S),
            x i.1 = z ⟨i.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp i.2).2⟩⟩) := by
        constructor
        · intro h i
          have hi := h ⟨i.1, hset.symm ▸ i.2⟩
          by_cases hm' : i.1 ∈ preSet L m \ S
          · simpa [hm'] using hi
          · have heq : i.1 = rowMajor L km := by
              have him : i.1 ∈ insert (rowMajor L km) (preSet L m \ S) := by rw [hset]; exact i.2
              rcases mem_insert.mp him with h1 | h2; exact h1; exact absurd h2 hm'
            simp only [dif_neg hm'] at hi
            exact hi.trans (congrArg z (Subtype.ext heq.symm))
        · intro h i
          have hi := h ⟨i.1, hset ▸ i.2⟩
          by_cases hm' : i.1 ∈ preSet L m \ S
          · simpa [hm'] using hi
          · have heq : i.1 = rowMajor L km := by
              rcases mem_insert.mp i.2 with h1 | h2; exact h1; exact absurd h2 hm'
            simp only [dif_neg hm']
            exact hi.trans (congrArg z (Subtype.ext heq))
      simp only [hiff]

theorem hybLaw_zero {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L)) (w : ℕ) :
    hybLaw u S w 0 = marginalBorn (univ \ S) u := by
  funext z
  have h := hyb_prefix_prod u S w (L * L) le_rfl 0 (by omega) z
  have hfilt : ((univ : Finset (Fin (L * L))).filter fun k => k.1 < L * L) = univ := by
    ext k; simp [k.2]
  rw [hybLaw, ← hfilt, h]
  simp only [marginalBorn_eq_sum_bits]
  refine sum_congr rfl fun x _ => ?_
  have hiff : (∀ i : ↥(preSet L (L * L) \ S),
        x i.1 = z ⟨i.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp i.2).2⟩⟩) ↔
      (∀ i : ↥((univ \ S : Finset (Site L))), x i.1 = z i) :=
    ⟨fun h i => h ⟨i.1, mem_sdiff.mpr ⟨by rw [preSet_all]; exact mem_univ _, (mem_sdiff.mp i.2).2⟩⟩,
     fun h i => h ⟨i.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp i.2).2⟩⟩⟩
  simp only [hiff]

private theorem hybFactor_nonneg {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L))
    (w t : ℕ) (k : Fin (L * L)) (z : ↥((univ \ S : Finset (Site L))) → Bool) :
    0 ≤ hybFactor u S w t k z := by
  unfold hybFactor; dsimp only; split_ifs with hk hlt
  · exact zero_le_one
  · have hb := condProb_bounds u (preSet L k.1 \ S) (rowMajor L k)
      (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    cases hz : z _ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · have hb := condProb_bounds u (winSet L w k \ S) (rowMajor L k)
      (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    cases hz : z _ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem hybFactor_le_one {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L))
    (w t : ℕ) (k : Fin (L * L)) (z : ↥((univ \ S : Finset (Site L))) → Bool) :
    hybFactor u S w t k z ≤ 1 := by
  unfold hybFactor; dsimp only; split_ifs with hk hlt
  · exact le_rfl
  · have hb := condProb_bounds u (preSet L k.1 \ S) (rowMajor L k)
      (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    cases hz : z _ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte] <;> linarith
  · have hb := condProb_bounds u (winSet L w k \ S) (rowMajor L k)
      (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩)
    cases hz : z _ <;> simp only [bit, hz, Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem hybFactor_depends_prefix {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L))
    (w t : ℕ) (k : Fin (L * L)) (z₁ z₂ : ↥((univ \ S : Finset (Site L))) → Bool)
    (hag : ∀ j : ↥((univ \ S : Finset (Site L))), ((rowMajor L).symm j.1).1 ≤ k.1 → z₁ j = z₂ j) :
    hybFactor u S w t k z₁ = hybFactor u S w t k z₂ := by
  unfold hybFactor; dsimp only
  by_cases hk : rowMajor L k ∈ S
  · simp only [dif_pos hk]
  · simp only [dif_neg hk]
    have hz_self : z₁ ⟨rowMajor L k, mem_sdiff.mpr ⟨mem_univ _, hk⟩⟩ =
        z₂ ⟨rowMajor L k, mem_sdiff.mpr ⟨mem_univ _, hk⟩⟩ := hag _ (by simp)
    refine congrArg₂ bit ?_ hz_self
    by_cases hlt : k.1 < L * L - t
    · simp only [if_pos hlt]
      exact congrArg _ (funext fun j => hag _ (by dsimp only; have := (mem_filter.mp (mem_sdiff.mp j.2).1).2; omega))
    · simp only [if_neg hlt]
      exact congrArg _ (funext fun j =>
        hag _ (by dsimp only; have := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp j.2).1).1).2; omega))

private theorem hyb_suffix_sum_one {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L))
    (w t : ℕ) : ∀ (r : ℕ) (_hr : r ≤ L * L),
    let m := L * L - r
    ∀ (z₀ : ↥(preSet L m \ S) → Bool),
      (∑ z : ↥((univ \ S : Finset (Site L))) → Bool,
        (if ∀ j : ↥(preSet L m \ S), z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = z₀ j
         then 1 else 0) *
        ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m ≤ k.1), hybFactor u S w t k z) = 1 := by
  intro r; induction r with
  | zero =>
    intro _ m0 z₀
    have hfilt : ((univ : Finset (Fin (L * L))).filter fun k => L * L - 0 ≤ k.1) = ∅ := by
      ext k; simp [Nat.not_le.mpr k.2]
    rw [hfilt]
    have hjm : ∀ j : ↥((univ \ S : Finset (Site L))), j.1 ∈ preSet L m0 \ S := fun j =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
        change ((rowMajor L).symm j.1).1 < L * L - 0
        have := ((rowMajor L).symm j.1).2; omega⟩, (mem_sdiff.mp j.2).2⟩
    let z_star : ↥((univ \ S : Finset (Site L))) → Bool := fun j => z₀ ⟨j.1, hjm j⟩
    rw [Finset.sum_eq_single z_star]
    · simp [z_star]
    · intro z _ hne
      rw [if_neg (fun h => hne (funext fun j => h ⟨j.1, hjm j⟩)), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  | succ r ih =>
    intro hr _ z₀
    let m := L * L - (r + 1)
    have hm1 : L * L - r = m + 1 := by dsimp [m]; omega
    let km : Fin (L * L) := ⟨m, by dsimp [m]; omega⟩
    let v := rowMajor L km
    have hfilt : ((univ : Finset (Fin (L * L))).filter fun k => m ≤ k.1) =
        insert km ((univ : Finset (Fin (L * L))).filter fun k => m + 1 ≤ k.1) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, km, Fin.ext_iff]; omega
    have hnm : km ∉ (univ : Finset (Fin (L * L))).filter fun k => m + 1 ≤ k.1 := by simp [km]
    have hmem_succ : ∀ x : Site L, x ∈ preSet L (m + 1) \ S → x = v ∨ x ∈ preSet L m \ S := fun x hx => by
      have h1 : x ∈ insert v (preSet L m) := by rw [← preSet_succ L m km.2]; exact (mem_sdiff.mp hx).1
      exact (mem_insert.mp h1).imp id fun h2 => mem_sdiff.mpr ⟨h2, (mem_sdiff.mp hx).2⟩
    by_cases hvS : v ∈ S
    · have hsub_s : ∀ x : Site L, x ∈ preSet L (m + 1) \ S → x ∈ preSet L m \ S := fun x hx =>
        (hmem_succ x hx).resolve_left fun heq => (mem_sdiff.mp hx).2 (heq ▸ hvS)
      let z₀' : ↥(preSet L (m + 1) \ S) → Bool := fun j => z₀ ⟨j.1, hsub_s j.1 j.2⟩
      have hrec := ih (by omega) (fun j => z₀' ⟨j.1, by rw [← hm1]; exact j.2⟩)
      conv_rhs => rw [← hrec]
      refine sum_congr rfl fun z _ => ?_
      have hiff : (∀ j : ↥(preSet L m \ S),
            z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = z₀ j) ↔
          (∀ j : ↥(preSet L (L * L - r) \ S),
            z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ =
              z₀' ⟨j.1, by rw [← hm1]; exact j.2⟩) :=
        ⟨fun h j => h ⟨j.1, hsub_s j.1 (by rw [← hm1]; exact j.2)⟩,
         fun h j => h ⟨j.1, by
           rw [hm1]; exact mem_sdiff.mpr ⟨by rw [preSet_succ L m km.2]; exact mem_insert_of_mem (mem_sdiff.mp j.2).1,
             (mem_sdiff.mp j.2).2⟩⟩⟩
      have hf1 : hybFactor u S w t km z = 1 := dif_pos hvS
      rw [hfilt, prod_insert hnm, hf1, one_mul]
      change (if ∀ j : ↥(preSet L m \ S), _ then 1 else 0) * _ = _
      simp only [hiff, hm1]
    · have hrec : ∀ b : Bool,
          let z₀b : ↥(preSet L (L * L - r) \ S) → Bool := fun j =>
            if h : j.1 ∈ preSet L m \ S then z₀ ⟨j.1, h⟩ else b
          (∑ z : ↥((univ \ S : Finset (Site L))) → Bool,
            (if ∀ j : ↥(preSet L (L * L - r) \ S),
                z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = z₀b j then 1 else 0) *
            ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m + 1 ≤ k.1), hybFactor u S w t k z) = 1 := by
        intro b z₀b; simpa [hm1] using ih (by omega) z₀b
      let p_val : ℝ := if m < L * L - t
        then condProb u (preSet L m \ S) v z₀
        else condProb u (winSet L w km \ S) v (fun j =>
          z₀ ⟨j.1, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp j.2).1).1, (mem_sdiff.mp j.2).2⟩⟩)
      have hbit1 : bit p_val true + bit p_val false = 1 := by simp [bit]
      have hterm : ∀ z : ↥((univ \ S : Finset (Site L))) → Bool,
          (if ∀ j : ↥(preSet L m \ S),
              z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = z₀ j then 1 else 0) *
            ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m ≤ k.1), hybFactor u S w t k z =
          ∑ b : Bool, bit p_val b *
            ((if ∀ j : ↥(preSet L (L * L - r) \ S),
                z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ =
                  (if h : j.1 ∈ preSet L m \ S then z₀ ⟨j.1, h⟩ else b) then 1 else 0) *
            ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m + 1 ≤ k.1), hybFactor u S w t k z) := by
        intro z
        rw [hfilt, prod_insert hnm, Finset.sum_eq_single (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩)]
        · by_cases hm_eq : ∀ j : ↥(preSet L m \ S),
              z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = z₀ j
          · have hm_eq' : ∀ j : ↥(preSet L (L * L - r) \ S),
                z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ =
                  (if h : j.1 ∈ preSet L m \ S then z₀ ⟨j.1, h⟩ else
                    z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩) := fun j => by
              by_cases hj : j.1 ∈ preSet L m \ S
              · simp [hj, hm_eq ⟨j.1, hj⟩]
              · have hjv : j.1 = v := (hmem_succ j.1 (by rw [← hm1]; exact j.2)).resolve_right hj
                rw [dif_neg hj]; exact congrArg z (Subtype.ext hjv)
            have hfac : hybFactor u S w t km z = bit p_val (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩) := by
              unfold hybFactor; dsimp only [v, p_val]
              rw [dif_neg hvS]
              refine congrArg (fun q => bit q _) ?_
              by_cases hlt : km.1 < L * L - t
              · rw [if_pos hlt, if_pos (show m < L * L - t from hlt)]
                exact congrArg _ (funext fun j => hm_eq j)
              · rw [if_neg hlt, if_neg (show ¬ m < L * L - t from hlt)]
                exact congrArg _ (funext fun j =>
                  hm_eq ⟨j.1, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp j.2).1).1, (mem_sdiff.mp j.2).2⟩⟩)
            rw [if_pos hm_eq, if_pos hm_eq', one_mul, one_mul, hfac]
          · have hneg : ¬ ∀ j : ↥(preSet L (L * L - r) \ S),
                z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ =
                  (if h : j.1 ∈ preSet L m \ S then z₀ ⟨j.1, h⟩ else
                    z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩) := fun h => hm_eq fun j => by
              have hj' : j.1 ∈ preSet L (L * L - r) \ S := by
                rw [hm1]; exact mem_sdiff.mpr ⟨by rw [preSet_succ L m km.2]; exact mem_insert_of_mem (mem_sdiff.mp j.2).1, (mem_sdiff.mp j.2).2⟩
              simpa [j.2] using h ⟨j.1, hj'⟩
            rw [if_neg hm_eq, if_neg hneg]; ring
        · intro b _ hne
          rw [if_neg (fun h => hne (by
            have hnv : v ∉ preSet L m \ S := by simp [v, preSet, km]
            have hv' : v ∈ preSet L (L * L - r) \ S := by
              rw [hm1]; exact mem_sdiff.mpr ⟨by rw [preSet_succ L m km.2]; exact mem_insert_self _ _, hvS⟩
            simpa [hnv] using (h ⟨v, hv'⟩).symm))]; ring
        · intro h; exact absurd (mem_univ _) h
      rw [sum_congr rfl fun z _ => hterm z, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrec, mul_one, Fintype.sum_bool]
      exact hbit1

set_option maxHeartbeats 400000 in
theorem hybLaw_prefixChange {L d : ℕ} (u : CircuitSpace L d) (S : Finset (Site L))
    (w t : ℕ) (ht : t < L * L) :
    PrefixChange (hybLaw u S w t) (hybLaw u S w (t + 1)) (stepErr w t u S) := by
  let m := L * L - 1 - t
  have hm_lt : m < L * L := by dsimp [m]; omega
  let km : Fin (L * L) := ⟨m, hm_lt⟩
  let v := rowMajor L km
  have hdiff_fac : ∀ (k : Fin (L * L)), k ≠ km →
      hybFactor u S w t k = hybFactor u S w (t + 1) k := fun k hk => by
    funext z; simp only [hybFactor]
    have hkne : k.1 ≠ m := fun h => hk (Fin.ext h)
    have hiff : k.1 < L * L - t ↔ k.1 < L * L - (t + 1) := by dsimp [m] at hkne; omega
    simp only [hiff]
  by_cases hvS : v ∈ S
  · left; refine ⟨funext fun z => prod_congr rfl fun k _ => ?_, by simp [stepErr, dif_pos ht, v, km, m, hvS]⟩
    by_cases hk : k = km
    · subst hk; simp [hybFactor, hvS, v]
    · exact congrFun (hdiff_fac k hk) z
  · right
    let A := preSet L m \ S
    let eqvZ : Fin (Fintype.card (↥A → Bool)) ≃ (↥A → Bool) := (Fintype.equivFin _).symm
    let μ : Fin (Fintype.card (↥A → Bool)) → ℝ := fun idx => marginalBorn A u (eqvZ idx)
    let aFn : Fin (Fintype.card (↥A → Bool)) → ℝ := fun idx => condProb u A v (eqvZ idx)
    let bFn : Fin (Fintype.card (↥A → Bool)) → ℝ := fun idx =>
      condProb u (winSet L w km \ S) v (fun j =>
        eqvZ idx ⟨j.1, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp j.2).1).1, (mem_sdiff.mp j.2).2⟩⟩)
    let K : Fin (Fintype.card (↥A → Bool)) → Bool → (↥((univ \ S : Finset (Site L))) → Bool) → ℝ :=
      fun idx b z =>
        (if (∀ j : ↥A, z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = eqvZ idx j) ∧
            z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩ = b then 1 else 0) *
        ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m + 1 ≤ k.1), hybFactor u S w t k z
    refine ⟨Fintype.card (↥A → Bool), μ, aFn, bFn, K,
      fun idx => marginalBorn_nonneg A u (eqvZ idx), fun idx => ⟨fun b z => mul_nonneg (by split_ifs <;> norm_num)
        (prod_nonneg fun k _ => hybFactor_nonneg u S w t k z), fun b => ?_⟩, ?_, ?_, ?_⟩
    · have hs := hyb_suffix_sum_one u S w t t (by omega)
        (fun j => if h : j.1 ∈ A then eqvZ idx ⟨j.1, h⟩ else b)
      have hmt : L * L - t = m + 1 := by dsimp [m]; omega
      rw [← hs]
      refine sum_congr rfl fun z _ => ?_
      have hiff : ((∀ j : ↥A, z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ = eqvZ idx j) ∧
            z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩ = b) ↔
          (∀ j : ↥(preSet L (L * L - t) \ S),
            z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩ =
              if h : j.1 ∈ A then eqvZ idx ⟨j.1, h⟩ else b) := by
        constructor
        · rintro ⟨hA, hvb⟩ j
          by_cases hj : j.1 ∈ A
          · simp [hj, hA ⟨j.1, hj⟩]
          · have hjv : j.1 = v := by
              have h1 : j.1 ∈ preSet L (m + 1) \ S := by rw [← hmt]; exact j.2
              have h2 : j.1 ∈ insert v (preSet L m) := by rw [← preSet_succ L m hm_lt]; exact (mem_sdiff.mp h1).1
              exact (mem_insert.mp h2).resolve_right fun h3 => hj (mem_sdiff.mpr ⟨h3, (mem_sdiff.mp h1).2⟩)
            rw [dif_neg hj]; exact (congrArg z (Subtype.ext hjv)).trans hvb
        · intro h
          refine ⟨fun j => by
            have hj' : j.1 ∈ preSet L (L * L - t) \ S := by
              rw [hmt]; exact mem_sdiff.mpr ⟨by rw [preSet_succ L m hm_lt]; exact mem_insert_of_mem (mem_sdiff.mp j.2).1, (mem_sdiff.mp j.2).2⟩
            simpa [j.2] using h ⟨j.1, hj'⟩, ?_⟩
          have hnv : v ∉ A := by simp [A, v, preSet, km]
          have hv' : v ∈ preSet L (L * L - t) \ S := by
            rw [hmt]; exact mem_sdiff.mpr ⟨by rw [preSet_succ L m hm_lt]; exact mem_insert_self _ _, hvS⟩
          simpa [hnv] using h ⟨v, hv'⟩
      simp only [K, hiff, hmt]
    · have hpush : ∀ (cFn : Fin (Fintype.card (↥A → Bool)) → ℝ)
          (z : ↥((univ \ S : Finset (Site L))) → Bool),
          push μ (fun idx => push (bit (cFn idx)) (K idx)) z =
            marginalBorn A u (fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩) *
            bit (cFn (eqvZ.symm fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩))
              (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩) *
            ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m + 1 ≤ k.1), hybFactor u S w t k z := by
        intro cFn z
        let zA : ↥A → Bool := fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩
        rw [push, Finset.sum_eq_single (eqvZ.symm zA)]
        · rw [push, Finset.sum_eq_single (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩)]
          · simp [μ, K, zA, mul_assoc]
          · intro b _ hne; simp [K, hne.symm]
          · intro h; exact absurd (mem_univ _) h
        · intro idx _ hne
          rw [push, sum_eq_zero fun b _ => by
            dsimp only [K]
            rw [if_neg (fun h => hne (eqvZ.injective (by
              rw [Equiv.apply_symm_apply]; exact funext fun j => (h.1 j).symm))), zero_mul, mul_zero],
            mul_zero]
        · intro h; exact absurd (mem_univ _) h
      funext z
      rw [hpush aFn z, ← hyb_prefix_prod u S w m hm_lt.le t (by dsimp [m]; omega) z]
      have hfac_m : bit (aFn (eqvZ.symm fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩))
            (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩) = hybFactor u S w t km z := by
        simp [aFn, hybFactor, dif_neg hvS, if_pos (show km.1 < L * L - t by dsimp [km, m]; omega), v, A, km]
      rw [hfac_m, hybLaw]
      have hpart : (univ : Finset (Fin (L * L))) =
          ((univ.filter fun k => k.1 < m) ∪ {km}) ∪ (univ.filter fun k => m + 1 ≤ k.1) := by
        ext k; simp only [mem_univ, mem_union, mem_filter, true_and, mem_singleton, km, Fin.ext_iff]
        exact ⟨fun _ => by omega, fun _ => trivial⟩
      have hd1 : Disjoint ((univ : Finset (Fin (L * L))).filter fun k => k.1 < m) {km} := by
        simp [disjoint_singleton_right, km]
      have hd2 : Disjoint (((univ : Finset (Fin (L * L))).filter fun k => k.1 < m) ∪ {km})
          (univ.filter fun k => m + 1 ≤ k.1) :=
        disjoint_left.mpr fun k h1 h2 => by
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, km, Fin.ext_iff] at h1 h2
          omega
      conv_lhs => rw [hpart, prod_union hd2, prod_union hd1, prod_singleton]
    · funext z
      let zA : ↥A → Bool := fun j => z ⟨j.1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp j.2).2⟩⟩
      rw [push, Finset.sum_eq_single (eqvZ.symm zA)]
      · rw [push, Finset.sum_eq_single (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩)]
        · simp only [μ, K, Equiv.apply_symm_apply, zA, eq_self_iff_true, implies_true, and_self,
            ↓reduceIte, one_mul, ← mul_assoc]
          rw [← hyb_prefix_prod u S w m hm_lt.le (t + 1) (by dsimp [m]; omega) z]
          have hfac_m : bit (bFn (eqvZ.symm zA)) (z ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvS⟩⟩) =
              hybFactor u S w (t + 1) km z := by
            simp [bFn, hybFactor, dif_neg hvS, if_neg (show ¬ km.1 < L * L - (t + 1) by dsimp [km, m]; omega), v, zA]
          have hsuf : (∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m + 1 ≤ k.1), hybFactor u S w t k z) =
              ∏ k ∈ (univ : Finset (Fin (L * L))).filter (fun k => m + 1 ≤ k.1), hybFactor u S w (t + 1) k z :=
            prod_congr rfl fun k hk => congrFun (hdiff_fac k fun h => by
              have := (mem_filter.mp hk).2; rw [h] at this; dsimp [km] at this; omega) z
          rw [hfac_m, hsuf, hybLaw]
          have hpart : (univ : Finset (Fin (L * L))) =
              ((univ.filter fun k => k.1 < m) ∪ {km}) ∪ (univ.filter fun k => m + 1 ≤ k.1) := by
            ext k; simp only [mem_univ, mem_union, mem_filter, true_and, mem_singleton, km, Fin.ext_iff]
            exact ⟨fun _ => by omega, fun _ => trivial⟩
          have hd1 : Disjoint ((univ : Finset (Fin (L * L))).filter fun k => k.1 < m) {km} := by
            simp [disjoint_singleton_right, km]
          have hd2 : Disjoint (((univ : Finset (Fin (L * L))).filter fun k => k.1 < m) ∪ {km})
              (univ.filter fun k => m + 1 ≤ k.1) :=
            disjoint_left.mpr fun k h1 h2 => by
              simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, km, Fin.ext_iff] at h1 h2
              omega
          conv_lhs => rw [hpart, prod_union hd2, prod_union hd1, prod_singleton]
        · intro b _ hne; simp [K, hne.symm]
        · intro h; exact absurd (mem_univ _) h
      · intro idx _ hne
        rw [push, sum_eq_zero fun b _ => by
          dsimp only [K]
          rw [if_neg (fun h => hne (eqvZ.injective (by
            rw [Equiv.apply_symm_apply]; exact funext fun j => (h.1 j).symm))), zero_mul, mul_zero],
          mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · simp only [stepErr, dif_pos ht]
      rw [if_neg (show rowMajor L ⟨L * L - 1 - t, by omega⟩ ∈ S → False from hvS)]
      change residErr v (winSet L w km \ S) (oldSet L w km \ S) ∅ u = _
      rw [residErr_empty_eq]
      rw [Equiv.sum_comp eqvZ (fun zA : ↥A → Bool =>
        marginalBorn A u zA *
        |(2 * condProb u A v zA - 1) -
          (2 * condProb u (winSet L w km \ S) v (fun j =>
            zA ⟨j.1, mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp j.2).1).1, (mem_sdiff.mp j.2).2⟩⟩) - 1)|)]
      let B' := winSet L w km \ S
      let R' := oldSet L w km \ S
      have hA_eq : A = B' ∪ R' := by
        ext x; simp only [A, B', R', winSet, oldSet, mem_sdiff, mem_union, mem_filter]
        constructor
        · rintro ⟨hx, hxS⟩; by_cases h : (rowMajor L km).1.1 ≤ x.1.1 + w
          · exact Or.inl ⟨⟨hx, h⟩, hxS⟩
          · exact Or.inr ⟨⟨hx, by omega⟩, hxS⟩
        · rintro (⟨⟨hx, _⟩, hxS⟩ | ⟨⟨hx, _⟩, hxS⟩) <;> exact ⟨hx, hxS⟩
      have hBR_disj : Disjoint B' R' := disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp (mem_sdiff.mp h1).1).2
        have := (mem_filter.mp (mem_sdiff.mp h2).1).2; omega
      let eqvBR : (↥B' → Bool) × (↥R' → Bool) ≃ (↥A → Bool) :=
        { toFun := fun ⟨zB, zR⟩ j =>
            if h : j.1 ∈ B' then zB ⟨j.1, h⟩
            else zR ⟨j.1, (mem_union.mp (hA_eq ▸ j.2)).resolve_left h⟩
          invFun := fun zA =>
            (fun j => zA ⟨j.1, hA_eq.symm ▸ mem_union_left R' j.2⟩,
             fun j => zA ⟨j.1, hA_eq.symm ▸ mem_union_right B' j.2⟩)
          left_inv := fun ⟨zB, zR⟩ => Prod.ext (funext fun j => by simp [j.2])
            (funext fun j => by simp [disjoint_right.mp hBR_disj j.2])
          right_inv := fun zA => funext fun j => by by_cases h : j.1 ∈ B' <;> simp [h] }
      rw [← Equiv.sum_comp eqvBR, Fintype.sum_prod_type]
      refine sum_congr rfl fun zB _ => sum_congr rfl fun zR _ => ?_
      have hcp_id : ∀ (C' : Finset (Site L)) (zC : ↥C' → Bool),
          2 * condProb u C' v zC - 1 = windowMean v C' u zC := fun C' zC => by
        unfold condProb; ring
      rw [hcp_id, hcp_id]
      have hresB : (fun j : ↥B' => eqvBR (zB, zR) ⟨j.1, mem_sdiff.mpr
          ⟨(mem_filter.mp (mem_sdiff.mp j.2).1).1, (mem_sdiff.mp j.2).2⟩⟩) = zB :=
        funext fun j => by simp [eqvBR, j.2]
      rw [hresB]
      have hden_abs : |marginalBorn A u (eqvBR (zB, zR))| = marginalBorn A u (eqvBR (zB, zR)) :=
        abs_of_nonneg (marginalBorn_nonneg A u _)
      rw [← hden_abs, ← abs_mul, mul_sub]
      refine congrArg abs ?_
      have hiff : ∀ x : Site L → Bool,
          ((∀ j : ↥B', x j.1 = zB j) ∧ (∀ j : ↥R', x j.1 = zR j)) ↔
            (∀ j : ↥A, x j.1 = eqvBR (zB, zR) j) := fun x => by
        constructor
        · rintro ⟨h1, h2⟩ j; by_cases hj : j.1 ∈ B'
          · simpa [eqvBR, hj] using h1 ⟨j.1, hj⟩
          · simpa [eqvBR, hj] using h2 ⟨j.1, (mem_union.mp (hA_eq ▸ j.2)).resolve_left hj⟩
        · intro h
          exact ⟨fun j => by simpa [eqvBR, j.2] using h ⟨j.1, hA_eq.symm ▸ mem_union_left R' j.2⟩,
            fun j => by simpa [eqvBR, disjoint_right.mp hBR_disj j.2] using h ⟨j.1, hA_eq.symm ▸ mem_union_right B' j.2⟩⟩
      let den := marginalBorn A u (eqvBR (zB, zR))
      have hlhs : residEntry v B' R' u zB zR =
          (∑ x : Site L → Bool,
            if ∀ j : ↥A, x j.1 = eqvBR (zB, zR) j then circuitBorn u x * signBit (x v) else 0) -
          den * windowMean v B' u zB := by
        simp only [residEntry, den, marginalBorn_eq_sum_bits, Finset.sum_mul, ← sum_sub_distrib, hiff]
        refine sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hlhs]
      refine congrArg (fun a => a - den * windowMean v B' u zB) ?_
      by_cases h0 : den = 0
      · rw [show marginalBorn A u (eqvBR (zB, zR)) = 0 from h0, zero_mul]
        have hsum0 : (∑ x : Site L → Bool,
            if ∀ j : ↥A, x j.1 = eqvBR (zB, zR) j then circuitBorn u x else 0) = 0 := by
          simpa [den, marginalBorn_eq_sum_bits] using h0
        refine sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
            split_ifs; exact circuitBorn_nonneg u y; exact le_rfl).mp hsum0 x (mem_univ x)
          rw [show circuitBorn u x = 0 by simpa [hx] using this, zero_mul]
        · rfl
      · simp only [windowMean, den, if_neg h0, mul_div_cancel₀ _ h0]

/-- Independent bias-`q` fill on erased sites `S`, copying retained bits on `univ \ S`. -/
def retainedFill {L : ℕ} (S : Finset (Site L)) (q : ℝ)
    (z : ↥((univ \ S : Finset (Site L))) → Bool) (y : Site L → Bool) : ℝ :=
  (if ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j then 1 else 0) *
    ∏ j ∈ S, bit q (y j)

theorem retainedFill_stochastic {L : ℕ} (S : Finset (Site L)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Stochastic (retainedFill S q) := by
  refine ⟨fun z y => mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun j _ => by
    cases y j <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;> linarith), fun z => ?_⟩
  let eqvY : (↥S → Bool) ≃ {y : Site L → Bool // ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j} :=
    { toFun := fun f => ⟨fun v => if h : v ∈ S then f ⟨v, h⟩
          else z ⟨v, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩,
        fun j => by simp [(mem_sdiff.mp j.2).2]⟩
      invFun := fun y j => y.1 j.1
      left_inv := fun f => funext fun j => by simp [j.2]
      right_inv := fun y => Subtype.ext (funext fun v => by
        by_cases h : v ∈ S; simp [h]; simpa [h] using (y.2 ⟨v, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩).symm) }
  rw [show (∑ y : Site L → Bool, retainedFill S q z y) =
      ∑ y : {y : Site L → Bool // ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j},
        ∏ j ∈ S, bit q (y.1 j) from by
    have hsub := Finset.sum_coe_sort (univ.filter fun y : Site L → Bool =>
        ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j) (fun y => ∏ j ∈ S, bit q (y j))
    let eS : {y // y ∈ univ.filter fun y : Site L → Bool =>
        ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j} ≃
        {y : Site L → Bool // ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j} :=
      Equiv.subtypeEquivRight fun _ => by simp only [mem_filter, mem_univ, true_and]
    rw [show (∑ y : {y : Site L → Bool // ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j},
          ∏ j ∈ S, bit q (y.1 j)) =
        ∑ y : {y // y ∈ univ.filter fun y : Site L → Bool =>
          ∀ j : ↥((univ \ S : Finset (Site L))), y j.1 = z j}, ∏ j ∈ S, bit q (y.1 j) from
      (Equiv.sum_comp eS (fun y => ∏ j ∈ S, bit q (y.1 j))).symm, hsub, Finset.sum_filter]
    refine sum_congr rfl fun y _ => by simp [retainedFill]]
  rw [← Equiv.sum_comp eqvY]
  have hterm : ∀ f : ↥S → Bool, (∏ j ∈ S, bit q ((eqvY f).1 j)) = ∏ j : ↥S, bit q (f j) := fun f => by
    rw [← Finset.prod_coe_sort S]
    exact prod_congr rfl fun j _ => by simp [eqvY, j.2]
  simp_rw [hterm, ← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp [bit]

theorem push_retainedFill_marginalBorn {L d : ℕ} (u : CircuitSpace L d)
    (S : Finset (Site L)) (q : ℝ) (y : Site L → Bool) :
    push (marginalBorn (univ \ S) u) (retainedFill S q) y =
      retained (circuitBorn u) S y * ∏ i ∈ S, bit q (y i) := by
  rw [push, Finset.sum_eq_single (fun j : ↥((univ \ S : Finset (Site L))) => y j.1)]
  · simp only [retainedFill, eq_self_iff_true, implies_true, ↓reduceIte, one_mul, ← mul_assoc]
    congr 1
    rw [marginalBorn_eq_sum_bits, retained]
    refine Finset.sum_congr rfl fun (x : Site L → Bool) _ => ?_
    by_cases h : ∀ i : ↥((univ \ S : Finset (Site L))), x i.1 = y i.1
    · rw [if_pos h, prod_eq_one (fun i hi => by rw [if_pos (h ⟨i, hi⟩)]), mul_one]
    · rw [if_neg h]; push_neg at h; obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero i.2 (if_neg hi), mul_zero]
  · intro z _ hne
    rw [retainedFill, if_neg (fun h => hne (funext fun j => (h j).symm))]; ring
  · intro h; exact absurd (mem_univ _) h

/-! ### 3. Block-row geometry, mask splitting, and `rowSampler_regionalSite` -/

private theorem block_fst_lt_of_lt {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    {v : Site L} (hb : (siteBlock L d v).1 < numBlocks L d / 10) :
    v.1.1 < L / 5 := by
  set K := blockSide d
  set N := numBlocks L d
  set M := numCells L d
  have hM := numCells_pos hd hL
  have hML := numCells_le_L hd hL
  have hq := (cellWidth_bounds hd hL).2
  have hv_lt : v.1.1 < partStart L M (partIdx L M v.1.1 + 1) :=
    ((partStart_le_iff hM hML v.1.2 (partIdx_lt hM hML v.1.2)).mpr rfl).2
  have hc_le : partIdx L M v.1.1 + 1 ≤ (N / 10) * K := by
    have hd1 : partIdx L M v.1.1 / K + 1 ≤ N / 10 := hb
    have hK := blockSide_pos d
    have := Nat.div_add_mod (partIdx L M v.1.1) K
    have := Nat.mod_lt (partIdx L M v.1.1) hK
    nlinarith
  have hps := partStart_add_le (L := L) (M := M) (Nat.zero_le ((N / 10) * K))
  rw [partStart_zero, zero_add, Nat.sub_zero] at hps
  have hps_le : partStart L M ((N / 10) * K) ≤ (N / 10) * (40 * d * K) := by
    have hqM : L / M < 40 * d := hq
    have : (N / 10) * K * (L / M + 1) ≤ (N / 10) * K * (40 * d) := Nat.mul_le_mul_left _ (by omega)
    linarith [show (N / 10) * K * (40 * d) = (N / 10) * (40 * d * K) by ring]
  have hNL : 20 * d * K * N ≤ L := Nat.mul_div_le L (20 * d * K)
  have hm := hv_lt.trans_le (partStart_mono hc_le)
  have h5 : 5 * (v.1.1 + 1) ≤ L := by
    have h1 : 5 * (v.1.1 + 1) ≤ 5 * ((N / 10) * (40 * d * K)) := Nat.mul_le_mul_left 5 (by omega)
    have h2 : (N / 10) * 10 ≤ N := Nat.div_mul_le_self N 10
    calc 5 * (v.1.1 + 1) ≤ 5 * ((N / 10) * (40 * d * K)) := h1
      _ = (20 * d * K) * ((N / 10) * 10) := by ring
      _ ≤ (20 * d * K) * N := Nat.mul_le_mul_left _ h2
      _ ≤ L := hNL
  omega

private theorem block_fst_ge_half {L d : ℕ} (hd : 1 ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (hN20 : 20 ≤ numBlocks L d) {v : Site L}
    (hb : numBlocks L d - numBlocks L d / 10 ≤ (siteBlock L d v).1) :
    L / 2 ≤ v.1.1 := by
  set K := blockSide d
  set N := numBlocks L d
  set M := numCells L d
  have hK := blockSide_pos d
  have hM := numCells_pos hd hL
  have hML := numCells_le_L hd hL
  have hq := (cellWidth_bounds hd hL).2
  have hv_ge : partStart L M (partIdx L M v.1.1) ≤ v.1.1 :=
    ((partStart_le_iff hM hML v.1.2 (partIdx_lt hM hML v.1.2)).mpr rfl).1
  have hc_ge : (N - N / 10) * K ≤ partIdx L M v.1.1 := by
    have h1 : (N - N / 10) * K ≤ (partIdx L M v.1.1 / K) * K := Nat.mul_le_mul_right K hb
    have h2 : (partIdx L M v.1.1 / K) * K ≤ partIdx L M v.1.1 := Nat.div_mul_le_self _ K
    exact h1.trans h2
  have hM_eq : M = N * K := rfl
  have hleM : (N - N / 10) * K ≤ M := hM_eq ▸ Nat.mul_le_mul_right K (Nat.sub_le N _)
  have hps := partStart_add_le (L := L) (M := M) hleM
  rw [partStart_end hM] at hps
  have hsub : M - (N - N / 10) * K = (N / 10) * K := by
    rw [hM_eq, ← Nat.sub_mul]; congr 1; omega
  rw [hsub] at hps
  have hgap : (N / 10) * K * (L / M + 1) ≤ (N / 10) * (40 * d * K) := by
    have hqM : L / M < 40 * d := hq
    have : (N / 10) * K * (L / M + 1) ≤ (N / 10) * K * (40 * d) := Nat.mul_le_mul_left _ (by omega)
    linarith [show (N / 10) * K * (40 * d) = (N / 10) * (40 * d * K) by ring]
  have hNL : 20 * d * K * N ≤ L := Nat.mul_div_le L (20 * d * K)
  have h5 : 5 * ((N / 10) * (40 * d * K)) ≤ L := by
    have h2 : (N / 10) * 10 ≤ N := Nat.div_mul_le_self N 10
    calc 5 * ((N / 10) * (40 * d * K)) = (20 * d * K) * ((N / 10) * 10) := by ring
      _ ≤ (20 * d * K) * N := Nat.mul_le_mul_left _ h2
      _ ≤ L := hNL
  have hm := (partStart_mono hc_ge).trans hv_ge
  omega

private theorem regionalHistory_zero {n N w s : ℕ} {Ls : ℝ} :
    RegionalHistory n N w s Ls 0 :=
  RegionalHistory.mix (K := Empty) Empty.elim Empty.elim (fun e => e.elim)
    (by simp) (fun e => e.elim) (by simp)

private theorem singleData_zero {M : ℕ} : SingleData M 0 0 0 := by
  simpa using SingleData.mix (M := M) (K := Empty) Empty.elim Empty.elim Empty.elim Empty.elim
    (fun e => e.elim) (fun e => e.elim)

/-- Restricted mask weight of `SA ⊆ A` inside a subset `A`. -/
def subMask {I : Type*} [DecidableEq I] (γ : ℝ) (A SA : Finset I) : ℝ :=
  γ ^ SA.card * (1 - γ) ^ (A \ SA).card

theorem subMask_nonneg {I : Type*} [DecidableEq I] {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (A SA : Finset I) : 0 ≤ subMask γ A SA :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

theorem subMask_sum_one {I : Type*} [DecidableEq I] (γ : ℝ) (A : Finset I) :
    ∑ SA ∈ A.powerset, subMask γ A SA = 1 := by
  have h := prod_add (fun _ : I => γ) (fun _ => 1 - γ) A
  simpa [subMask] using h.symm

private theorem maskWeight_split_disjoint {I : Type*} [DecidableEq I] [Fintype I]
    (γ : ℝ) (A C : Finset I) (hAC : Disjoint A C) (g : Finset I → Finset I → ℝ) :
    ∑ S : Finset I, maskWeight γ S * g (S ∩ A) (S ∩ C) =
      ∑ SA ∈ A.powerset, ∑ SC ∈ C.powerset, subMask γ A SA * subMask γ C SC * g SA SC := by
  let D := (univ : Finset I) \ (A ∪ C)
  let eqv : (↥A.powerset × ↥C.powerset) × ↥D.powerset ≃ Finset I :=
    { toFun := fun ⟨⟨SA, SC⟩, SD⟩ => SA.1 ∪ SC.1 ∪ SD.1
      invFun := fun S => ⟨⟨⟨S ∩ A, mem_powerset.mpr inter_subset_right⟩,
          ⟨S ∩ C, mem_powerset.mpr inter_subset_right⟩⟩,
        ⟨S ∩ D, mem_powerset.mpr inter_subset_right⟩⟩
      left_inv := fun ⟨⟨SA, SC⟩, SD⟩ => by
        have hA := mem_powerset.mp SA.2; have hC := mem_powerset.mp SC.2; have hD := mem_powerset.mp SD.2
        refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext ?_) <;>
          ext x <;> simp only [mem_inter, mem_union, D, mem_sdiff, mem_univ, true_and]
        · exact ⟨fun ⟨hx, hxA⟩ => hx.elim (fun h => h.elim id (fun hC' => absurd (hC hC')
              (disjoint_left.mp hAC hxA))) (fun hD' => absurd (mem_union_left C hxA) (mem_sdiff.mp (hD hD')).2),
            fun h => ⟨Or.inl (Or.inl h), hA h⟩⟩
        · exact ⟨fun ⟨hx, hxC⟩ => hx.elim (fun h => h.elim (fun hA' => absurd (hA hA')
              (disjoint_right.mp hAC hxC)) id) (fun hD' => absurd (mem_union_right A hxC) (mem_sdiff.mp (hD hD')).2),
            fun h => ⟨Or.inl (Or.inr h), hC h⟩⟩
        · exact ⟨fun ⟨hx, hxn⟩ => hx.elim (fun h => h.elim (fun hA' => absurd (Or.inl (hA hA')) hxn)
              (fun hC' => absurd (Or.inr (hC hC')) hxn)) id,
            fun h => ⟨Or.inr h, by simpa only [mem_union] using (mem_sdiff.mp (hD h)).2⟩⟩
      right_inv := fun S => by
        ext x; simp only [mem_union, mem_inter, D, mem_sdiff, mem_univ, true_and]
        by_cases hA : x ∈ A <;> by_cases hC : x ∈ C <;> simp [hA, hC] }
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  have hfac : ∀ (SA : ↥A.powerset) (SC : ↥C.powerset) (SD : ↥D.powerset),
      maskWeight γ (eqv ((SA, SC), SD)) * g (eqv ((SA, SC), SD) ∩ A) (eqv ((SA, SC), SD) ∩ C) =
      (subMask γ A SA.1 * subMask γ C SC.1 * g SA.1 SC.1) * subMask γ D SD.1 := by
    intro SA SC SD
    have hA := mem_powerset.mp SA.2; have hC := mem_powerset.mp SC.2; have hD := mem_powerset.mp SD.2
    have hiA : eqv ((SA, SC), SD) ∩ A = SA.1 := congrArg (fun p => p.1.1.1) (eqv.left_inv ((SA, SC), SD))
    have hiC : eqv ((SA, SC), SD) ∩ C = SC.1 := congrArg (fun p => p.1.2.1) (eqv.left_inv ((SA, SC), SD))
    rw [hiA, hiC]
    have hdAC : Disjoint SA.1 SC.1 := hAC.mono hA hC
    have hdAD : Disjoint (SA.1 ∪ SC.1) SD.1 := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_sdiff.mp (hD h2)).2
      exact this ((mem_union.mp h1).elim (fun h => mem_union_left C (hA h)) (fun h => mem_union_right A (hC h)))
    have hcard_S : (SA.1 ∪ SC.1 ∪ SD.1).card = SA.1.card + SC.1.card + SD.1.card := by
      rw [card_union_of_disjoint hdAD, card_union_of_disjoint hdAC]
    have hcomp_eq : (univ \ (SA.1 ∪ SC.1 ∪ SD.1)) = (A \ SA.1) ∪ (C \ SC.1) ∪ (D \ SD.1) := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, mem_union, D]
      constructor
      · intro hx; by_cases hxA : x ∈ A
        · exact Or.inl (Or.inl ⟨hxA, fun h => hx (Or.inl (Or.inl h))⟩)
        · by_cases hxC : x ∈ C
          · exact Or.inl (Or.inr ⟨hxC, fun h => hx (Or.inl (Or.inr h))⟩)
          · exact Or.inr ⟨fun h => h.elim hxA hxC, fun h => hx (Or.inr h)⟩
      · rintro ((⟨hxA, hxn⟩ | ⟨hxC, hxn⟩) | ⟨hxn, hxnD⟩) ((h1 | h2) | h3)
        · exact hxn h1
        · exact disjoint_left.mp hAC hxA (hC h2)
        · exact (mem_sdiff.mp (hD h3)).2 (mem_union_left C hxA)
        · exact disjoint_right.mp hAC hxC (hA h1)
        · exact hxn h2
        · exact (mem_sdiff.mp (hD h3)).2 (mem_union_right A hxC)
        · exact hxn (Or.inl (hA h1))
        · exact hxn (Or.inr (hC h2))
        · exact hxnD h3
    have hcard_c : (univ \ (SA.1 ∪ SC.1 ∪ SD.1)).card =
        (A \ SA.1).card + (C \ SC.1).card + (D \ SD.1).card := by
      rw [hcomp_eq, card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (by
            rcases mem_union.mp h1 with h | h
            · exact mem_union_left C (mem_sdiff.mp h).1
            · exact mem_union_right A (mem_sdiff.mp h).1)),
        card_union_of_disjoint (hAC.mono sdiff_subset sdiff_subset)]
    simp only [maskWeight, subMask, eqv, Equiv.coe_fn_mk, hcard_S, hcard_c, pow_add]
    ring
  simp_rw [hfac, ← Finset.mul_sum, Finset.sum_coe_sort D.powerset (subMask γ D), subMask_sum_one, mul_one,
    Fintype.sum_prod_type]
  rw [Finset.sum_coe_sort A.powerset (fun SA => ∑ SC : ↥C.powerset, subMask γ A SA * subMask γ C SC.1 * g SA SC.1)]
  exact sum_congr rfl fun SA _ => Finset.sum_coe_sort C.powerset (fun SC => subMask γ A SA * subMask γ C SC * g SA SC)

/-- Weight of a Boolean indicator grid `hit : Fin h → Fin N → Bool`. -/
def hitWeight {h N : ℕ} (γ : ℝ) (hit : Fin h → Fin N → Bool) : ℝ :=
  ∏ r : Fin h, ∏ c : Fin N, if hit r c then γ else 1 - γ

/-- Number of rows in `Fin h` having at least one `true` entry. -/
def hitCount {h N : ℕ} (hit : Fin h → Fin N → Bool) : ℕ :=
  ((univ : Finset (Fin h)).filter fun r => ∃ c : Fin N, hit r c = true).card

private theorem hitWeight_nonneg {h N : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hit : Fin h → Fin N → Bool) : 0 ≤ hitWeight γ hit :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> linarith

private theorem row_hit_sum (N : ℕ) (γ : ℝ) :
    (∑ row : Fin N → Bool, if (∀ c, row c = false) then (∏ c : Fin N, if row c then γ else 1 - γ) else 0) =
      (1 - γ) ^ N ∧
    (∑ row : Fin N → Bool, if (∃ c, row c = true) then (∏ c : Fin N, if row c then γ else 1 - γ) else 0) =
      1 - (1 - γ) ^ N := by
  have hall : (∑ row : Fin N → Bool, ∏ c : Fin N, if row c then γ else 1 - γ) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => if b then γ else 1 - γ)]
    exact prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp
  have hzero : (∑ row : Fin N → Bool,
      if (∀ c, row c = false) then (∏ c : Fin N, if row c then γ else 1 - γ) else 0) = (1 - γ) ^ N := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro row _ hne
      exact if_neg fun h => hne (funext h)
    · intro h; exact absurd (mem_univ _) h
  refine ⟨hzero, ?_⟩
  have hadd : (∑ row : Fin N → Bool,
        if (∀ c, row c = false) then (∏ c : Fin N, if row c then γ else 1 - γ) else 0) +
      (∑ row : Fin N → Bool,
        if (∃ c, row c = true) then (∏ c : Fin N, if row c then γ else 1 - γ) else 0) = 1 := by
    rw [← sum_add_distrib]
    conv_rhs => rw [← hall]
    refine sum_congr rfl fun row _ => ?_
    by_cases h : ∀ c, row c = false
    · rw [if_pos h, if_neg (by push_neg; intro c; simp [h c]), add_zero]
    · push_neg at h; obtain ⟨c, hc⟩ := h
      have hct : row c = true := by cases hr : row c; exact absurd hr hc; rfl
      rw [if_neg (fun ha => absurd (ha c) hc), if_pos ⟨c, hct⟩, zero_add]
  linarith

private theorem sum_hitWeight_eq_trials (N : ℕ) (γ : ℝ) :
    ∀ (h : ℕ) (f : ℕ → ℝ),
      (∑ hit : Fin h → Fin N → Bool, hitWeight γ hit * f (hitCount hit)) =
        trials (1 - (1 - γ) ^ N) h f := by
  intro h; induction h with
  | zero =>
    intro f
    have hc : ∀ hit : Fin 0 → Fin N → Bool, hitCount hit = 0 := fun _ => by simp [hitCount]
    simp [hitWeight, hc, trials]
  | succ h ih =>
    intro f
    let eqv : (Fin N → Bool) × (Fin h → Fin N → Bool) ≃ (Fin (h + 1) → Fin N → Bool) :=
      { toFun := fun ⟨r0, rest⟩ i => Fin.cases r0 rest i
        invFun := fun hit => (hit 0, fun i => hit i.succ)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun hit => funext fun i => Fin.cases rfl (fun _ => rfl) i }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    have hstep : ∀ (r0 : Fin N → Bool) (rest : Fin h → Fin N → Bool),
        hitWeight γ (eqv (r0, rest)) * f (hitCount (eqv (r0, rest))) =
        (∏ c : Fin N, if r0 c then γ else 1 - γ) *
          (hitWeight γ rest * (if ∃ c, r0 c = true then f (hitCount rest + 1) else f (hitCount rest))) := by
      intro r0 rest
      have hw : hitWeight γ (eqv (r0, rest)) =
          (∏ c : Fin N, if r0 c then γ else 1 - γ) * hitWeight γ rest := by
        simp [hitWeight, Fin.prod_univ_succ, eqv]
      have hcnt : hitCount (eqv (r0, rest)) =
          if ∃ c, r0 c = true then hitCount rest + 1 else hitCount rest := by
        simp only [hitCount]
        have himg : ((univ : Finset (Fin (h + 1))).filter fun r => ∃ c, eqv (r0, rest) r c = true) =
            (if ∃ c, r0 c = true then {0} else ∅) ∪
              ((univ : Finset (Fin h)).filter fun r => ∃ c, rest r c = true).image Fin.succ := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i
          · by_cases h0 : ∃ c, r0 c = true <;> simp [h0, eqv]
          · by_cases h0 : ∃ c, r0 c = true <;> simp [h0, eqv, Fin.succ_ne_zero]
        rw [himg]
        by_cases h0 : ∃ c, r0 c = true
        · rw [if_pos h0, if_pos h0, ← insert_eq, card_insert_of_not_mem (by simp),
            card_image_of_injective _ (Fin.succ_injective h)]
        · rw [if_neg h0, if_neg h0, empty_union, card_image_of_injective _ (Fin.succ_injective h)]
      rw [hw, hcnt, mul_assoc]; split_ifs <;> rfl
    simp_rw [hstep]
    have hsplit : ∀ r0 : Fin N → Bool,
        (∑ rest : Fin h → Fin N → Bool, (∏ c : Fin N, if r0 c then γ else 1 - γ) *
          (hitWeight γ rest * (if ∃ c, r0 c = true then f (hitCount rest + 1) else f (hitCount rest)))) =
        (if ∀ c, r0 c = false then (∏ c : Fin N, if r0 c then γ else 1 - γ) else 0) *
          trials (1 - (1 - γ) ^ N) h f +
        (if ∃ c, r0 c = true then (∏ c : Fin N, if r0 c then γ else 1 - γ) else 0) *
          trials (1 - (1 - γ) ^ N) h (fun k => f (k + 1)) := by
      intro r0; rw [← Finset.mul_sum]
      by_cases h0 : ∃ c, r0 c = true
      · simp only [if_pos h0, ih (fun k => f (k + 1))]
        obtain ⟨c, hc⟩ := h0
        rw [if_neg (fun ha => by rw [ha c] at hc; exact Bool.false_ne_true hc), zero_mul, zero_add]
      · simp only [if_neg h0, ih f]
        have ha : ∀ c, r0 c = false := fun c => by
          cases hr : r0 c; rfl; exact absurd ⟨c, hr⟩ h0
        rw [if_pos ha, zero_mul, add_zero]
    rw [sum_congr rfl fun r0 _ => hsplit r0, sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      (row_hit_sum N γ).1, (row_hit_sum N γ).2, trials]
    ring

private def permBlockErr {L d : ℕ} (i_tgt : Site L) (B R : Finset (Site L))
    (m : ℕ) (Q : Fin m → Point) (σ : Equiv.Perm (Fin m)) (j s : ℕ) : ℝ :=
  (∏ t : Fin j, ((blockSites L d (if h : t.1 < m then Q (σ ⟨t.1, h⟩) else (0, 0))).card : ℝ)⁻¹) *
    ∑ x : (t : Fin j) → ↥(blockSites L d (if h : t.1 < m then Q (σ ⟨t.1, h⟩) else (0, 0))),
      ∫ u, residErr (d := d) i_tgt B R
        ((univ.image fun t : Fin j => (x t).1) ∪
          ((univ : Finset (Fin m)).filter fun t => m - s ≤ t.1).biUnion
            fun t => blockSites L d (Q (σ t))) u ∂circuitMeasure L d

private def blockSubErr {L d : ℕ} (i_tgt : Site L) (B R : Finset (Site L))
    (m : ℕ) (Q : Fin m → Point) (j s : ℕ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin m), permBlockErr (d := d) i_tgt B R m Q σ j s

private theorem sum_swap_inner {A B C : Type*} [Fintype A] [Fintype B] (sC : Finset C)
    (wA : ℝ) (wB : B → ℝ) (wC : C → ℝ) (f : A → B → C → ℝ) :
    ∑ a : A, wA * ∑ b : B, wB b * ∑ c ∈ sC, wC c * f a b c =
      ∑ b : B, wB b * ∑ c ∈ sC, wC c * ∑ a : A, wA * f a b c := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring

private theorem rep_avg_eq_blockSubErr {L d h N m : ℕ}
    (i_tgt : Site L) (B' R : Finset (Site L))
    (hblk_pos : ∀ (r : Fin h) (c : Fin N), 0 < (blockSites L d (r.1, c.1)).card)
    (pQ : Fin m → Fin h × Fin N) (hpQ : Function.Injective pQ) :
    let Rep := (p : Fin h × Fin N) → ↥(blockSites L d (p.1.1, p.2.1))
    let repW : ℝ := ∏ p : Fin h × Fin N, ((blockSites L d (p.1.1, p.2.1)).card : ℝ)⁻¹
    let Q : Fin m → Point := fun idx => ((pQ idx).1.1, (pQ idx).2.1)
    (∑ rep : Rep, repW * ∫ u, residErr (d := d) i_tgt B' R
        (univ.image fun idx : Fin m => (rep (pQ idx)).1) u ∂circuitMeasure L d) =
      blockSubErr (d := d) i_tgt B' R m Q m 0 := by
  intro Rep repW Q
  let used : Finset (Fin h × Fin N) := univ.image pQ
  let eqvRep : ((p : ↥used) → ↥(blockSites L d (p.1.1.1, p.1.2.1))) ×
      ((p : ↥(univ \ used)) → ↥(blockSites L d (p.1.1.1, p.1.2.1))) ≃ Rep :=
    { toFun := fun ⟨f, g⟩ p => if hp : p ∈ used then f ⟨p, hp⟩
          else g ⟨p, mem_sdiff.mpr ⟨mem_univ p, hp⟩⟩
      invFun := fun rep => (fun p => rep p.1, fun p => rep p.1)
      left_inv := fun ⟨f, g⟩ => Prod.ext (funext fun p => by simp [p.2])
        (funext fun p => by simp [(mem_sdiff.mp p.2).2])
      right_inv := fun rep => funext fun p => by by_cases hp : p ∈ used <;> simp [hp] }
  let wU : ℝ := ∏ p : ↥used, ((blockSites L d (p.1.1.1, p.1.2.1)).card : ℝ)⁻¹
  let wC : ℝ := ∏ p : ↥(univ \ used), ((blockSites L d (p.1.1.1, p.1.2.1)).card : ℝ)⁻¹
  have hrep_split : repW = wU * wC := by
    dsimp only [repW, wU, wC]
    rw [Finset.prod_coe_sort used (fun p : Fin h × Fin N => ((blockSites L d (p.1.1, p.2.1)).card : ℝ)⁻¹),
      Finset.prod_coe_sort (univ \ used) (fun p : Fin h × Fin N => ((blockSites L d (p.1.1, p.2.1)).card : ℝ)⁻¹),
      ← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ used)]
  have hwC1 : ∑ _g : (p : ↥(univ \ used)) → ↥(blockSites L d (p.1.1.1, p.1.2.1)), wC = 1 := by
    rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact prod_eq_one fun p _ => by
      rw [Fintype.card_coe, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hblk_pos p.1.1 p.1.2).ne')]
  have hmargin : (∑ rep : Rep, repW * ∫ u, residErr (d := d) i_tgt B' R
        (univ.image fun idx : Fin m => (rep (pQ idx)).1) u ∂circuitMeasure L d) =
      wU * ∑ f : (p : ↥used) → ↥(blockSites L d (p.1.1.1, p.1.2.1)),
        ∫ u, residErr (d := d) i_tgt B' R
          (univ.image fun p : ↥used => (f p).1) u ∂circuitMeasure L d := by
    rw [← Equiv.sum_comp eqvRep, Fintype.sum_prod_type, Finset.mul_sum]
    refine sum_congr rfl fun f _ => ?_
    have himg : ∀ g, (univ.image fun idx : Fin m => (eqvRep (f, g) (pQ idx)).1) =
        univ.image fun p : ↥used => (f p).1 := fun g => by
      ext v; simp only [mem_image, mem_univ, true_and, eqvRep, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨idx, rfl⟩
        have hpu : pQ idx ∈ used := mem_image_of_mem _ (mem_univ idx)
        exact ⟨⟨pQ idx, hpu⟩, by simp [hpu]⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩
        obtain ⟨idx, _, rfl⟩ := mem_image.mp hp
        exact ⟨idx, by simp [hp]⟩
    simp_rw [himg, hrep_split, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hwC1, one_mul]
  rw [hmargin]
  have hperm_eq : ∀ σ : Equiv.Perm (Fin m),
      permBlockErr (d := d) i_tgt B' R m Q σ m 0 =
      wU * ∑ f : (p : ↥used) → ↥(blockSites L d (p.1.1.1, p.1.2.1)),
        ∫ u, residErr (d := d) i_tgt B' R
          (univ.image fun p : ↥used => (f p).1) u ∂circuitMeasure L d := by
    intro σ
    unfold permBlockErr
    let eIdx : Fin m ≃ ↥used :=
      Equiv.ofBijective (fun idx : Fin m => (⟨pQ (σ idx), mem_image_of_mem _ (mem_univ _)⟩ : ↥used))
        ⟨fun a b hab => σ.injective (hpQ (congrArg Subtype.val hab)),
         fun ⟨p, hp⟩ => by obtain ⟨idx, _, rfl⟩ := mem_image.mp hp; exact ⟨σ.symm idx, by simp⟩⟩
    have hpf : (∏ t : Fin m, ((blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0))).card : ℝ)⁻¹) = wU := by
      dsimp only [wU]
      rw [← Equiv.prod_comp eIdx (fun p : ↥used => ((blockSites L d (p.1.1.1, p.1.2.1)).card : ℝ)⁻¹)]
      exact prod_congr rfl fun t _ => by simp [eIdx, t.2, Q]
    let eF : ((t : Fin m) → ↥(blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0)))) ≃
        ((p : ↥used) → ↥(blockSites L d (p.1.1.1, p.1.2.1))) :=
      { toFun := fun x p => ⟨(x (eIdx.symm p)).1, by
          have hx := (x (eIdx.symm p)).2
          have heq : (eIdx (eIdx.symm p)).1 = p.1 := congrArg Subtype.val (Equiv.apply_symm_apply eIdx p)
          simpa [(eIdx.symm p).2, Q, ← heq, eIdx] using hx⟩
        invFun := fun f t => ⟨(f (eIdx t)).1, by simp [t.2, Q, eIdx]⟩
        left_inv := fun x => funext fun t => Subtype.ext (congrArg (fun a => (x a).1) (Equiv.symm_apply_apply eIdx t))
        right_inv := fun f => funext fun p => Subtype.ext (congrArg (fun a => (f a).1) (Equiv.apply_symm_apply eIdx p)) }
    rw [hpf, ← Equiv.sum_comp eF (fun f => ∫ u, residErr (d := d) i_tgt B' R
      (univ.image fun p : ↥used => (f p).1) u ∂circuitMeasure L d)]
    refine congrArg (wU * ·) (sum_congr rfl fun x _ =>
      integral_congr_ae (Filter.Eventually.of_forall fun u =>
        congrArg (fun T => residErr (d := d) i_tgt B' R T u) (by
          ext v
          simp only [mem_union, mem_image, mem_univ, true_and, mem_biUnion, mem_filter, eF, Equiv.coe_fn_mk]
          constructor
          · rintro (⟨t, rfl⟩ | ⟨t, ht, _⟩)
            · exact ⟨eIdx t, congrArg (fun a => (x a).1) (Equiv.symm_apply_apply eIdx t)⟩
            · exact absurd ht (Nat.not_le.mpr (by have := t.2; omega))
          · rintro ⟨p, rfl⟩; exact Or.inl ⟨eIdx.symm p, rfl⟩)))
  unfold blockSubErr
  simp_rw [hperm_eq]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)), one_mul]

set_option maxHeartbeats 2000000 in
/-- `RegionalSite` bound at every hybrid step `t < L * L` of the row-major sampler. -/
theorem rowSampler_regionalSite {L d w t : ℕ} {γ : ℝ}
    (hd : depthThreshold ≤ d) (hL : 20 * d * blockSide d ≤ L)
    (hN20 : 20 ≤ numBlocks L d) (hw : w ≤ L / 4) (ht : t < L * L)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    RegionalSite ((40 * d * blockSide d : ℕ) : ℝ) γ ((40 * d * blockSide d) ^ 2)
      (L * L) (numBlocks L d) w (numBlocks L d / 10)
      (∫ u, ∑ S : Finset (Site L), maskWeight γ S * stepErr (d := d) w t u S ∂circuitMeasure L d) := by
  classical
  have hd1 : 1 ≤ d := depthThreshold_ge_one.trans hd
  have hd4 : 4 ≤ d := depthThreshold_ge_four.trans hd
  have hK1 : 1 ≤ blockSide d := blockSide_pos d
  have hL20 : 20 ≤ L := by nlinarith
  have hL2 : 2 ≤ L := by omega
  set K := blockSide d
  set N := numBlocks L d
  set h := N / 10
  set k : Fin (L * L) := ⟨L * L - 1 - t, by omega⟩
  set i_tgt : Site L := rowMajor L k
  set B := winSet L w k
  set R := oldSet L w k
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S := fun S =>
    mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by linarith) _)
  have hiB : i_tgt ∉ B := fun hm => by
    have := (mem_filter.mp (mem_filter.mp hm).1).2; simp [i_tgt] at this
  have hiR : i_tgt ∉ R := fun hm => by
    have := (mem_filter.mp (mem_filter.mp hm).1).2; simp [i_tgt] at this
  have hBR : Disjoint B R := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hR_gap : ∀ r ∈ R, r.1.1 + w ≤ i_tgt.1.1 := fun r hr =>
    le_of_lt (mem_filter.mp hr).2
  have hstep_int : ∀ S : Finset (Site L),
      Integrable (fun u => maskWeight γ S * stepErr (d := d) w t u S) (circuitMeasure L d) := by
    intro S; simp only [stepErr, dif_pos ht]
    by_cases hi : i_tgt ∈ S
    · have hi' : rowMajor L ⟨L * L - 1 - t, by omega⟩ ∈ S := hi
      simp_rw [if_pos hi', mul_zero]; exact integrable_zero _ _ _
    · have hi' : rowMajor L ⟨L * L - 1 - t, by omega⟩ ∉ S := hi
      simp_rw [if_neg hi']
      exact (stat_int (residErr_stat i_tgt (B \ S) (R \ S) ∅)).const_mul _
  rw [integral_finset_sum _ (fun S _ => hstep_int S)]
  simp_rw [integral_const_mul]
  have hstep_eq : ∀ S : Finset (Site L),
      (∫ u, stepErr (d := d) w t u S ∂circuitMeasure L d) =
        if i_tgt ∈ S then 0 else ∫ u, residErr (d := d) i_tgt (B \ S) (R \ S) ∅ u ∂circuitMeasure L d := by
    intro S; simp only [stepErr, dif_pos ht]
    by_cases hi : i_tgt ∈ S
    · have hi' : rowMajor L ⟨L * L - 1 - t, by omega⟩ ∈ S := hi
      simp_rw [if_pos hi', if_pos hi, integral_zero]
    · have hi' : rowMajor L ⟨L * L - 1 - t, by omega⟩ ∉ S := hi
      simp_rw [if_neg hi', if_neg hi]; rfl
  simp_rw [hstep_eq]
  by_cases hhalf : i_tgt.1.1 < L / 2
  · -- Upper-half branch: use `h` future unread blocks `(N - h + r, 0)` in distinct rows
    left
    let P : Labels := (range h).image fun r => (N - h + r, 0)
    have hP_sub : P ⊆ grid N := fun p hp => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp; rw [mem_range] at hr
      exact grid_mem.mpr ⟨by omega, by omega⟩
    have hP_dist : Set.InjOn Prod.fst (P : Set Point) := fun p1 hp1 p2 hp2 heq => by
      obtain ⟨r1, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hp1)
      obtain ⟨r2, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hp2)
      dsimp only at heq; exact Prod.ext heq rfl
    have hP_card : P.card = h := by
      rw [card_image_of_injective _ (fun r1 r2 heq => by have := congrArg Prod.fst heq; omega), card_range]
    have hP_unread : ∀ v ∈ insert i_tgt (B ∪ R), siteBlock L d v ∉ P := fun v hv hm => by
      obtain ⟨r, _, heq⟩ := mem_image.mp hm
      have hge : L / 2 ≤ v.1.1 := block_fst_ge_half hd1 hL hN20 (by rw [← heq]; dsimp only; omega)
      rcases mem_insert.mp hv with rfl | hBRm
      · omega
      · have hpre : v ∈ preSet L k.1 := (mem_union.mp hBRm).elim (fun h1 => (mem_filter.mp h1).1)
          (fun h2 => (mem_filter.mp h2).1)
        have hlt := (mem_filter.mp hpre).2
        have hrow : v.1.1 ≤ i_tgt.1.1 := by
          dsimp only [rowMajor, Equiv.coe_fn_symm_mk] at hlt
          have hi : i_tgt.1.1 = k.1 / L := rfl
          rw [hi]; exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        omega
    let Cset : Finset (Site L) := insert i_tgt B
    have hle : (∑ S : Finset (Site L), maskWeight γ S *
          if i_tgt ∈ S then 0 else ∫ u, residErr (d := d) i_tgt (B \ S) (R \ S) ∅ u ∂circuitMeasure L d) ≤
        ∑ S : Finset (Site L), maskWeight γ S *
          (if i_tgt ∈ S ∩ Cset then 0 else ∫ u, residErr (d := d) i_tgt (B \ (S ∩ Cset)) R ∅ u ∂circuitMeasure L d) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hmw_nn S)
      have hi_iff : i_tgt ∈ S ∩ Cset ↔ i_tgt ∈ S := by simp [Cset]
      have hB_eq : B \ (S ∩ Cset) = B \ S := by
        ext v; simp only [mem_sdiff, mem_inter, Cset, mem_insert]
        exact ⟨fun ⟨hB, hn⟩ => ⟨hB, fun hS => hn ⟨hS, Or.inr hB⟩⟩, fun ⟨hB, hn⟩ => ⟨hB, fun h => hn h.1⟩⟩
      simp only [hi_iff, hB_eq]
      by_cases hi : i_tgt ∈ S
      · simp [hi]
      · simp only [if_neg hi]
        refine integral_mono (stat_int (residErr_stat i_tgt (B \ S) (R \ S) ∅))
          (stat_int (residErr_stat i_tgt (B \ S) R ∅)) fun u => ?_
        have h1 : residErr i_tgt (B \ S) (R \ S) ∅ u = residErr i_tgt (B \ S) R S u := by
          rw [← residErr_sdiff, union_empty]
        rw [h1]; exact residErr_mono i_tgt (B \ S) R ∅ S (empty_subset S) u
    have hsplit := maskWeight_split_disjoint γ Cset ∅ (disjoint_empty_right Cset)
      (fun SC _ => if i_tgt ∈ SC then 0 else ∫ u, residErr (d := d) i_tgt (B \ SC) R ∅ u ∂circuitMeasure L d)
    simp only [powerset_empty, sum_singleton, show subMask γ (∅ : Finset (Site L)) ∅ = 1 by simp [subMask],
      mul_one] at hsplit
    rw [hsplit] at hle
    refine RegionalHistory.mix (K := ↥Cset.powerset)
      (fun SC => subMask γ Cset SC.1)
      (fun SC => if i_tgt ∈ SC.1 then 0 else ∫ u, residErr (d := d) i_tgt (B \ SC.1) R ∅ u ∂circuitMeasure L d)
      (fun SC => subMask_nonneg hγ0 hγ1 Cset SC.1)
      (by rw [Finset.sum_coe_sort Cset.powerset (subMask γ Cset), subMask_sum_one])
      (fun SC => by
        dsimp only
        by_cases hi : i_tgt ∈ SC.1
        · rw [if_pos hi]; exact regionalHistory_zero
        · rw [if_neg hi, ← hP_card]
          exact residErr_regionalHistory hd hL i_tgt (B \ SC.1) R
            (fun hm => hiB (mem_sdiff.mp hm).1) hiR (hBR.mono_left sdiff_subset) hR_gap P hP_sub hP_dist
            (fun v hv => hP_unread v (by
              rcases mem_insert.mp hv with rfl | h'
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem ((mem_union.mp h').elim (fun h1 => mem_union_left R (mem_sdiff.mp h1).1)
                  (fun h2 => mem_union_right B h2)))))
      (by dsimp only; rw [Finset.sum_coe_sort Cset.powerset (fun SC => subMask γ Cset SC *
        if i_tgt ∈ SC then 0 else ∫ u, residErr (d := d) i_tgt (B \ SC) R ∅ u ∂circuitMeasure L d)]; exact hle)
  · -- Lower-half branch: use the first `h` block-rows `0 .. h - 1`, all strictly inside `R`
    right
    have hblk_in_R : ∀ (r : Fin h) (c : Fin N), blockSites L d (r.1, c.1) ⊆ R := by
      intro r c v hv
      have hsb : siteBlock L d v = (r.1, c.1) := (mem_filter.mp hv).2
      have hlt5 : v.1.1 < L / 5 := block_fst_lt_of_lt hd1 hL (by rw [hsb]; exact r.2)
      have hgap_v : v.1.1 + w < i_tgt.1.1 := by omega
      have hrow_lt : v.1.1 < i_tgt.1.1 := by omega
      have hpre_v : v ∈ preSet L k.1 := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [rowMajor, Equiv.coe_fn_symm_mk]
        have hi : i_tgt.1.1 = k.1 / L := rfl
        have h1 : (v.1.1 + 1) * L ≤ i_tgt.1.1 * L := Nat.mul_le_mul_right L hrow_lt
        have h2 : i_tgt.1.1 * L ≤ k.1 := hi ▸ Nat.div_mul_le_self k.1 L
        linarith [v.2.2]
      exact mem_filter.mpr ⟨hpre_v, hgap_v⟩
    have hblk_card : ∀ (r : Fin h) (c : Fin N),
        0 < (blockSites L d (r.1, c.1)).card ∧ (blockSites L d (r.1, c.1)).card ≤ (40 * d * K) ^ 2 := by
      intro r c
      have hg : ((r.1, c.1) : Point) ∈ grid N := grid_mem.mpr ⟨by omega, c.2⟩
      have hb := blockSites_card_bounds hd1 hL hg
      exact ⟨by nlinarith [show 1 ≤ 20 * d * K by nlinarith], hb.2⟩
    -- Pick the deterministic `min (hitCount hit) w` distinct-row blocks for each `hit`
    let pickQ (hit : Fin h → Fin N → Bool) : Fin (min (hitCount hit) w) → Fin h × Fin N := fun idx =>
      let succList : List (Fin h) := ((univ : Finset (Fin h)).filter fun r => ∃ c, hit r c = true).toList
      have hlen : succList.length = hitCount hit := length_toList _
      let r : Fin h := succList[idx.1]'(by omega)
      let c : Fin N := Classical.choose (mem_filter.mp (mem_toList.mp (List.getElem_mem (by omega : idx.1 < succList.length)))).2
      (r, c)
    have hpickQ_inj : ∀ hit, Function.Injective (fun idx => (pickQ hit idx).1) := by
      intro hit i1 i2 heq
      have hnd : (((univ : Finset (Fin h)).filter fun r => ∃ c, hit r c = true).toList).Nodup := nodup_toList _
      dsimp only [pickQ] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
    have hpickQ_hit : ∀ (hit : Fin h → Fin N → Bool) (idx : Fin (min (hitCount hit) w)),
        hit (pickQ hit idx).1 (pickQ hit idx).2 = true := fun hit idx => by
      dsimp only [pickQ]
      exact Classical.choose_spec
        (mem_filter.mp (mem_toList.mp (List.getElem_mem
          (l := ((univ : Finset (Fin h)).filter fun r => ∃ c, hit r c = true).toList)
          (n := idx.1) (by rw [length_toList]; exact lt_of_lt_of_le idx.2 (min_le_left _ _))))).2
    let Qof (hit : Fin h → Fin N → Bool) : Fin (min (hitCount hit) w) → Point :=
      fun idx => ((pickQ hit idx).1.1, (pickQ hit idx).2.1)
    -- Base case `j = 0`: `RegionalHistory` with `s` whole deleted blocks in distinct rows
    have hG_zero : ∀ (SB : Finset (Site L)) (m : ℕ) (Qrc : Fin m → Fin h × Fin N)
        (hinj : Function.Injective fun idx => (Qrc idx).1) (s : ℕ) (hsm : s ≤ m),
        let Q := fun idx => ((Qrc idx).1.1, (Qrc idx).2.1)
        RegionalHistory (L * L) N w s ((40 * d * K : ℕ) : ℝ)
          (blockSubErr (d := d) i_tgt (B \ SB) R m Q 0 s) := by
      intro SB m Qrc hinj s hsm Q
      unfold blockSubErr
      have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin m)) := Nat.cast_pos.mpr Fintype.card_pos
      refine RegionalHistory.mix (K := Equiv.Perm (Fin m))
        (fun _ => (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹)
        (fun σ => permBlockErr (d := d) i_tgt (B \ SB) R m Q σ 0 s)
        (fun _ => inv_nonneg.mpr hcard_pos.le)
        (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
        (fun σ => ?_) (by rw [Finset.mul_sum])
      let topIdx : Finset (Fin m) := univ.filter fun t => m - s ≤ t.1
      let Wdel : Finset (Site L) := topIdx.biUnion fun t => blockSites L d (Q (σ t))
      let P : Labels := topIdx.image fun t => Q (σ t)
      have hP_card : P.card = s := by
        have hQi : Function.Injective Q := fun a b hab =>
          hinj (Fin.ext (congrArg Prod.fst hab))
        rw [card_image_of_injective _ (fun a b hab => σ.injective (hQi hab))]
        have hbij : topIdx.card = (Ico (m - s) m).card :=
          Finset.card_nbij Fin.val (fun t ht => mem_Ico.mpr ⟨(mem_filter.mp ht).2, t.2⟩)
            (fun _ _ _ _ heq => Fin.ext heq)
            (fun n hn => ⟨⟨n, (mem_Ico.mp hn).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hn).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]; omega
      have hpe : permBlockErr (d := d) i_tgt (B \ SB) R m Q σ 0 s =
          ∫ u, residErr (d := d) i_tgt (B \ SB) (R \ Wdel) ∅ u ∂circuitMeasure L d := by
        unfold permBlockErr
        simp only [univ_eq_empty, prod_empty, one_mul]
        have hsum1 : (∑ x : (t : Fin 0) → ↥(blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0))),
            ∫ u, residErr (d := d) i_tgt (B \ SB) R ((univ.image fun t : Fin 0 => (x t).1) ∪ Wdel) u ∂circuitMeasure L d) =
            ∫ u, residErr (d := d) i_tgt (B \ SB) (R \ Wdel) ∅ u ∂circuitMeasure L d := by
          rw [Fintype.sum_unique]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          rw [← residErr_sdiff, union_empty, show (univ.image fun t : Fin 0 => _) ∪ Wdel = Wdel by
            ext v; simp]
        exact hsum1
      dsimp only; rw [hpe, ← hP_card]
      refine residErr_regionalHistory hd hL i_tgt (B \ SB) (R \ Wdel)
        (fun hm => hiB (mem_sdiff.mp hm).1) (fun hm => hiR (mem_sdiff.mp hm).1)
        (hBR.mono sdiff_subset sdiff_subset) (fun r hr => hR_gap r (mem_sdiff.mp hr).1)
        P (fun p hp => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hp
          exact grid_mem.mpr ⟨by dsimp only [Q]; have := (Qrc (σ t)).1.2; omega, (Qrc (σ t)).2.2⟩)
        (fun p1 hp1 p2 hp2 heq => by
          obtain ⟨t1, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hp1)
          obtain ⟨t2, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hp2)
          have h12 : σ t1 = σ t2 := hinj (Fin.ext heq)
          rw [h12])
        (fun v hv hm => by
          obtain ⟨t, ht, hsb⟩ := mem_image.mp hm
          have hv_in_W : v ∈ Wdel := mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨mem_univ _, hsb.symm⟩⟩
          have hv_in_R : v ∈ R := hblk_in_R (Qrc (σ t)).1 (Qrc (σ t)).2 (mem_filter.mpr ⟨mem_univ _, hsb.symm⟩)
          rcases mem_insert.mp hv with rfl | hBRm
          · exact hiR hv_in_R
          · rcases mem_union.mp hBRm with hBm | hRm
            · exact disjoint_left.mp hBR (mem_sdiff.mp hBm).1 hv_in_R
            · exact (mem_sdiff.mp hRm).2 hv_in_W)
    -- `SingleData` step `(j + 1, s) → (j, s), (j, s + 1)` using `swap j (m - 1 - s)`
    have hG_step : ∀ (SB : Finset (Site L)) (m : ℕ) (Qrc : Fin m → Fin h × Fin N)
        (hinj : Function.Injective fun idx => (Qrc idx).1)
        (j s : ℕ) (hjs : j + 1 + s ≤ m),
        let Q := fun idx => ((Qrc idx).1.1, (Qrc idx).2.1)
        SingleData ((40 * d * K) ^ 2)
          (blockSubErr (d := d) i_tgt (B \ SB) R m Q (j + 1) s)
          (blockSubErr (d := d) i_tgt (B \ SB) R m Q j s)
          (blockSubErr (d := d) i_tgt (B \ SB) R m Q j (s + 1)) := by
      intro SB m Qrc hinj j s hjs Q
      have hj_lt : j < m := by omega
      have htop_lt : m - (s + 1) < m := by omega
      let jm : Fin m := ⟨j, hj_lt⟩
      let tm : Fin m := ⟨m - (s + 1), htop_lt⟩
      let sw : Equiv.Perm (Fin m) := Equiv.swap jm tm
      have hperm_one : ∀ σ : Equiv.Perm (Fin m),
          SingleData ((40 * d * K) ^ 2)
            (permBlockErr (d := d) i_tgt (B \ SB) R m Q σ (j + 1) s)
            (permBlockErr (d := d) i_tgt (B \ SB) R m Q σ j s)
            (permBlockErr (d := d) i_tgt (B \ SB) R m Q (σ * sw) j (s + 1)) := by
        intro σ
        let Qj : Finset (Site L) := blockSites L d (Q (σ jm))
        let topS : Finset (Site L) := ((univ : Finset (Fin m)).filter fun t => m - s ≤ t.1).biUnion
          fun t => blockSites L d (Q (σ t))
        let eqvX : ((t : Fin j) → ↥(blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0)))) × ↥Qj ≃
            ((t : Fin (j + 1)) → ↥(blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0)))) :=
          { toFun := fun ⟨x', xj⟩ t =>
              if h' : t.1 < j then x' ⟨t.1, h'⟩
              else ⟨xj.1, by
                have htj : t.1 = j := by have := t.2; omega
                have htm : t.1 < m := by omega
                rw [dif_pos htm]
                have hfin : (⟨t.1, htm⟩ : Fin m) = jm := Fin.ext htj
                rw [hfin]; exact xj.2⟩
            invFun := fun x =>
              (fun t => x ⟨t.1, by omega⟩,
               ⟨(x ⟨j, Nat.lt_succ_self j⟩).1, by simpa [dif_pos hj_lt] using (x ⟨j, Nat.lt_succ_self j⟩).2⟩)
            left_inv := fun ⟨x', xj⟩ => Prod.ext (funext fun t => by simp [t.2]) (Subtype.ext (by simp))
            right_inv := fun x => funext fun t => Subtype.ext (by
              by_cases h' : t.1 < j
              · simp [h']
              · have htj : t = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext (by have ht2 : t.1 < j + 1 := t.2; change t.1 = j; omega)
                subst htj; simp) }
        have hsw_low : ∀ t : Fin j, σ (sw ⟨t.1, by omega⟩) = σ ⟨t.1, by omega⟩ := fun t => by
          have h1 : (⟨t.1, by omega⟩ : Fin m) ≠ jm := fun h' => by have := congrArg Fin.val h'; dsimp [jm] at this; omega
          have h2 : (⟨t.1, by omega⟩ : Fin m) ≠ tm := fun h' => by have := congrArg Fin.val h'; dsimp [tm] at this; omega
          simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
        let eqvSw : ((t : Fin j) → ↥(blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0)))) ≃
            ((t : Fin j) → ↥(blockSites L d (if h' : t.1 < m then Q ((σ * sw) ⟨t.1, h'⟩) else (0, 0)))) :=
          Equiv.piCongrRight fun t => Equiv.subtypeEquivRight fun v => by
            have ht' : t.1 < m := by omega
            simp only [dif_pos ht', Equiv.Perm.coe_mul, Function.comp_apply, hsw_low t]
        have htop_sw : ((univ : Finset (Fin m)).filter fun t => m - (s + 1) ≤ t.1).biUnion
              (fun t => blockSites L d (Q ((σ * sw) t))) = topS ∪ Qj := by
          ext v; simp only [topS, Qj, mem_biUnion, mem_filter, mem_univ, true_and, mem_union,
            Equiv.Perm.coe_mul, Function.comp_apply]
          constructor
          · rintro ⟨t, ht, hv⟩
            rcases eq_or_lt_of_le ht with heq | hlt
            · have htt : t = tm := Fin.ext heq.symm
              rw [htt, show sw tm = jm from Equiv.swap_apply_right jm tm] at hv
              exact Or.inr hv
            · have h1 : t ≠ jm := fun h' => by rw [h'] at hlt; dsimp [jm] at hlt; omega
              have h2 : t ≠ tm := fun h' => by rw [h'] at hlt; dsimp [tm] at hlt; omega
              rw [show sw t = t from Equiv.swap_apply_of_ne_of_ne h1 h2] at hv
              exact Or.inl ⟨t, by omega, hv⟩
          · rintro (⟨t, ht, hv⟩ | hv)
            · have h1 : t ≠ jm := fun h' => by rw [h'] at ht; dsimp [jm] at ht; omega
              have h2 : t ≠ tm := fun h' => by rw [h'] at ht; dsimp [tm] at ht; omega
              exact ⟨t, by omega, by rwa [show sw t = t from Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
            · exact ⟨tm, le_rfl, by rwa [show sw tm = jm from Equiv.swap_apply_right jm tm]⟩
        let prefW : ℝ := ∏ t : Fin j,
          ((blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0))).card : ℝ)⁻¹
        have hpw_sw : (∏ t : Fin j,
            ((blockSites L d (if h' : t.1 < m then Q ((σ * sw) ⟨t.1, h'⟩) else (0, 0))).card : ℝ)⁻¹) = prefW :=
          prod_congr rfl fun t _ => by
            have ht' : t.1 < m := by omega
            simp only [dif_pos ht', Equiv.Perm.coe_mul, Function.comp_apply, hsw_low t]
        have hpw_nn : 0 ≤ prefW := prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
        let Rx (x' : (t : Fin j) → ↥(blockSites L d (if h' : t.1 < m then Q (σ ⟨t.1, h'⟩) else (0, 0)))) :
            Finset (Site L) := R \ ((univ.image fun t : Fin j => (x' t).1) ∪ topS)
        have hlhs : permBlockErr (d := d) i_tgt (B \ SB) R m Q σ (j + 1) s =
            ∑ x', prefW * ((∑ xj : ↥Qj, ∫ u, residErr (d := d) i_tgt (B \ SB) (Rx x') {xj.1} u ∂circuitMeasure L d) /
              (Qj.card : ℝ)) := by
          unfold permBlockErr
          rw [Fin.prod_univ_castSucc, ← Equiv.sum_comp eqvX, Fintype.sum_prod_type]
          simp only [Fin.coe_castSucc, Fin.val_last, dif_pos hj_lt]
          change (prefW * (Qj.card : ℝ)⁻¹) * _ = _
          rw [Finset.mul_sum]
          refine sum_congr rfl fun x' _ => ?_
          rw [div_eq_mul_inv, mul_comm (∑ xj : ↥Qj, _) (Qj.card : ℝ)⁻¹, ← mul_assoc,
            Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun xj _ => congrArg ((prefW * (Qj.card : ℝ)⁻¹) * ·) ?_
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          rw [← residErr_sdiff]; congr 1; ext v
          simp only [Rx, topS, mem_union, mem_image, mem_univ, true_and, mem_singleton, eqvX]
          constructor
          · rintro (⟨t, rfl⟩ | h)
            · by_cases ht' : t.1 < j
              · exact Or.inl (Or.inl ⟨⟨t.1, ht'⟩, by simp [ht']⟩)
              · exact Or.inr (by simp [ht'])
            · exact Or.inl (Or.inr h)
          · rintro ((⟨t, rfl⟩ | h) | rfl)
            · exact Or.inl ⟨⟨t.1, by omega⟩, by simp [t.2]⟩
            · exact Or.inr h
            · exact Or.inl ⟨⟨j, Nat.lt_succ_self j⟩, by simp⟩
        have hmid : permBlockErr (d := d) i_tgt (B \ SB) R m Q σ j s =
            ∑ x', prefW * ∫ u, residErr (d := d) i_tgt (B \ SB) (Rx x') ∅ u ∂circuitMeasure L d := by
          unfold permBlockErr; rw [Finset.mul_sum]
          refine sum_congr rfl fun x' _ => congrArg (prefW * ·)
            (integral_congr_ae (Filter.Eventually.of_forall fun u => by rw [← residErr_sdiff, union_empty]))
        have hrhs : permBlockErr (d := d) i_tgt (B \ SB) R m Q (σ * sw) j (s + 1) =
            ∑ x', prefW * ∫ u, residErr (d := d) i_tgt (B \ SB) (Rx x') Qj u ∂circuitMeasure L d := by
          unfold permBlockErr; rw [hpw_sw, ← Equiv.sum_comp eqvSw, Finset.mul_sum]
          refine sum_congr rfl fun x' _ => congrArg (prefW * ·)
            (integral_congr_ae (Filter.Eventually.of_forall fun u => by
              rw [htop_sw, ← residErr_sdiff]; congr 1
              ext v; simp only [Rx, mem_union, mem_image, mem_univ, true_and, eqvSw,
                Equiv.piCongrRight_apply, Equiv.subtypeEquivRight_apply_coe]; tauto))
        rw [hlhs, hmid, hrhs]
        refine SingleData.mix (fun _ => prefW) _ _ _ (fun _ => hpw_nn) fun x' => ?_
        have hQj_R : Qj ⊆ R := hblk_in_R (Qrc (σ jm)).1 (Qrc (σ jm)).2
        have hQj_Rx : Qj ⊆ Rx x' := fun v hv => by
          refine mem_sdiff.mpr ⟨hQj_R hv, fun hm => ?_⟩
          have hsb : siteBlock L d v = Q (σ jm) := (mem_filter.mp hv).2
          rcases mem_union.mp hm with h1 | h2
          · obtain ⟨t, _, rfl⟩ := mem_image.mp h1
            have ht' : t.1 < m := by omega
            have hsb2 : siteBlock L d (x' t).1 = Q (σ ⟨t.1, ht'⟩) :=
              (mem_filter.mp (x' t).2).2.trans (dif_pos ht')
            have heq : (⟨t.1, ht'⟩ : Fin m) = jm := σ.injective (hinj (Fin.ext (congrArg Prod.fst (hsb2.symm.trans hsb))))
            have := congrArg Fin.val heq; dsimp [jm] at this; omega
          · obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp h2
            have hsb2 : siteBlock L d v = Q (σ t) := (mem_filter.mp hvt).2
            have heq : t = jm := σ.injective (hinj (Fin.ext (congrArg Prod.fst (hsb2.symm.trans hsb))))
            have := (mem_filter.mp ht).2; rw [heq] at this; dsimp [jm] at this; omega
        have hsd := residErr_singleData hL2 hd4 i_tgt (B \ SB) (Rx x') Qj
          (fun hm => hiB (mem_sdiff.mp hm).1) (fun hm => hiR (hQj_R hm))
          (hBR.mono sdiff_subset hQj_R) hQj_Rx
          (hblk_card (Qrc (σ jm)).1 (Qrc (σ jm)).2).1
          (hblk_card (Qrc (σ jm)).1 (Qrc (σ jm)).2).2
        let eqvQ : Fin Qj.card ≃ ↥Qj := (Fintype.equivFinOfCardEq (Fintype.card_coe Qj)).symm
        have hsum_eq : (∑ l : Fin Qj.card, ∫ u, residErr (d := d) i_tgt (B \ SB) (Rx x') {(eqvQ l).1} u ∂circuitMeasure L d) =
            ∑ xj : ↥Qj, ∫ u, residErr (d := d) i_tgt (B \ SB) (Rx x') {xj.1} u ∂circuitMeasure L d :=
          Equiv.sum_comp eqvQ (fun xj : ↥Qj =>
            ∫ u, residErr (d := d) i_tgt (B \ SB) (Rx x') {xj.1} u ∂circuitMeasure L d)
        convert hsd using 2
        convert hsum_eq.symm
      let wP : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹
      have hrhs_sw : blockSubErr (d := d) i_tgt (B \ SB) R m Q j (s + 1) =
          wP * ∑ σ : Equiv.Perm (Fin m), permBlockErr (d := d) i_tgt (B \ SB) R m Q (σ * sw) j (s + 1) := by
        unfold blockSubErr; congr 1
        exact (Equiv.sum_comp (Equiv.mulRight sw) _).symm
      rw [hrhs_sw]
      unfold blockSubErr
      simp_rw [Finset.mul_sum]
      exact SingleData.mix (fun _ => wP) _ _ _ (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hperm_one
    -- Define `F k j s` by conditioning on `hitCount hit = k` and mixing over `SB ⊆ B`
    let hitClass (k' : ℕ) : Finset (Fin h → Fin N → Bool) := univ.filter fun hit => hitCount hit = k'
    let classProb (k' : ℕ) : ℝ := ∑ hit ∈ hitClass k', hitWeight γ hit
    let F : ℕ → ℕ → ℕ → ℝ := fun k' j s =>
      if hpos : 0 < classProb k' ∧ j + s ≤ min k' w then
        (classProb k')⁻¹ * ∑ hit ∈ hitClass k', hitWeight γ hit *
          ∑ SB ∈ B.powerset, ((1 - γ) * subMask γ B SB) *
            blockSubErr (d := d) i_tgt (B \ SB) R (min (hitCount hit) w) (Qof hit) j s
      else 0
    refine ⟨F, ?_, ?_, ?_⟩
    · intro k' _ s hsk
      dsimp only [F]
      by_cases hp : 0 < classProb k' ∧ 0 + s ≤ min k' w
      · rw [dif_pos hp]
        let wt : ↥(hitClass k') × ↥B.powerset → ℝ := fun q =>
          (classProb k')⁻¹ * hitWeight γ q.1.1 * ((1 - γ) * subMask γ B q.2.1)
        refine RegionalHistory.mix (K := ↥(hitClass k') × ↥B.powerset) wt
          (fun q => blockSubErr (d := d) i_tgt (B \ q.2.1) R (min (hitCount q.1.1) w) (Qof q.1.1) 0 s)
          (fun q => mul_nonneg (mul_nonneg (inv_nonneg.mpr hp.1.le) (hitWeight_nonneg hγ0 hγ1 q.1.1))
            (mul_nonneg (by linarith) (subMask_nonneg hγ0 hγ1 B q.2.1)))
          (by
            rw [Fintype.sum_prod_type]
            have h1 : ∀ q1 : ↥(hitClass k'), (∑ q2 : ↥B.powerset, wt (q1, q2)) =
                (classProb k')⁻¹ * hitWeight γ q1.1 * (1 - γ) := fun q1 => by
              simp_rw [wt, show ∀ a b c : ℝ, a * (b * c) = (a * b) * c from fun _ _ _ => (mul_assoc _ _ _).symm,
                ← Finset.mul_sum, Finset.sum_coe_sort B.powerset (subMask γ B), subMask_sum_one, mul_one]
            simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_coe_sort (hitClass k') (hitWeight γ)]
            have : (classProb k')⁻¹ * classProb k' = 1 := inv_mul_cancel₀ hp.1.ne'
            rw [this, one_mul]; linarith)
          (fun ⟨⟨hit, hhit⟩, ⟨SB, _⟩⟩ => by
            have hk_eq : hitCount hit = k' := (mem_filter.mp hhit).2
            exact hG_zero SB (min (hitCount hit) w) (pickQ hit) (hpickQ_inj hit) s (by omega))
          (by
            apply le_of_eq; dsimp only [wt]
            rw [Fintype.sum_prod_type, Finset.sum_coe_sort (hitClass k') (fun hit =>
              ∑ SB : ↥B.powerset, ((classProb k')⁻¹ * hitWeight γ hit * ((1 - γ) * subMask γ B SB.1)) *
                blockSubErr (d := d) i_tgt (B \ SB.1) R (min (hitCount hit) w) (Qof hit) 0 s),
              Finset.mul_sum]
            refine sum_congr rfl fun hit _ => ?_
            rw [Finset.sum_coe_sort B.powerset (fun SB =>
              ((classProb k')⁻¹ * hitWeight γ hit * ((1 - γ) * subMask γ B SB)) *
                blockSubErr (d := d) i_tgt (B \ SB) R (min (hitCount hit) w) (Qof hit) 0 s),
              Finset.mul_sum, Finset.mul_sum]
            exact sum_congr rfl fun SB _ => by ring)
      · rw [dif_neg hp]; exact regionalHistory_zero
    · intro k' _ j s hjs
      dsimp only [F]
      by_cases hpos : 0 < classProb k'
      · rw [dif_pos ⟨hpos, hjs⟩, dif_pos ⟨hpos, by omega⟩, dif_pos ⟨hpos, by omega⟩]
        let wt : ↥(hitClass k') × ↥B.powerset → ℝ := fun q =>
          (classProb k')⁻¹ * hitWeight γ q.1.1 * ((1 - γ) * subMask γ B q.2.1)
        have hrew : ∀ j' s', (classProb k')⁻¹ * ∑ hit ∈ hitClass k', hitWeight γ hit *
            ∑ SB ∈ B.powerset, ((1 - γ) * subMask γ B SB) *
              blockSubErr (d := d) i_tgt (B \ SB) R (min (hitCount hit) w) (Qof hit) j' s' =
            ∑ q : ↥(hitClass k') × ↥B.powerset, wt q *
              blockSubErr (d := d) i_tgt (B \ q.2.1) R (min (hitCount q.1.1) w) (Qof q.1.1) j' s' := by
          intro j' s'; dsimp only [wt]
          rw [Fintype.sum_prod_type, Finset.sum_coe_sort (hitClass k') (fun hit =>
            ∑ SB : ↥B.powerset, ((classProb k')⁻¹ * hitWeight γ hit * ((1 - γ) * subMask γ B SB.1)) *
              blockSubErr (d := d) i_tgt (B \ SB.1) R (min (hitCount hit) w) (Qof hit) j' s'),
            Finset.mul_sum]
          refine sum_congr rfl fun hit _ => ?_
          rw [Finset.sum_coe_sort B.powerset (fun SB =>
            ((classProb k')⁻¹ * hitWeight γ hit * ((1 - γ) * subMask γ B SB)) *
              blockSubErr (d := d) i_tgt (B \ SB) R (min (hitCount hit) w) (Qof hit) j' s'),
            Finset.mul_sum, Finset.mul_sum]
          exact sum_congr rfl fun SB _ => by ring
        rw [hrew, hrew, hrew]
        refine SingleData.mix wt _ _ _
          (fun q => mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (hitWeight_nonneg hγ0 hγ1 q.1.1))
            (mul_nonneg (by linarith) (subMask_nonneg hγ0 hγ1 B q.2.1)))
          (fun ⟨⟨hit, hhit⟩, ⟨SB, _⟩⟩ => by
            have hk_eq : hitCount hit = k' := (mem_filter.mp hhit).2
            exact hG_step SB (min (hitCount hit) w) (pickQ hit) (hpickQ_inj hit) j s (by omega))
      · rw [dif_neg (fun hm => hpos hm.1), dif_neg (fun hm => hpos hm.1), dif_neg (fun hm => hpos hm.1)]
        exact singleData_zero
    · -- Final inequality: average over uniform `rep : (p : Fin h × Fin N) → ↥(blockSites L d (p.1.1, p.2.1))`
      let repW : ℝ := ∏ p : Fin h × Fin N, ((blockSites L d (p.1.1, p.2.1)).card : ℝ)⁻¹
      have hrep_sum1 : ∑ _rep : (p : Fin h × Fin N) → ↥(blockSites L d (p.1.1, p.2.1)), repW = 1 := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, ← Finset.prod_mul_distrib]
        exact prod_eq_one fun p _ => by
          rw [Fintype.card_coe, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hblk_card p.1 p.2).1.ne')]
      have hrep_nn : 0 ≤ repW := prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      let Δ := ∑ S : Finset (Site L), maskWeight γ S *
        if i_tgt ∈ S then 0 else ∫ u, residErr (d := d) i_tgt (B \ S) (R \ S) ∅ u ∂circuitMeasure L d
      have hper_rep : ∀ rep : (p : Fin h × Fin N) → ↥(blockSites L d (p.1.1, p.2.1)),
          Δ ≤ ∑ hit : Fin h → Fin N → Bool, hitWeight γ hit *
            ∑ SB ∈ B.powerset, ((1 - γ) * subMask γ B SB) *
              ∫ u, residErr (d := d) i_tgt (B \ SB) R
                (univ.image fun idx : Fin (min (hitCount hit) w) => (rep (pickQ hit idx)).1) u ∂circuitMeasure L d := by
        intro rep
        let Arep : Finset (Site L) := univ.image fun p : Fin h × Fin N => (rep p).1
        let Cset : Finset (Site L) := insert i_tgt B
        have hrep_inj : Function.Injective fun p : Fin h × Fin N => (rep p).1 := fun p1 p2 heq => by
          have h1 : siteBlock L d (rep p1).1 = (p1.1.1, p1.2.1) := (mem_filter.mp (rep p1).2).2
          have h2 : siteBlock L d (rep p2).1 = (p2.1.1, p2.2.1) := (mem_filter.mp (rep p2).2).2
          dsimp only at heq; rw [heq] at h1
          have := h1.symm.trans h2
          exact Prod.ext (Fin.ext (congrArg Prod.fst this)) (Fin.ext (congrArg Prod.snd this))
        have hAC : Disjoint Arep Cset := disjoint_left.mpr fun v h1 h2 => by
          obtain ⟨p, _, rfl⟩ := mem_image.mp h1
          have hvR : (rep p).1 ∈ R := hblk_in_R p.1 p.2 (rep p).2
          rcases mem_insert.mp h2 with heq | hvB
          · exact hiR (heq ▸ hvR)
          · exact disjoint_left.mp hBR hvB hvR
        let hitOf : Finset (Site L) → (Fin h → Fin N → Bool) := fun SA r c => decide ((rep (r, c)).1 ∈ SA)
        have hle1 : Δ ≤ ∑ S : Finset (Site L), maskWeight γ S *
            (if i_tgt ∈ S ∩ Cset then 0
             else ∫ u, residErr (d := d) i_tgt (B \ (S ∩ Cset)) R
               (univ.image fun idx : Fin (min (hitCount (hitOf (S ∩ Arep))) w) =>
                 (rep (pickQ (hitOf (S ∩ Arep)) idx)).1) u ∂circuitMeasure L d) := by
          refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hmw_nn S)
          have hi_iff : i_tgt ∈ S ∩ Cset ↔ i_tgt ∈ S := by simp [Cset]
          have hB_eq : B \ (S ∩ Cset) = B \ S := by
            ext v; simp only [mem_sdiff, mem_inter, Cset, mem_insert]
            exact ⟨fun ⟨hB, hn⟩ => ⟨hB, fun hS => hn ⟨hS, Or.inr hB⟩⟩, fun ⟨hB, hn⟩ => ⟨hB, fun h => hn h.1⟩⟩
          simp only [hi_iff, hB_eq]
          by_cases hi : i_tgt ∈ S
          · simp [hi]
          · simp only [if_neg hi]
            refine integral_mono (stat_int (residErr_stat _ _ _ _)) (stat_int (residErr_stat _ _ _ _)) fun u => ?_
            rw [show residErr i_tgt (B \ S) (R \ S) ∅ u = residErr i_tgt (B \ S) R S u by
              rw [← residErr_sdiff, union_empty]]
            refine residErr_mono _ _ _ _ S (fun v hv => ?_) u
            obtain ⟨idx, _, rfl⟩ := mem_image.mp hv
            have hh := hpickQ_hit (hitOf (S ∩ Arep)) idx
            exact (mem_inter.mp (of_decide_eq_true hh)).1
        apply hle1.trans
        rw [maskWeight_split_disjoint γ Arep Cset hAC (fun SA SC =>
          if i_tgt ∈ SC then 0 else ∫ u, residErr (d := d) i_tgt (B \ SC) R
            (univ.image fun idx : Fin (min (hitCount (hitOf SA)) w) =>
              (rep (pickQ (hitOf SA) idx)).1) u ∂circuitMeasure L d)]
        let eqvH : (Fin h → Fin N → Bool) ≃ ↥Arep.powerset :=
          { toFun := fun hit => ⟨((univ : Finset (Fin h × Fin N)).filter fun p => hit p.1 p.2 = true).image
                fun p => (rep p).1,
              mem_powerset.mpr fun v hv => by
                obtain ⟨p, _, rfl⟩ := mem_image.mp hv; exact mem_image_of_mem _ (mem_univ p)⟩
            invFun := fun SA => hitOf SA.1
            left_inv := fun hit => funext fun r => funext fun c => by
              simp only [hitOf, mem_image, mem_filter, mem_univ, true_and, hrep_inj.eq_iff,
                exists_eq_right]; cases hit r c <;> decide
            right_inv := fun SA => Subtype.ext (by
              ext v; simp only [mem_image, mem_filter, mem_univ, true_and, hitOf, decide_eq_true_eq]
              constructor
              · rintro ⟨p, hp, rfl⟩; exact hp
              · intro hv; obtain ⟨p, _, rfl⟩ := mem_image.mp (mem_powerset.mp SA.2 hv); exact ⟨p, hv, rfl⟩) }
        rw [← Finset.sum_coe_sort Arep.powerset (fun SA => ∑ SC ∈ Cset.powerset,
          subMask γ Arep SA * subMask γ Cset SC *
            if i_tgt ∈ SC then 0 else ∫ u, residErr (d := d) i_tgt (B \ SC) R
              (univ.image fun idx : Fin (min (hitCount (hitOf SA)) w) =>
                (rep (pickQ (hitOf SA) idx)).1) u ∂circuitMeasure L d),
          ← Equiv.sum_comp eqvH]
        apply le_of_eq; refine sum_congr rfl fun hit _ => ?_
        have hsm : subMask γ Arep (eqvH hit).1 = hitWeight γ hit := by
          let T1 : Finset (Fin h × Fin N) := univ.filter fun p => hit p.1 p.2 = true
          have hc1 : (eqvH hit).1.card = T1.card := card_image_of_injective _ hrep_inj
          have hc2 : (Arep \ (eqvH hit).1).card = (univ \ T1).card := by
            rw [card_sdiff (mem_powerset.mp (eqvH hit).2), card_sdiff (subset_univ T1),
              card_image_of_injective _ hrep_inj, hc1]
          rw [subMask, hc1, hc2, hitWeight, ← Fintype.prod_prod_type']
          rw [show (∏ p : Fin h × Fin N, if hit p.1 p.2 then γ else 1 - γ) =
              (∏ p ∈ T1, γ) * (∏ p ∈ univ \ T1, (1 - γ)) by
            rw [← prod_filter_mul_prod_filter_not univ (fun p : Fin h × Fin N => hit p.1 p.2 = true)]
            congr 1
            · exact prod_congr rfl fun p hp => if_pos (mem_filter.mp hp).2
            · refine prod_congr (by ext p; simp [T1]) fun p hp =>
                if_neg (fun hm => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ p, hm⟩))]
          simp
        have hho : hitOf (eqvH hit).1 = hit := eqvH.left_inv hit
        rw [hsm, hho, Finset.mul_sum]
        have hC_split : (∑ SC ∈ Cset.powerset, hitWeight γ hit * subMask γ Cset SC *
              if i_tgt ∈ SC then 0 else ∫ u, residErr (d := d) i_tgt (B \ SC) R
                (univ.image fun idx => (rep (pickQ hit idx)).1) u ∂circuitMeasure L d) =
            ∑ SB ∈ B.powerset, hitWeight γ hit * (((1 - γ) * subMask γ B SB) *
              ∫ u, residErr (d := d) i_tgt (B \ SB) R
                (univ.image fun idx => (rep (pickQ hit idx)).1) u ∂circuitMeasure L d) := by
          rw [← Finset.sum_subset (s₁ := B.powerset) (powerset_mono.mpr (subset_insert i_tgt B)) (fun SC hSC hn => by
            have hiS : i_tgt ∈ SC := Classical.byContradiction fun hni => hn (mem_powerset.mpr fun v hv => by
              rcases mem_insert.mp (mem_powerset.mp hSC hv) with rfl | hvB
              · exact absurd hv hni
              · exact hvB)
            simp [hiS])]
          refine sum_congr rfl fun SB hSB => ?_
          have hni : i_tgt ∉ SB := fun hm => hiB (mem_powerset.mp hSB hm)
          rw [if_neg hni]
          have hsc : subMask γ Cset SB = (1 - γ) * subMask γ B SB := by
            have hdiff : Cset \ SB = insert i_tgt (B \ SB) := by
              ext v; simp only [Cset, mem_sdiff, mem_insert]
              exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hB => Or.inr ⟨hB, h2⟩),
                fun h => h.elim (fun heq => ⟨Or.inl heq, heq ▸ hni⟩) (fun ⟨hB, h2⟩ => ⟨Or.inr hB, h2⟩)⟩
            rw [subMask, subMask, hdiff, card_insert_of_not_mem (fun hm => hiB (mem_sdiff.mp hm).1), pow_succ]; ring
          rw [hsc]; ring
        exact hC_split
      let Rep := (p : Fin h × Fin N) → ↥(blockSites L d (p.1.1, p.2.1))
      let rTerm (rep : Rep) (hit : Fin h → Fin N → Bool) (SB : Finset (Site L)) : ℝ :=
        ∫ u, residErr (d := d) i_tgt (B \ SB) R
          (univ.image fun idx : Fin (min (hitCount hit) w) => (rep (pickQ hit idx)).1) u ∂circuitMeasure L d
      have havg : Δ ≤ ∑ hit : Fin h → Fin N → Bool, hitWeight γ hit *
          ∑ SB ∈ B.powerset, ((1 - γ) * subMask γ B SB) *
            blockSubErr (d := d) i_tgt (B \ SB) R (min (hitCount hit) w) (Qof hit) (min (hitCount hit) w) 0 := by
        have hstep1 : Δ ≤ ∑ rep : Rep, repW * ∑ hit : Fin h → Fin N → Bool, hitWeight γ hit *
            ∑ SB ∈ B.powerset, ((1 - γ) * subMask γ B SB) * rTerm rep hit SB := by
          have hΔ : Δ = ∑ _rep : Rep, repW * Δ := by rw [← Finset.sum_mul, hrep_sum1, one_mul]
          rw [hΔ]
          exact sum_le_sum fun rep _ => mul_le_mul_of_nonneg_left (hper_rep rep) hrep_nn
        refine hstep1.trans_eq ?_
        rw [sum_swap_inner]
        refine sum_congr rfl fun hit _ => congrArg _ (sum_congr rfl fun SB _ => congrArg _ ?_)
        exact rep_avg_eq_blockSubErr i_tgt (B \ SB) R (fun r c => (hblk_card r c).1) (pickQ hit)
          (fun a b hab => hpickQ_inj hit (congrArg Prod.fst hab))
      rw [← sum_hitWeight_eq_trials N γ h (fun k' => F k' (min k' w) 0)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := hitCount) (t := range (h + 1))
        (fun hit _ => mem_range.mpr (Nat.lt_succ_of_le (by
          calc hitCount hit ≤ (univ : Finset (Fin h)).card := card_le_univ _
            _ = h := by simp)))] at havg ⊢
      refine havg.trans (sum_le_sum fun k' _ => ?_)
      have hconst : (∑ hit ∈ hitClass k',
          hitWeight γ hit * F (hitCount hit) (min (hitCount hit) w) 0) =
          classProb k' * F k' (min k' w) 0 := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun hit hh => by rw [(mem_filter.mp hh).2]
      rw [hconst]
      by_cases hpos : 0 < classProb k'
      · dsimp only [F]; rw [dif_pos ⟨hpos, le_rfl⟩, mul_inv_cancel_left₀ hpos.ne']
        refine le_of_eq (sum_congr rfl fun hit hh => ?_)
        have hke : min (hitCount hit) w = min k' w := congrArg (fun c => min c w) (mem_filter.mp hh).2
        refine congrArg (hitWeight γ hit * ·) (sum_congr rfl fun SB _ =>
          congrArg (((1 - γ) * subMask γ B SB) * ·) ?_)
        exact hke ▸ rfl
      · have hcp0 : classProb k' = 0 :=
          ((sum_nonneg fun hit _ => hitWeight_nonneg hγ0 hγ1 hit).antisymm (le_of_not_gt hpos)).symm
        dsimp only [F]; rw [dif_neg (fun hm => hpos hm.1), hcp0, zero_mul]
        exact (sum_eq_zero fun hit hh => by
          have hw0 : hitWeight γ hit = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hitWeight_nonneg hγ0 hγ1 x).mp hcp0 hit hh
          rw [hw0, zero_mul]).le

end
end FinalLayer.Repaired
