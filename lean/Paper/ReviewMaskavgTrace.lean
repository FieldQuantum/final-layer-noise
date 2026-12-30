import Paper.BasisTrace
import Paper.SingleSiteConcrete

/-!
# S4. Conditional states for exterior records
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section


open Paper.Circuit Paper.BasisTrace Paper.SphereAxis Paper.ChannelsConcrete Paper.Sampler

variable {V : Type} [DecidableEq V] (W : Finset V)

abbrev Outside := {v : V // v ∉ W}

def join {α : Type} (x : Outside W → α) (y : ↥W → α) : V → α :=
  fun v => if h : v ∈ W then y ⟨v,h⟩ else x ⟨v,h⟩

def joinEquiv (α : Type) : ((Outside W → α) × (↥W → α)) ≃ (V → α) where
  toFun q := join W q.1 q.2
  invFun q := (fun v => q v.1, fun v => q v.1)
  left_inv q := by
    apply Prod.ext <;> funext v <;> simp [join,v.2]
  right_inv q := by
    funext v
    by_cases hv : v ∈ W <;> simp [join,hv]

/-- Conditional amplitudes before measuring the block, indexed by a complete
assignment outside the block. No normalization is performed. -/
def conditional (ψ : State V) (x : Outside W → Bool) : State (↥W) :=
  fun y => ψ (join W (configBoolEquiv _ x) y)

def extendGates (R : ↥W → Gate Qubit) : V → Gate Qubit :=
  join W (fun _ => 1) R

theorem conditional_born (ψ : State V) (x : Outside W → Bool) (s : ↥W → Bool) :
    bornProb (conditional W ψ x) s = bornProb ψ (join W x s) := by
  have h : join W (configBoolEquiv _ x) (configBoolEquiv _ s) =
      configBoolEquiv V (join W x s) := by
    funext v
    by_cases hv : v ∈ W <;> simp [join,configBoolEquiv,hv]
  simp only [bornProb, conditional, h]

variable [Fintype V]

theorem local_action (ψ : State V) (R : ↥W → Gate Qubit) (x : Outside W → Bool) :
    conditional W (applyAllSingles (extendGates W R) ψ) x =
      applyAllSingles R (conditional W ψ x) := by
  funext s
  rw [conditional, applyAllSingles_apply, applyAllSingles_apply]
  rw [← Equiv.sum_comp (joinEquiv W Qubit), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (configBoolEquiv _ x)]
  · refine sum_congr rfl fun y _ => ?_
    simp only [joinEquiv, Equiv.coe_fn_mk,conditional]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun v => v ∈ W)]
    have hout : (∏ v ∈ univ.filter (fun v => v ∉ W),
        (extendGates W R v).val (join W (configBoolEquiv _ x) s v) (join W (configBoolEquiv _ x) y v)) = 1 := by
      refine prod_eq_one fun v hv => ?_
      simp [extendGates,join,(mem_filter.mp hv).2]
    rw [hout,mul_one,show univ.filter (fun v => v ∈ W) = W by ext v; simp]
    exact prod_bij (fun v hv => (⟨v,hv⟩ : ↥W)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun v _ => ⟨v.1,v.2,rfl⟩)
      (fun v hv => by simp [extendGates,join,hv])
  · intro z _ hne
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hne
    refine sum_eq_zero fun y _ => ?_
    rw [Finset.prod_eq_zero (mem_univ v.val) ?_,zero_mul]
    simp [joinEquiv,extendGates,join,v.2, Ne.symm hv]
  · exact fun h => (h (mem_univ _)).elim



def out (z : V → Bool) : Outside W → Bool := fun v => z v.1

omit [Fintype V] in
theorem out_join (x : Outside W → Bool) (y : ↥W → Bool) :
    out W (join W x y) = x := by funext v; simp [out,join,v.2]

/-- Fix an exterior record by its set S of compatible completions. Summing
rank-one conditional states over this set traces out the unread exterior. -/
def density (ψ : State V) (S : Finset (Outside W → Bool)) (i : Outside W) (t : Bool) :
    Mat (Config (↥W)) :=
  ∑ x ∈ S.filter (fun x => x i = t), pureDensity (conditional W ψ x)

theorem density_trace (ψ : State V) (S : Finset (Outside W → Bool)) (i : Outside W) (t : Bool) :
    (density W ψ S i t).trace =
      ((∑ z ∈ univ.filter (fun z => out W z ∈ S ∧ z i.1 = t), bornProb ψ z : ℝ) : ℂ) := by
  rw [density, Matrix.trace_sum]
  simp_rw [pureDensity_trace]
  rw [← Complex.ofReal_sum]
  congr 1
  have he (x : Outside W → Bool) :
      normSqState (conditional W ψ x) = ∑ y, bornProb ψ (join W x y) := by
    rw [normSqState, ← Equiv.sum_comp (configBoolEquiv (↥W))]
    exact sum_congr rfl fun y _ => conditional_born W ψ x y
  simp_rw [he]
  rw [show S.filter (fun x => x i = t) = univ.filter (fun x => x ∈ S ∧ x i = t) by ext; simp,
    sum_filter, sum_filter]
  conv_rhs => rw [← Equiv.sum_comp (joinEquiv W Bool), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [joinEquiv,Equiv.coe_fn_mk,out_join]
  by_cases hx : x ∈ S <;> by_cases hi : x i = t <;> simp [join,i.2,hx,hi]

/-- Signed exterior operator A before any block rotation. -/
def signedDensity (ψ : State V) (S : Finset (Outside W → Bool)) (i : Outside W) (a : ℝ) :
    Mat (Config (↥W)) :=
  ∑ t, ((signBit t - a : ℝ) : ℂ) • density W ψ S i t

omit [Fintype V] in
theorem signed_expansion (ψ : State V) (S : Finset (Outside W → Bool)) (i : Outside W) (a : ℝ) :
    signedDensity W ψ S i a =
      ∑ x ∈ S, ((signBit (x i) - a : ℝ) : ℂ) • pureDensity (conditional W ψ x) := by
  unfold signedDensity density
  simp_rw [sum_filter, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp



/-- One local effect in the Bloch representation, with spin sign encoded
by the chosen readout bit. -/
def blochEffect (R : Gate Qubit) (s : Bool) : Mat Qubit :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Mat Qubit) +
    ((if s then (-1 : ℝ) else 1 : ℝ) : ℂ) • ∑ k : Fin 3, ((dirU2 R k : ℝ) : ℂ) • sigma k)

omit [Fintype V] in
theorem measured_pure (ψ : State (↥W)) (R : ↥W → Gate Qubit) (s : ↥W → Bool) :
    (pureDensity ψ * tensor (fun j => blochEffect (R j) (s j))).trace =
      (bornProb (applyAllSingles R ψ) s : ℂ) := by
  have h : tensor (fun j => blochEffect (R j) (s j)) =
      star (rotation R) * tensor (readoutProjector s) * rotation R := by
    rw [rotation,tensor_star,tensor_mul,tensor_mul]
    exact congrArg tensor (funext fun j => (conj_proj_eq_dirU2 (R j) (s j)).symm)
  rw [h, Matrix.trace_mul_comm]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm (star _), mul_assoc, rotation_pureDensity, trace_projector]
  simp [pureDensity,bornProb,Complex.star_def,Complex.mul_conj']



theorem measured_signed (ψ : State V) (S : Finset (Outside W → Bool)) (i : Outside W) (a : ℝ)
    (R : ↥W → Gate Qubit) (s : ↥W → Bool) :
    (signedDensity W ψ S i a * tensor (fun j => blochEffect (R j) (s j))).trace =
      ((∑ x ∈ S, (signBit (x i) - a) * bornProb (applyAllSingles (extendGates W R) ψ)
        (join W x s) : ℝ) : ℂ) := by
  rw [signed_expansion,Finset.sum_mul,Matrix.trace_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, measured_pure, ← local_action, conditional_born,
    smul_eq_mul, Complex.ofReal_mul]

/-- The exterior record already includes all retained outcomes outside
the block that enter both predictions. -/
def record (B Y : Finset V) (b : ↥B → Bool) (y : ↥Y → Bool) : Finset (Outside W → Bool) :=
  univ.filter fun x => agreeOn B (pad B b) (join W x (fun _ => false)) ∧
    agreeOn Y (pad Y y) (join W x (fun _ => false))

def attach (Y : Finset V) (y : ↥Y → Bool) (s : ↥W → Bool) : ↥(Y ∪ W) → Bool :=
  fun v => if h : v.1 ∈ W then s ⟨v.1,h⟩ else y ⟨v.1,(mem_union.mp v.2).resolve_right h⟩

omit [Fintype V] in
theorem agree_join {B : Finset V} (h : Disjoint W B) (b : ↥B → Bool) (x : Outside W → Bool)
    (s : ↥W → Bool) :
    agreeOn B (pad B b) (join W x (fun _ => false)) ↔ agreeOn B (pad B b) (join W x s) := by
  have h' (v : V) (hv : v ∈ B) : join W x (fun _ => false) v = join W x s v := by
    simp [join,disjoint_right.mp h hv]
  exact ⟨fun ha v hv => (h' v hv).symm.trans (ha v hv), fun ha v hv => (h' v hv).trans (ha v hv)⟩



theorem mem_record {B Y : Finset V} (hB : Disjoint W B) (hY : Disjoint W Y)
    (b : ↥B → Bool) (y : ↥Y → Bool) (z : V → Bool) :
    out W z ∈ record W B Y b y ↔ agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z := by
  let s : ↥W → Bool := fun v => z v.1
  have h : join W (out W z) s = z := by
    funext v
    by_cases hv : v ∈ W <;> simp [join,out,s,hv]
  rw [record, mem_filter, (agree_join W hB b _ s), (agree_join W hY y _ s), h, and_iff_right (mem_univ _)]

theorem record_trace (ψ : State V) {B Y : Finset V} (hB : Disjoint W B) (hY : Disjoint W Y)
    (b : ↥B → Bool) (y : ↥Y → Bool) (i : Outside W) (t : Bool) :
    (density W ψ (record W B Y b y) i t).trace =
      ((∑ z ∈ univ.filter (fun z => (agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z) ∧
        z i.1 = t), bornProb ψ z : ℝ) : ℂ) := by
  rw [density_trace]
  simp_rw [mem_record W hB hY]

omit [Fintype V] in
theorem agree_attach {Y : Finset V} (hY : Disjoint W Y) (y : ↥Y → Bool)
    (s : ↥W → Bool) (z : V → Bool) :
    agreeOn (Y ∪ W) (pad (Y ∪ W) (attach W Y y s)) z ↔
    agreeOn Y (pad Y y) z ∧ (∀ v : ↥W, z v.val = s v) := by
  constructor
  · intro h
    constructor
    · intro v hv
      simpa [pad,attach,hv,disjoint_right.mp hY hv] using h v (mem_union_left _ hv)
    · intro v
      simpa [pad,attach,v.2] using h v.1 (mem_union_right _ v.2)
  · rintro ⟨h,k⟩ v hv
    rcases mem_union.mp hv with hy|hw
    · simpa [pad,attach,hy,disjoint_right.mp hY hy] using h v hy
    · simpa [pad,attach,hw] using k ⟨v,hw⟩



/-- Exact complex trace identity of S4 for an arbitrary initial pure state
and exterior record. Taking s identically false gives the formula for f.
Setting Y to the retained exterior of the old region incorporates prior
losses by the general residual table marginalization identity. -/
theorem residual_trace (ψ : State V) {B Y : Finset V} (hB : Disjoint W B) (hY : Disjoint W Y)
    (b : ↥B → Bool) (y : ↥Y → Bool) (i : Outside W) (R : ↥W → Gate Qubit) (s : ↥W → Bool) :
    (signedDensity W ψ (record W B Y b y) i (condSpinOn (bornProb ψ) B i.1 (pad B b)) *
      tensor (fun j => blochEffect (R j) (s j))).trace =
    ((residualTable (bornProb (applyAllSingles (extendGates W R) ψ)) B (Y ∪ W) i.1 b
      (attach W Y y s) : ℝ) : ℂ) := by
  rw [measured_signed, residualTable]
  have hfix (v : V) (hv : v ∉ W) : extendGates W R v = 1 := by simp [extendGates,join,hv]
  rw [SingleSiteConcrete.applyAllSingles_condSpinOn_eq (extendGates W R) ψ
    (fun v hv => hfix v (disjoint_right.mp hB hv)) (hfix i.val i.2)]
  congr 1
  refine sum_bij (fun x _ => join W x s) ?_ ?_ ?_ ?_
  · intro x hx
    have h := (mem_record W hB hY b y (join W x s)).mp ((out_join W x s).symm ▸ hx)
    exact mem_filter.mpr ⟨mem_univ _,h.1,(agree_attach W hY y s _).mpr
      ⟨h.2, fun v => by simp [join,v.2]⟩⟩
  · intro x _ x' _ he
    simpa only [out_join] using congrArg (out W) he
  · intro z hz
    obtain ⟨hb,hy⟩ := (mem_filter.mp hz).2
    obtain ⟨hy',hs⟩ := (agree_attach W hY y s z).mp hy
    refine ⟨out W z,(mem_record W hB hY b y z).mpr ⟨hb,hy'⟩,?_⟩
    funext v
    by_cases hv : v ∈ W
    · simpa [join,hv] using (hs ⟨v,hv⟩).symm
    · simp [join,out,hv]
  · intro x _
    simp only [show join W x s i.1 = x i by simp [join,i.2]]


end
end Paper.ReviewMaskavg
