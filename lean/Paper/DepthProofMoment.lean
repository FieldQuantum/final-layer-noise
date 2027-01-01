import Paper.DepthProofLog
import Paper.ShellCutOutput

/-!
# Trace pairing at the split of a physical swap history

The operator expansion and the scalar duality use the same coefficient
family on each active region. The matrix indices include a trivial
ancillary register to agree with the signed-swap convention at a cut.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Paper.ShellCut Paper.SwapScheduleConcrete
open scoped Classical
noncomputable section

namespace Moment

abbrev Double (V : Labels) := Register ↥V Unit × Register ↥V Unit

def wires (V S : Labels) : Finset ↥V := univ.filter fun p => p.val ∈ S

def basis (V S : Labels) : Mat (Double V) :=
  F (wires V S)

def omega (V : Labels) (a : Labels → ℝ) : Mat (Double V) :=
  ((4:ℂ)^V.card)⁻¹ • ∑ S ∈ V.powerset, (a S:ℂ) • basis V S

private theorem diagonal (V S Y : Labels) (x y : Config ↥V) :
    (basis V S * basis V Y) ((x,()),(y,())) ((x,()),(y,())) =
      if ∀ i : ↥V, (i.val ∈ S ↔ i.val ∈ Y) ∨ x i = y i then 1 else 0 := by
  let u : Double V := ((x,()),(y,()))
  have hp : u = jointExchange (wires V Y) (jointExchange (wires V S) u) ↔
      ∀ i : ↥V, (i.val ∈ S ↔ i.val ∈ Y) ∨ x i = y i := by
    constructor
    · intro he i
      have h := congrArg (fun z : Double V => z.1.1 i) he
      by_cases hs : i.val ∈ S <;> by_cases hy : i.val ∈ Y <;>
        simp [u,jointExchange,patched,wires,hs,hy] at h ⊢ <;> exact h
    · intro he
      ext i <;> specialize he i <;>
        by_cases hs : i.val ∈ S <;> by_cases hy : i.val ∈ Y <;>
        simp [u,jointExchange,patched,wires,hs,hy] at he ⊢ <;>
        first | exact congrArg Fin.val he | exact congrArg Fin.val he.symm
  simp only [Matrix.mul_apply,basis,F,jointSwap,Matrix.of_apply,one_mul,Complex.ofReal_one,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,← hp]
  rfl

private theorem sum_diagonal (V S Y : Labels) (x : Config ↥V) :
    (∑ y : Config ↥V, (basis V S * basis V Y) ((x,()),(y,())) ((x,()),(y,()))) =
      (2:ℂ)^V.card * (overlap V Y S : ℂ) := by
  let f (i : ↥V) (b : Qubit) : ℂ :=
    if (i.val ∈ S ↔ i.val ∈ Y) ∨ x i = b then 1 else 0
  have h (y : Config ↥V) :
      (basis V S * basis V Y) ((x,()),(y,())) ((x,()),(y,())) = ∏ i, f i (y i) := by
    simp only [diagonal,f,Fintype.prod_ite_zero,prod_const_one]
  have hs (i : ↥V) : ∑ b, f i b = 2 * (matchFactor S Y i.val : ℂ) := by
    by_cases he : i.val ∈ S ↔ i.val ∈ Y <;> norm_num [f,he,matchFactor,Qubit]
  simp_rw [h]
  rw [← Fintype.prod_sum f]
  simp_rw [hs]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,overlap,Complex.ofReal_prod,
    ← prod_attach V (fun p => (matchFactor S Y p : ℂ))]
  rfl

theorem normalized_pairing (V S Y : Labels) :
    ((4:ℂ)^V.card)⁻¹ * (basis V S * basis V Y).trace = (overlap V Y S : ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fintype.sum_unique,
    sum_diagonal,sum_const,card_univ,nsmul_eq_mul,Config,Fintype.card_fun,Qubit,
    Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
  simp only [Register, Config, Qubit, Fintype.card_prod,Fintype.card_unit,mul_one,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc ((4:ℂ)^V.card)⁻¹, ← mul_pow, show (2:ℂ)*2 = 4 by norm_num,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)),one_mul]


theorem trace_pairing (V Y : Labels) (a : Labels → ℝ) :
    (omega V a * basis V Y).trace = ((∑ S ∈ V.powerset, a S * overlap V Y S : ℝ) : ℂ) := by
  rw [omega,Matrix.smul_mul,Matrix.sum_mul,Matrix.trace_smul,Matrix.trace_sum,
    smul_eq_mul,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,mul_left_comm,
    normalized_pairing,Complex.ofReal_mul]

theorem trace_dist {V Y : Labels} (hY : Y ⊆ V) (a : Labels → ℝ) :
    (omega V a * basis V Y).trace =
      ((∑ S ∈ V.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card : ℝ) : ℂ) := by
  rw [trace_pairing]
  exact congrArg Complex.ofReal (sum_congr rfl (fun _ hS => by
    rw [overlap_dist _ _ _ (mem_powerset.mp hS) hY]))

theorem image_wires {V S : Labels} (hS : S ⊆ V) :
    (wires V S).image Subtype.val = S := by
  ext p
  simp only [mem_image,wires,mem_filter,mem_univ,true_and,Subtype.exists]
  constructor
  · rintro ⟨_,_,h,rfl⟩
    exact h
  exact fun h => ⟨p,hS h,h,rfl⟩

theorem wires_image (V : Labels) (H : Finset ↥V) :
    wires V (H.image Subtype.val) = H := by
  ext p
  simp [wires,Subtype.val_injective.eq_iff]

theorem wires_card {V S : Labels} (hS : S ⊆ V) :
    (wires V S).card = S.card := by
  rw [← card_image_of_injective _ Subtype.val_injective,image_wires hS]

theorem seed_wires {V S U : Labels} (hS : S ⊆ V) (hU : U ⊆ V) :
    seed (wires V U) (wires V S) = seedPts V U S := by
  have he : wires V S ⊆ wires V U ↔ S ⊆ U := by
    constructor
    · intro h
      rw [← image_wires hS,← image_wires hU]
      exact image_subset_image h
    intro h p hp
    exact mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hp).2⟩
  simp only [seed_value,he,wires_card hU,seedPts,inter_eq_left.mpr hU]

theorem output {V U : Labels} (hU : U ⊆ V) :
    O (wires V U) = ∑ S ∈ V.powerset, (seedPts V U S:ℂ) • basis V S := by
  symm
  refine sum_bij' (fun S _ => wires V S) (fun H _ => H.image Subtype.val)
    (fun _ _ => mem_univ _) ?_ (fun S hS => image_wires (mem_powerset.mp hS))
    (fun H _ => wires_image V H) ?_
  · intro H _
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  intro S hS
  rw [seed_wires (mem_powerset.mp hS) hU]
  rfl


theorem independent_input (V : Labels) :
    omega V (fun _ => (2/3:ℝ)^V.card) = ((wires V V).toList.map omegaSite).prod := by
  have h := omega_eq (wires V V).toList (nodup_toList _)
  rw [length_toList,wires_card (Subset.refl _),toList_toFinset,output (Subset.refl _)] at h
  rw [← h,omega]
  congr 1
  apply sum_congr rfl
  intro S hS
  rw [seedPts,if_pos (mem_powerset.mp hS),inter_self]

theorem trace_output {V U : Labels} (hU : U ⊆ V) (a : Labels → ℝ) :
    (omega V a * O (wires V U)).trace =
      ((∑ S ∈ V.powerset, a S * (∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S) : ℝ) : ℂ) := by
  rw [output hU,Matrix.mul_sum,Matrix.trace_sum]
  simp_rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,trace_pairing]
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Moment

open Moment

variable {σ : ℕ → Fin 4} {W : ℕ → Labels} {L : Layers} {n i : ℕ}

theorem Front.operator_purity (h : Front σ W L n) (hi : i ≤ n+1) :
    let V := W i
    ∃ a : Labels → ℝ, (∀ S ∈ V.powerset, 0 ≤ a S) ∧
      (∀ f, forwardLaw W L i f = ∑ S ∈ V.powerset, a S * f S) ∧
      ∀ Y ⊆ V, (omega V a * basis V Y).trace =
        ((∑ S ∈ V.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card : ℝ) : ℂ) ∧
        (omega V a * basis V Y).trace.re ≤ 1 := by
  intro V
  obtain ⟨a,ha,hf,_,hp⟩ := h.coefficients hi
  refine ⟨a,ha,hf,fun Y hY => ⟨trace_dist hY a,?_⟩⟩
  rw [trace_dist hY,Complex.ofReal_re]
  exact hp _ (mem_powerset.mpr hY)

theorem Front.operator_split (h : Front σ W L n) {U : Labels} (hU : U ⊆ W (n+1)) :
    let V := W (n+1)
    let Z := ∑ S ∈ V.powerset, flowList V (through L (n+2)).reverse (seedPts V U) S
    ∃ a : Labels → ℝ, (∀ S ∈ V.powerset, 0 ≤ a S) ∧
      (∀ f, forwardLaw W L (n+1) f = ∑ S ∈ V.powerset, a S * f S) ∧
      (omega V a * O (wires V U)).trace = (Z:ℂ) ∧ Z ≤ ∑ S ∈ V.powerset, a S := by
  intro V Z
  obtain ⟨a,ha,hf,_,_⟩ := h.coefficients le_rfl
  refine ⟨a,ha,hf,?_,?_⟩
  · unfold Z V
    rw [trace_output hU,h.split_identity,hf]
  · unfold Z V
    rw [h.split_identity,hf]
    exact sum_le_sum fun S hS =>
      mul_le_of_le_one_right (ha _ hS) (sum_seedPts_overlap_le_one hU S)

end
end Paper.DepthProof
