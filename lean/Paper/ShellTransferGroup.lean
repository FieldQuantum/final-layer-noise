import Paper.ShellTransferCircuit
import Paper.ShellJoint

/-!
# Uniform pair criterion for a given physical grouping

A family of groups with distinct first or second coordinates suffices.
The common rate one is uniform over the explicit depth range.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer
open Real Finset FinalLayer Paper.Circuit Paper.ShellCut Paper.DepthProof
noncomputable section

variable {L d : ℕ}

def JointEstimate (σ : ℕ → Fin 4) (P : Tiling L d) : Prop :=
  ∀ (S : Finset (Site L)) (i j : ↥S), ShellEstimate σ P S i j

def OneCopyEstimate (σ : ℕ → Fin 4) (P : Tiling L d) : Prop :=
  ∀ S : Finset (Site L), ShellJoint.OneCopy (flipMeasure σ L d S) (table σ L d S)
    (blocks L d) (measuredShell P S) (scale d)

theorem joint_of_oneCopy (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (hone : OneCopyEstimate σ P) : JointEstimate σ P :=
  fun S i j => ShellJoint.joint (scale_ge hd) (table_flipLaw σ L d S) (hone S) i j

theorem group_estimate (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (J : JointEstimate σ P)
    (S : Finset (Site L)) (i j : ↥S) (R : ℕ)
    (hs : spanAtLeast (groupOf P i.val) (groupOf P j.val) R)
    (A : Labels) (hA : A ⊆ grid (groups L d))
    (hu : ∀ a ∈ S, groupOf P a ∉ A)
    (c : Point → ℕ) (hc : c = Prod.fst ∨ c = Prod.snd)
    (hsplit : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a ≠ c b) :
    pairMean (flipMeasure σ L d S) (fun u => marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((groups L d : ℝ)^2 * exp (-(R:ℝ)) + exp (-(A.card:ℝ))) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, c = coord b := by
    rcases hc with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have hsep : Set.InjOn (coord b) (↑A : Set Point) := by
    rw [← hb]
    intro a ha z hz he
    by_contra hne
    exact hsplit a ha z hz hne he
  obtain ⟨hmi,hn⟩ := flipMeasure_cellEntries_mass_eq_one σ L d S i j
  have h := group_pair (E := fun a b : ↥S => nearSite d a.val b.val)
    (N := groups L d) (i := i) (j := j) (R := R)
    (p := fun u => marginal σ L d S u.1) (z := Prod.snd) (ν := flipMeasure σ L d S)
    (cell := measuredCell P S) (scale_ge hd) (cells_lower hd)
    (fun a => siteCell_mem P a.val) (fun _ _ h => siteCell_touch P (ell_gap hd) h)
    hs hA hsep (fun a => hu a.val a.property) (fun u => marginal_nonneg σ L d S u.1)
    hmi hn (factor_signed σ) (J S i j)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (exp_le_exp.mpr ?_)) (by positivity))
  rw [neg_mul, neg_le_neg_iff]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (beta_ge (scale_ge hd)))

end
end Paper.ShellTransfer
