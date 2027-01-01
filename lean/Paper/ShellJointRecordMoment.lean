import Paper.ShellJointRecordCut

/-! Joint record moments for the measured circuit via the common cut. -/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real FinalLayer Paper.Circuit Paper.DepthGeometry Paper.DepthProof
open Paper.LocalGeometry Paper.ShellCut
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {P : Partition L (N*K) ℓ} {σ : ℕ → Fin 4}

theorem moment_of_price (hσ : Cyclic σ) (hd : 550 ≤ d) (hℓ : 12*d ≤ 5*ℓ)
    (hK : 0 < K) (hp : RecordPrice σ P d) (M : Finset (Site L)) :
    RecordMoment (flipMeasure σ L d M) (table σ L d M)
      (fun x => siteToPoint x.1) P d (scale d) := by
  intro C hC hsep A hA hne Z hZ f hf
  let V := fun v => DepthGeometry.region P v (f v).j
  let E := fun v => eligible P v (Z v) (f v)
  let I := fun v => (f v).I
  let allow := fun v => allowed P d v (A v) (Z v) (f v)
  have hj (v) (hv : v ∈ C) : (f v).j ≤ 49*K/100 := by
    obtain ⟨_,_,_,_,_,hs,_⟩ := mem_records.mp (hf v hv)
    exact hs.2.1
  have hℓ' : 0 < ℓ := by omega
  have hb := record_bound C M V E I allow hσ hd hℓ
    (fun v hv => region_sub_grid P hℓ' hK (hC hv) (f v).j)
    (fun v _ => eligible_sub P v (Z v) (f v))
    (fun v hv => eligible_covers P hℓ' hK (hC hv) (Z v) (f v))
    (fun v hv w hw hn _ hx _ hy => regions_separated hℓ' hK (by omega : d ≤ ℓ)
      (hC hv) (hC hw) (hsep v hv w hw hn) (hj v hv) (hj w hw) hx hy)
    (fun _ _ _ ha => ha.1)
  refine le_trans ?_ (hb.trans (prod_le_prod ?_ ?_))
  · apply le_of_eq
    congr 3
    funext u S
    simp only [pick,scaleCoeff,interior,allow,V]
    congr 2
  · exact fun _ _ => mul_nonneg (by positivity) (mass_nonneg ..)
  · intro v hv
    rw [recordWeight_sq]
    exact hp v (hC hv) (A v) (hA v hv) (hne v hv) (Z v) (hZ v hv) (f v) (hf v hv)

end
end Paper.ShellJoint
