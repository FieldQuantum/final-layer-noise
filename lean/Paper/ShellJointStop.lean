import Paper.ShellJointStopRun

/-! Existence and uniqueness of the first passing shell rectangle in SM S11. -/
set_option autoImplicit false
namespace Paper.ShellJoint
open Real Finset FinalLayer Paper.DepthGeometry
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {v : Point}

/-- Every support has a passing test, including the empty support. The two
cardinalities in the stopping proof are physical cell counts. -/
theorem exists_first (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (X : Finset Point) : ∃ j, First P d v X j := by
  have he : ∃ j, 12003 ≤ j ∧ j ≤ 49*K/100 ∧ Pass P d v X j := by
    by_contra! hf
    obtain ⟨hx,hl,hu⟩ := scale_widths hd hℓ
    exact Stopping.failed_run (J := 49*K/100) hx hl hu (by omega) (by omega)
      (fun j => (DepthGeometry.occupied P v X j).card)
      (fun j => (record P v X j).I.card)
      (record_growth P (by omega) (by omega) hv X)
      (fun j hj hj' => failed_test P hd hℓ hK hN hv hj hj' X (hf j hj hj'))
  obtain ⟨h₁,h₂,h₃⟩ := Nat.find_spec he
  exact ⟨Nat.find he,h₁,h₂,h₃,fun t ht ht' h => Nat.find_min he ht'
    ⟨ht,ht'.le.trans h₂,h⟩⟩

theorem existsUnique_first (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hv : v ∈ grid N) (X : Finset Point) : ∃! j, First P d v X j := by
  obtain ⟨j,hj⟩ := exists_first P hd hℓ hK hN hv X
  exact ⟨j,hj,fun _ ht => ht.unique hj⟩

end
end Paper.ShellJoint
