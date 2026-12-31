import Paper.NewGeometry
import Paper.DepthProofPhysical

/-!
# The reverse mass for the incidence cut, using nearest-end squares

The rate 384/101 from SM 2488–2492 is retained until the final step.
The stated 3.79 bound follows by taking the smaller rate in the estimate.
-/

set_option autoImplicit false

namespace Paper.NewGeometry

open FinalLayer Finset Paper.DepthGeometry Paper.ShellJoint Paper.ShellCut Paper.DepthProof
open scoped Classical

noncomputable section

variable {L N K ℓ d n q : ℕ} {P : Partition L (N*K) ℓ} {v : Point} {A : Finset ℕ}
  {Z : Labels} {ξ : Record} {σ : ℕ → Fin 4} {r : ℝ}

/-- A nonempty incidence set incurs an additional population charge. -/
def rate (B : ℕ) (F : ℝ) (h : ℕ) (r : ℝ) : ℝ :=
  if B = 0 then r*h else max (996/1000*F) (r*h)

theorem printed_rate (B : ℕ) (F : ℝ) (h : ℕ) :
    rate B F h (379/100) = demand B F h := by
  simp [rate,demand]

/-- Every complete charged period, for arbitrary split lengths. The same
fixed choices witness the shell and cell demands. -/
theorem charge (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z) (hξ : ξ ∈ records P d v A Z)
    (ht : n+q=d) (hr : r ≤ 384/101) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    Periods V.sites (core L d V).sites U J (reverseLayers σ L d V ξ.I) d n q
      (allowed P d v A Z ξ) (rate ξ.I.card (score P v ξ) A.card r) := by
  intro V U J S hh h₀ hg
  obtain ⟨_,_,hall⟩ := nearest_period hd hℓ hK hN hσ hv hA hZ hξ hg
  obtain ⟨hcell,_,hperiod⟩ := hall S hh (h₀.trans sdiff_subset) rfl
  intro t hlow hhigh
  let u := fun j => disagreements (core L d V).sites (S (n+(t+j)))
  have hx := hperiod (n+t) (by omega) (by omega)
  simp only [Nat.add_assoc] at hx
  have hreal : 1536 * (A.card : ℝ) ≤ 101 * ∑ j ∈ range 4, (u j : ℝ) := by
    exact_mod_cast hx
  have hb : 4 * (r*A.card) ≤ ∑ j ∈ range 4, (u j : ℝ) := by
    linarith only [hreal,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg A.card)]
  unfold rate
  split
  · exact hb
  next h =>
    have hne := card_pos.mp (Nat.pos_of_ne_zero h)
    have hs : 4 * (996/1000 * score P v ξ) ≤ ∑ j ∈ range 4, (u j : ℝ) := by
      have ha := sum_le_sum (s := range 4) fun j hj =>
        hcell hne (n+(t+j)) (by have := mem_range.mp hj; omega)
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at ha
      exact ha
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact max_le hs hb

/-- SM 2549–2557. The positivity restriction is applied to the summed
path law. No expectation in the tilted one-step bound is conditioned on
a later endpoint. This handles both 379/100 and 384/101. -/
theorem reverse (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z) (hξ : ξ ∈ records P d v A Z)
    (ht : n+q=d) (hn : 0 < n) (hq : 7 < q) (h₀ : 0 ≤ r) (hr : r ≤ 384/101) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    mass d V.sites U J (backward σ L d V ξ.I) (allowed P d v A Z ξ) ≤
      splitZ V.sites (U \ J) (reverseLayers σ L d V ξ.I) n *
        Real.exp (-((363/5000 : ℝ)*((q:ℝ)-7)*rate ξ.I.card (score P v ξ) A.card r)) := by
  intro V U J
  have hl : 0 < ℓ := by omega
  have hk : 0 < K := by omega
  obtain ⟨_,_,hI⟩ := record_facts hl hk hv hξ
  have hw := record_wide P hd hℓ hK hv ξ.j
  have hc := core_active_time (fun b => (by omega : d < d*2+200).trans_le (hw b))
    (fun _ hi => incidence_artificial hl hk hv (hI hi)) σ
  have hs := core_sweep hσ (region_sub_grid P hl hk hv ξ.j) hc
    ((Nat.add_comm q n).trans ht) hn
  have hr₀ : 0 ≤ rate ξ.I.card (score P v ξ) A.card r := by
    unfold rate
    split
    · exact mul_nonneg h₀ (Nat.cast_nonneg _)
    · exact le_max_of_le_right (mul_nonneg h₀ (Nat.cast_nonneg _))
  have hm := reverse_mass ht (cyclic_clock (CycleCircuit.reverseAt_cyclic hσ d) _) hs hq
    (fun i _ => reverseLayers_internal σ L d V ξ.I i) hr₀
    (charge hd hℓ hK hN hσ hv hA hZ hξ ht hr)
  rw [through_reverseLayers] at hm
  simpa only [DepthNumbers.κ,Rat.cast_div,Rat.cast_ofNat] using hm

/-- Choose the split from the stopping record alone and substitute the
displayed coefficient 3.79. Empty incidence sets take the shell-only rule. -/
theorem record_reverse (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hN : 3 ≤ N) (hσ : Cyclic σ) (hv : v ∈ grid N)
    (hA : A ⊆ Icc 1 6000) (hZ : prescribed P v Z) (hξ : ξ ∈ records P d v A Z) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    ∃ τ, Passes (scale d) ℓ ξ.I.card (score P v ξ) τ ∧
      7 < inputLayers d τ ∧
      mass d V.sites U J (backward σ L d V ξ.I) (allowed P d v A Z ξ) ≤
        splitZ V.sites (U \ J) (reverseLayers σ L d V ξ.I) (outputLayers d τ) *
          Real.exp (-((363/5000 : ℝ)*((inputLayers d τ:ℝ)-7)*
            demand ξ.I.card (score P v ξ) A.card)) := by
  intro V U J
  obtain ⟨X,_,_,_,_,hj,he⟩ := mem_records.mp hξ
  obtain ⟨τ,hp⟩ := pass_choice hd hj.2.2.1
  rw [he] at hp
  obtain ⟨ht,hq,hn,_⟩ := split_valid hd hp.admissible
  refine ⟨τ,hp,hq,?_⟩
  rw [← printed_rate]
  exact reverse hd hℓ hK hN hσ hv hA hZ hξ ((Nat.add_comm _ _).trans ht)
    (by omega) hq (by norm_num) (by norm_num)

end
end Paper.NewGeometry
