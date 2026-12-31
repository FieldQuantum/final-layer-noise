import Paper.ArxivDefect
import Paper.RouteRectanglesGrid
import Paper.LiteralScalePairs

/-!
# The arXiv S3 defect estimate as input to the S4 band argument

The S3 marks include sparse occupied blocks and mixed neighborhoods.
The change of predicates matters for the signed identity. We use the
joint estimate for these very marks and preserve its activity through
the physical pair criterion. This gives both sampling exponents for
either width in S3. The numerical depth bound in S9 has a separate proof.
-/

set_option autoImplicit false
namespace Paper.NewPlanar
open Real Filter FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CoarseGrid
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewSlide (block)
open Paper.ReviewWhole (beta)
open Paper.ReviewWhole.Variable (Width width)
open Paper.RouteRectangles (partition)
open Paper.ArxivJoint (q)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

/-- The criterion allows every lower bound on one coordinate span.
The signed estimate uses the larger of the two actual coordinate gaps. -/
theorem span_le_gap {u v : Point} {R : ℕ} (h : spanAtLeast u v R) :
    R ≤ blockGap u v := by
  obtain ⟨a, h⟩ := h
  unfold blockGap natDist
  cases a <;> simp only [coord, Bool.false_eq_true, ite_false, ite_true] at h <;> omega

/-- The same exponent works for both unread rows and unread columns.
The diagonal case in the criterion does not need two distinct measured
endpoints. Its allowed span is zero. -/
theorem sharp_pair (hσ : Cyclic σ) (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100)
    (hn : 1 ≤ ReviewSlide.count L d K) :
    GroupCost.SharpPairEstimate σ (partition H hn) d (beta (√(2*q d))) := by
  intro M i j R hr P hp hu axis hc hsep
  rw [RouteRectangles.grid_blocks] at hr
  simp only [RouteRectangles.grid_blocks] at hu
  have hR := span_le_gap hr
  by_cases hij : i = j
  · subst j
    have hz : R = 0 := by simpa [blockGap, natDist] using hR
    rw [hz, Nat.cast_zero, neg_zero, exp_zero, mul_one]
    refine (RouteRectangles.pair_le_one σ d i i).trans ?_
    have hn' : (1:ℝ) ≤ ReviewSlide.count L d K := by exact_mod_cast hn
    exact one_le_mul_of_one_le_of_one_le
      (by linarith only [Real.add_one_le_exp (1:ℝ)])
      (le_add_of_le_of_nonneg (one_le_pow₀ hn') (exp_pos _).le)
  have hs : separate P := by
    rcases hc with rfl | rfl
    · exact Or.inl hsep
    · exact Or.inr hsep
  have hd : 1 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  obtain ⟨hq,hq',_,_⟩ := ArxivDefect.activity H.deep
  have h := ArxivPlanar.measured_rates hd H.positive hn hp (fun x => hu x.val x.property)
    hs (ArxivJoint.joint hσ H he hn hij) hq hq'
  refine h.2.trans (mul_le_mul (by linarith only [Real.add_one_le_exp (1:ℝ)]) ?_
    (by positivity) (by positivity))
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (Nat.cast_le.mpr hR))) (sq_nonneg _)) le_rfl

/-- The side length 40 d K and the logarithmic unread exponent are
chosen before the schedule and all physical inputs. The partition is
only required on the large-grid branch of the band argument. -/
theorem uniform_scale (H : Width d K)
    (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) :
    ∃ (P : BandClosure.Parameters) (C c : ℝ),
      LiteralScale.Rates P (40*d*K) (beta (√(2*q d))) ∧
      P.v = exp (-|log (√(2*q d))|/36) ∧
      1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ → GroupAssembly.Scale σ d C c := by
  have hd : 4 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  have hD : 1 ≤ 40*d*K := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) H.positive
  have hb : 1 ≤ beta (√(2*q d)) := (by norm_num : (1:ℝ) ≤ 2).trans
    (ArxivDefect.activity H.deep).2.2.2
  obtain ⟨P,C,c,hc,_,_,_,hC,hpos,_,h⟩ := LiteralScale.of_pairs hD hb (12*(40*d*K)) le_rfl
  refine ⟨P,C,c,hc,?_,hC,hpos,?_⟩
  · rw [hc.discount_eq, GroupCost.sharpDiscount, beta]
    congr 1
    ring
  intro σ hσ
  refine h hσ hd ?_
  intro L hL
  have hn := le_trans (by decide : 1 ≤ 2) (RouteRectangles.large_grid H hL)
  exact ⟨_, partition H hn, sharp_pair hσ H he hn⟩

end
end Paper.NewPlanar
