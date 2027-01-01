import Paper.DepthProofTilt

/-!
# Exact matching changes in the S11 potential table

The forward and reverse bounds only need one side of one change inequality.
For the complete update calculation we record the number of sites flipped,
both signs on every monitored matching, and each unrelaxed potential row.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Paper.DepthGeometry Paper.DepthCount Paper.SwapScheduleConcrete
open scoped Classical
noncomputable section

variable {V W S : Labels} {m : Fin 4} {e : Edge} {es : List Edge}
  {σ : ℕ → Fin 4} {i : ℕ}

theorem trace_solution {a b : ℝ} :
    (16*a + 4*b = 8 ∧ 4*a + 16*b = 8) ↔ (a = 2/5 ∧ b = 2/5) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private theorem turn_flip (hmix : ¬(e.1 ∈ S ↔ e.2 ∈ S)) (b : Bool) :
    ∃ p, (p = e.1 ∨ p = e.2) ∧ ¬(p ∈ turn e b S ↔ p ∈ S) ∧
      ∀ x, x ≠ p → (x ∈ turn e b S ↔ x ∈ S) := by
  obtain ⟨p,hp⟩ := turn_one_site e S b
  have hn : ¬(p ∈ turn e b S ↔ p ∈ S) := by
    intro h
    have he : turn e b S = S := by
      ext x
      by_cases hx : x = p
      · rwa [hx]
      exact hp x hx
    exact hmix (he ▸ turn_pair S e b)
  exact ⟨p,or_iff_not_imp_left.mpr (fun h => by_contra fun h' =>
    hn (turn_skip h h' S b)),hn,hp⟩

private theorem insert_flip {p : Point} {S T U : Labels}
    (h : ∀ x, x ≠ p → (x ∈ T ↔ x ∈ S)) (hp : ¬(p ∈ T ↔ p ∈ S)) (hu : p ∈ U ↔ p ∈ T) :
    (U \ S) ∪ (S \ U) = insert p ((U \ T) ∪ (T \ U)) := by
  ext x
  by_cases hx : x = p
  · simp only [hx,mem_union,mem_sdiff,mem_insert,hu]
    tauto
  · simp only [mem_union,mem_sdiff,mem_insert,hx,h x hx,false_or]

/-- Every unequal gate contributes precisely one distinct flipped site. -/
theorem Serial.flips (h : Serial W m es) (coin : Edge → Bool) (S : Labels) :
    ((run es coin S \ S) ∪ (S \ run es coin S)).card = charge es S := by
  induction es generalizing S with
  | nil => simp [charge,badEdges,run]
  | cons e es ih =>
    rw [h.charge_cons,run]
    by_cases he : e.1 ∈ S ↔ e.2 ∈ S
    · rw [if_pos he,Nat.add_zero,turn,if_pos he]
      exact ih h.tail S
    rw [if_neg he]
    let T := turn e (coin e) S
    let U := run es coin T
    obtain ⟨p,hp,hne,hs⟩ := turn_flip he (coin e)
    have hu : p ∈ U ↔ p ∈ T := by
      apply run_skip
      intro f hf
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h.disjoint hf
      rcases hp with rfl | rfl
      · exact ⟨h₁,h₂⟩
      · exact ⟨h₃,h₄⟩
    have hset := insert_flip hs hne hu
    have hn : p ∉ (U \ T) ∪ (T \ U) := by simp [hu]
    rw [hset,card_insert_of_not_mem hn]
    exact congrArg (·+1) ((ih h.tail T).trans (h.charge_tail S (coin e)))


theorem Serial.reverse_change (h : Serial W m es) (coin : Edge → Bool)
    (S V : Labels) (n : Fin 4) :
    count V S n ≤ count V (run es coin S) n + charge es S := by
  induction es generalizing S with
  | nil => simp [run,charge,badEdges]
  | cons e es ih =>
    have hh := ih h.tail (turn e (coin e) S)
    rw [h.charge_tail] at hh
    rw [run, h.charge_cons]
    by_cases he : e.1 ∈ S ↔ e.2 ∈ S
    · simpa only [turn, if_pos he, Nat.add_zero] using hh
    · rw [if_neg he, Nat.cast_add, Nat.cast_one]
      obtain ⟨p,hp⟩ := turn_one_site e S (coin e)
      linarith only [hh, change_one_site (p := p) (fun x hx => (hp x hx).symm) V n]

theorem Serial.abs_change (h : Serial W m es) (coin : Edge → Bool) (S V : Labels)
    (n : Fin 4) :
    |count V (run es coin S) n - count V S n| ≤ charge es S :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h.change_bound coin S V n),
    sub_le_iff_le_add'.mpr (h.reverse_change coin S V n)⟩

theorem changes_bound (g : IsLayer W (σ (i+1)) es) (hv : V ⊆ W) (coin : Edge → Bool)
    (S : Labels) :
    let T := run es coin S
    let M : ℝ := charge es S
    count V S (σ (i+1)) ≤ M ∧ |A σ i V S T| ≤ M ∧
      |C σ i V S T| ≤ M ∧ |E σ i V S T| ≤ M := by
  have h := g.serial.abs_change coin S V
  exact ⟨charge_ge g hv S, h _, (abs_sub_comm _ _).trans_le (h _), h _⟩

/-- Exact third column of the cyclic-order table, before charging the
perpendicular exponential moments. -/
theorem potential_table (hσ : Cyclic σ) (i : ℕ) (V S T : Labels) :
    let u₀ := count V S (σ i)
    let u₁ := count V S (σ (i+1))
    let a := A σ i V S T
    let c := C σ i V S T
    let e := E σ i V S T
    potential σ (i+1) V T - potential σ i V S + three σ i V S =
      match kind σ i with
      | .alternating => 2*u₁ + c + a + u₀
      | .first => 2*u₁ + 2*a + 2*u₀
      | .second => u₁ + c + e + a + u₀ := by
  rw [potential_after hσ]
  unfold potential three
  cases kind σ i <;> simp only [Step.shift, Step.phi] <;> ring

end
end Paper.DepthProof
