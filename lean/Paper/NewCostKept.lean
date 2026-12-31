import Paper.NewCostDirect
import Paper.ReviewTensorBudget

/-!
# S2. A supplied retained set and supplied width

Overriding just the history field connects the existing cached sweep to
the literal-width retained distribution. The retained loop queries only
gate entries and takes independent words indexed by the retained sites.
-/
set_option autoImplicit false
namespace Paper.NewCost
open Finset Real FinalLayer Paper.Circuit Paper.CycleCircuit Paper.Sampler
open Paper.CyclePrecision Paper.OracleInput Paper.CycleColumns
open Paper.NewMethods (printed)
variable {σ : ℕ → Fin 4} {L d T j K M w : ℕ} {ε Z : ℝ}
  {U : Gates σ L d} {o : Service σ L d}

private def onHeader (o : Service σ L d) (K M w t : ℕ)
    (R : Finset (Site L)) (s : KeptTape R M) (c : Header) (hc : c = header L d K M) :
    (↥R → Bool) × ℕ :=
  let q := { c with history := w }
  let y := OperationalCost.keepCore o q R (Service.configuredSeed c hc R s)
  (y.1, t + R.card * c.b + y.2)

/-- The only replacement of the configured fields is the supplied
integer width. The seed length and gate queries remain unchanged. -/
def keep (o : Service σ L d) (K M w : ℕ) (R : Finset (Site L))
    (s : KeptTape R M) : (↥R → Bool) × ℕ :=
  let p := configure L d K M
  onHeader o K M w p.2 R s p.1 (configure_spec L d K M).1

private theorem price {t v c : ℕ} (ht : t ≤ 3*(v+c)) (p b : ℕ) :
    p+b+t ≤ 3*(p+b+c+v) := by omega

private theorem priced {α : Type} {u v z : α × ℕ} {c : ℕ}
    (h : OperationalCost.Simulates u (OperationalCost.pay v c)) (hz : v = z) (p b : ℕ) :
    u.1 = z.1 ∧ p+b+u.2 ≤ 3*(p+b+c+z.2) := by
  subst z
  have ht : u.2 ≤ 3 * (v.2 + c) := h.2
  exact ⟨h.1, price ht p b⟩

private theorem change_header (ho : o.Entries U T j) (K M w : ℕ)
    (R : Finset (Site L)) (s : KeptTape R M) :
    let q := { header L d K M with history := w }
    o.retainedCore q R s =
      ArticleWindow.retained (allowance d T j (L*L) M) M w (o.transcript M) R s := by
  intro q
  simp only [q, header, Service.retainedCore, ho.gates_eq, ArticleWindow.retained]

private theorem onHeader_spec (ho : o.Entries U T j) (K M w t : ℕ)
    (R : Finset (Site L)) (s : KeptTape R M) (c : Header) (hc : c = header L d K M) :
    let a := allowance d T j (L*L) M
    let r := gateBits L d M
    let y := ArticleWindow.retained a M w (o.transcript M) R s
    (onHeader o K M w t R s c hc).1 = y.1 ∧
      (onHeader o K M w t R s c hc).2 ≤
        3 * (t + R.card * bits (L*L) M + o.gateTime r (r+2) + y.2) := by
  subst c
  intro a r y
  let q := { header L d K M with history := w }
  have hs := OperationalCost.keepCore_simulates o q R s
  have hy : o.retainedCore q R s = y := change_header ho K M w R s
  exact priced hs hy t (R.card * bits (L*L) M)

/-- Individual seeds, including those that visit records of zero Born
mass, agree with the finite retained sampler. -/
theorem keep_simulates (ho : o.Entries U T j) (K M w : ℕ)
    (R : Finset (Site L)) (s : KeptTape R M) :
    let a := allowance d T j (L*L) M
    let r := gateBits L d M
    let y := ArticleWindow.retained a M w (o.transcript M) R s
    let p := configure L d K M
    (keep o K M w R s).1 = y.1 ∧
      (keep o K M w R s).2 ≤
        3 * (p.2 + R.card * bits (L*L) M + o.gateTime r (r+2) + y.2) :=
  onHeader_spec ho K M w (configure L d K M).2 R s _ (configure_spec L d K M).1

theorem keep_cost (ho : o.Entries U T j) (hw : w ≤ rows L K M)
    (R : Finset (Site L)) (s : KeptTape R M) :
    (keep o K M w R s).2 ≤ 3 * totalBudget d K (allowance d T j (L*L) M) (L*L) M := by
  have ht := card_le_univ R
  rw [show Fintype.card (Site L) = L*L by simp [Site]] at ht
  have hb : R.card * bits (L*L) M ≤ randomBits (L*L) M :=
    Nat.mul_le_mul_right _ (show R.card ≤ 2*(L*L) by omega)
  apply (keep_simulates ho K M w R s).2.trans
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add
    ((Nat.add_le_add (Nat.add_le_add (configure_cost _ _ _ _ _) hb)
      (ho.gateTime_le M)).trans (Nat.le_add_right _ _))
    ((stage_and_retain (ho.available M).answers R (hw.trans (rows_le _ _ _)) s).trans
      (ArticleWindow.sample_budget d hw)))

theorem keep_law (ho : o.Entries U T j) (K M w : ℕ) (R : Finset (Site L)) :
    LabelWords.empirical (fun s : KeptTape R M => (keep o K M w R s).1) =
      ArticleWindow.before (allowance d T j (L*L) M) M w (o.transcript M) R := by
  simp only [fun s => (keep_simulates ho K M w R s).1]
  rfl

/-- The contraction and transition allocations use the true prefix law
even when the executable suffix draws from its rounded kernels. -/
theorem keep_accuracy (ho : o.Entries U T j) (K : ℕ) (hL : 0 < L)
    (he : 0 < ε) (hm : 1 ≤ ε*M) (hw : w ≤ L) (R : Finset (Site L)) :
    let p := born σ L d U
    tv (marginalDist p R)
      (LabelWords.empirical (fun s : KeptTape R M => (keep o K M w R s).1)) ≤
      tv (marginalDist p R) (rowSampler p R w) + ε/4 + ε/8 := by
  intro p
  rw [keep_law ho, ArticleWindow.before_eq (ho.available M) hw]
  exact ReviewTensor.retained_budget hL he hm (stage_accurate (ho.available M).answers) R w

/-- A supplied retained set needs no rate service. Both the TV comparison
and the polynomial apply for each circuit separately. -/
theorem every_kept (d T j : ℕ) (hZ : 0 < Z) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L M : ℕ} {ε : ℝ}
      (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
      1 ≤ L → 0 < ε → ε ≤ 1 → 1 ≤ ε*M → (M:ℝ) ≤ 2/ε →
      ∀ R : Finset (Site L),
      let w := printed L Z ε
      let p := born σ L d U
      let f := keep o ⌈2*Z⌉₊ M w R
      tv (marginalDist p R) (LabelWords.empirical (fun s => (f s).1)) ≤
        tv (marginalDist p R) (rowSampler p R w) + ε/4 + ε/8 ∧
        ∀ s : KeptTape R M, ((f s).2 : ℝ) ≤ B * (↑(L*L) + 2/ε + 1)^q := by
  obtain ⟨B,q,h⟩ := (PolynomialIn.const 3).mul (service_polynomial d ⌈2*Z⌉₊ T j)
  refine ⟨B,q,?_⟩
  intro σ L M ε U o ho hL he he' hl hu R w p f
  have hw := printed_le hZ hL he he' hl
  refine ⟨keep_accuracy ho _ hL he hl (hw.trans (rows_le _ _ _)) R,?_⟩
  intro s
  have ht := (keep_cost ho hw R s).trans (h (L*L) M)
  refine ((Nat.cast_le (α := ℝ)).mpr ht).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  gcongr

end Paper.NewCost
