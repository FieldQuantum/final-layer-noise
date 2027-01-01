import Paper.DepthCountFresh

/-!
# Arbitrary phase and order of the four matchings (SM S11)

The first Boolean of a matching is its direction, the second the parity.
Starting the classification at any position in any cyclic permutation,
in either direction, gives the three potential rows used below.
-/
set_option autoImplicit false

namespace Paper.DepthCount

inductive Step
  | alternating | first | second
  deriving DecidableEq

namespace Step

def shift : Step → Step
  | alternating => alternating
  | first => second
  | second => first

def b : Step → ℕ
  | second => 2
  | _ => 1

def b₀ : Step → ℕ
  | first => 2
  | _ => 1

def classify (prev now next : Bits) : Step :=
  if prev.1 = now.1 then second else if now.1 = next.1 then first else alternating

abbrev allDistinct (p q r s : Bits) :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s

/-- Exhaustive coverage of the 24 permutations. For each row the
perpendicular directions are exactly those used by the moment estimate. -/
theorem cyclic (p q r s : Bits) (hd : allDistinct p q r s) :
    let t := classify p q r
    classify q r s = t.shift ∧
      (t = alternating → q.1 ≠ p.1 ∧ q.1 ≠ r.1 ∧ q.1 = s.1) ∧
      (t = first → q.1 ≠ p.1 ∧ q.1 = r.1 ∧ q.1 ≠ s.1) ∧
      (t = second → q.1 = p.1 ∧ q.1 ≠ r.1 ∧ q.1 ≠ s.1) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases r with ⟨e,f⟩
  rcases s with ⟨g,h⟩
  revert hd e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem schedule (t : Step) :
    (t.b = 1 ∧ t.shift.b = 1) ∨ (t.b = 1 ∧ t.shift.b = 2) ∨
    (t.b = 2 ∧ t.shift.b = 1) := by
  cases t <;> decide

noncomputable def phi (t : Step) (u₁ u₂ u₃ : ℝ) : ℝ :=
  match t with
  | alternating => -u₁ + u₃
  | first => -u₁ + u₂ + u₃
  | second => 2 * u₃

noncomputable def X (t : Step) (A C : ℝ) : ℝ :=
  match t with
  | first => A
  | _ => C

noncomputable def Y (t : Step) (A E : ℝ) : ℝ :=
  match t with
  | second => E
  | _ => A

theorem phi_limits (t : Step) {u₁ u₂ u₃ : ℝ}
    (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃) :
    -u₁ ≤ t.phi u₁ u₂ u₃ ∧ t.phi u₁ u₂ u₃ ≤ t.b * (u₁+u₂+u₃) ∧
      t.phi u₁ u₂ u₃ ≤ u₂ + 2*u₃ := by
  cases t <;> norm_num [phi,b] <;> constructor <;> try constructor
  all_goals linarith

theorem phi_initial (t : Step) {u₁ u₂ u₃ v : ℝ}
    (hv : 0 ≤ v) (h₁ : 0 ≤ u₁) (h₂ : 2*u₂ ≤ v) (h₃ : 2*u₃ ≤ v) :
    t.phi u₁ u₂ u₃ ≤ v := by
  cases t <;> simp only [phi] <;> linarith

theorem step (t : Step) {u₀ u₁ u₂ u₃ m A C E : ℝ}
    (h₁ : u₁ ≤ m) (hA : A ≤ m) :
    t.shift.phi (u₂-C) (u₃+E) (u₀+A) ≤
      t.phi u₁ u₂ u₃ - (u₁+u₂+u₃) + t.b₀*u₀ + 2*m + t.X A C + t.Y A E := by
  cases t <;> norm_num [phi,shift,b₀,X,Y] <;> linarith

noncomputable def extra (t : Step) (u₀ δ₃ : ℝ) : ℝ :=
  match t with
  | alternating => 0
  | first => u₀
  | second => δ₃

theorem introduction (t : Step) {u₀ u₁ u₂ u₃ δ₁ δ₂ δ₃ : ℝ}
    (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    t.phi (u₁+δ₁) (u₂+δ₂) (u₃+δ₃) - ((u₁+δ₁)+(u₂+δ₂)+(u₃+δ₃)) + t.b₀*u₀ ≤
      t.phi u₁ u₂ u₃ - (u₁+u₂+u₃) + u₀ + t.extra u₀ δ₃ := by
  cases t <;> norm_num [phi,b₀,extra] <;> linarith

open Paper.DepthNumbers

/-- No fresh sites. C and E are the changes on the next two matchings
with C carrying the opposite sign. -/
theorem aligned_tilt {Ω : Type*} [Fintype Ω] (t : Step) {w A C E : Ω → ℝ}
    (hw : ∀ k, 0 ≤ w k) {m : ℕ} {u₁ u₂ u₃ : ℝ}
    (h₁ : u₁ ≤ m) (hA : ∀ k, A k ≤ m)
    (hX : Perpendicular w (fun k => t.X (A k) (C k)) m)
    (hY : Perpendicular w (fun k => t.Y (A k) (E k)) m) :
    ∑ k, w k * Real.exp (-(Real.log (5/4) * m)) *
      Real.exp ((κ : ℝ) * t.shift.phi (u₂-C k) (u₃+E k) (A k)) ≤
      Real.exp ((κ : ℝ) * (t.phi u₁ u₂ u₃ - (u₁+u₂+u₃))) := by
  apply tilt hw hX hY
  intro k
  simpa only [zero_add, mul_zero, add_zero] using
    t.step (u₀ := 0) (u₂ := u₂) (u₃ := u₃) (C := C k) (E := E k) h₁ (hA k)

/-- Fresh-site extension for all three rows of the cyclic-order table. -/
theorem with_fresh {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (t : Step)
    {w u₀ δ₁ δ₂ δ₃ : Ω → ℝ} (hw : ∀ k, 0 ≤ w k) (hn : ∑ k, w k = 1)
    {g : ℕ} (hU : BitSum w u₀ g) (hV : BitSum w δ₃ g)
    (hd₁ : ∀ k, 0 ≤ δ₁ k) (hd₂ : ∀ k, 0 ≤ δ₂ k)
    {v A C E : Ω → Γ → ℝ} {m : Ω → ℕ} {u₁ u₂ u₃ : ℝ}
    (hv : ∀ k j, 0 ≤ v k j) (h₁ : ∀ k, u₁+δ₁ k ≤ m k) (hA : ∀ k j, A k j ≤ m k)
    (hX : ∀ k, Perpendicular (v k) (fun j => t.X (A k j) (C k j)) (m k))
    (hY : ∀ k, Perpendicular (v k) (fun j => t.Y (A k j) (E k j)) (m k)) :
    (4/3 : ℝ)^g * (∑ k, w k * ∑ j, v k j * Real.exp (-(Real.log (5/4) * m k)) *
      Real.exp ((κ : ℝ) *
        t.shift.phi (u₂+δ₂ k-C k j) (u₃+δ₃ k+E k j) (u₀ k+A k j))) ≤
      Real.exp ((κ : ℝ) * (t.phi u₁ u₂ u₃ - (u₁+u₂+u₃)) + 364/1000*g) := by
  have hb : BitSum w (fun k => t.extra (u₀ k) (δ₃ k)) g := by
    cases t
    · exact bitSum_zero hn g
    · exact hU
    · exact hV
  apply fresh_tilt hw hU hb hv hX hY
  intro k j
  refine (t.step (u₀ := u₀ k) (u₂ := u₂ + δ₂ k) (u₃ := u₃ + δ₃ k)
    (C := C k j) (E := E k j) (h₁ k) (hA k j)).trans ?_
  exact add_le_add_right (add_le_add_right (add_le_add_right
    (t.introduction (hd₁ k) (hd₂ k)) _) _) _

end Step
end Paper.DepthCount
