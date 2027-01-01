import Paper.DepthCountCertificate
import Paper.DepthCountCosts

/-!
# Exact interpolation identities for the 105 signed probes

The monomial tests determine the projection on every homogeneous
polynomial of degree 104. The numerator corresponding to tangential
displacement zero is the central one.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Kernel.Cert

open Walk

def linear (f : Probe → ℕ) : ℤ :=
  (probes.map fun s => ((s.pos : ℤ)-s.neg) * f s).sum

def term (i : ℕ) (s : Probe) : ℕ := s.a ^ i * s.b ^ (104-i)

theorem denominator_pos : 0 < denominator := by decide +kernel

private theorem moment_all : ∀ i : Fin 105,
    linear (term i.val) = (if i.val = 52 then (denominator:ℤ) else 0) := by
  decide +kernel

theorem moment (i : ℕ) (hi : i ≤ 104) :
    linear (term i) = (if i = 52 then (denominator:ℤ) else 0) :=
  moment_all ⟨i,by omega⟩

theorem small_eval : linear Probe.small = 0 := by decide +kernel

theorem value_eval (c : ℕ) (hc : Scheduled c) :
    linear (fun s => s.value c) = (denominator:ℤ)*aggregate c := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Paper.DepthCount.Kernel.Cert
