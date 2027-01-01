import Paper.ProtocolWeightLocal

/-!
# SM S9. Product of XEB estimates from the same shots as conditional TV

At each cut, take the sample mean for each patch before multiplying
patch scores. We condition on the full-depth cache, transpose the
shot and patch coordinates and integrate the independent caches.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Coupled

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical Paper.Empirical.Patch
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore Paper.RouteEstimates.Distance
open Paper.ProtocolWeight.Multi
noncomputable section

variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V)

def rowScore (m : Fin 41 → ℕ) (d : Fin 41) (t : Lists A B)
    (a : Fin (m d) → Observation V B) :=
  ∏ r, (M r).plan.localXEB m d (ideal (born (G r)) (M r).z d) (t r)
    (fun j => (a j).2 r)

def xebReport (B : ℕ) (m : Fin 41 → ℕ) (d : Fin 41)
    (a : Lists A B × Records m (Observation V B)) :=
  rowScore M G m d a.1 (a.2 d)

def localMean (m : Fin 41 → ℕ) (d : Fin 41) (r : R) (t : Fin B → Full A r) :=
  mean (iid ((M r).plan.shot ((M r).kernel (G r) (loc r) w (γ r) (q r)) t d))
    ((M r).plan.localXEB m d (ideal (born (G r)) (M r).z d) t)

theorem given_lists (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1)
    (m : Fin 41 → ℕ) (d : Fin 41) (t : Lists A B) :
    mean (streams m (shot M G loc w γ q t))
        (fun a => rowScore M G m d t (a d)) =
      ∏ r, localMean M G loc w γ q m d r (t r) := by
  refine (product_coordinate (p := fun i => iid (shot M G loc w γ q t i))
    (fun i => iid_sum (shot_sum M G loc w γ q hq t i) (m i)) d
    (rowScore M G m d t)).trans ?_
  exact projection (shot M G loc w γ q t d) (marginal M G loc w γ q t d)
    Prod.snd (bits_mean M G loc w γ q t d)
    (fun r => (M r).plan.localXEB m d (ideal (born (G r)) (M r).z d) (t r))

theorem xeb_mean (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (hB : 0 < B) (hm : 0 < m d) :
    mean (run M G loc w γ q B m) (xebReport M G B m d) =
      ∏ r, (M r).targetXEB (G r) (loc r) w (γ r) (q r) d := by
  unfold run Batch.run xebReport
  rw [joint_mean (caches (plans M) B) (fun t => streams m (shot M G loc w γ q t))
    (fun t a => rowScore M G m d t (a d))]
  simp_rw [given_lists M G loc w γ q hq]
  refine (independent_product (fun r => (M r).plan.cache B)
    (localMean M G loc w γ q m d)).trans ?_
  refine prod_congr rfl fun r _ => ?_
  exact ((M r).plan.local_mean ((M r).kernel_sum (G r) (loc r) w (γ r) (hq r))
    B m d (ideal (born (G r)) (M r).z d)).trans
    ((M r).xeb_prefix (G r) (loc r) w (γ r) (q r) (hq r) (hG r) (hd r) hB hm)

end
end Paper.ProtocolWeight.Coupled
