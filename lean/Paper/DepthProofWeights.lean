import Paper.DepthProofPrecision
import Paper.DepthCountDigits

/-!
# Rational weights in the depth-550 reproduction

The rational calculation here follows the 19-place rounding prescription.
The independently checked interpolation table will identify the loop sum
to an interval narrower than a unit in its final rounding.
-/

set_option autoImplicit false
namespace Paper.DepthProof.Precision
open Paper.DepthCount Paper.DepthCount.Kernel Paper.DepthCount.Walk Finset
noncomputable section

def expDigits (c : Nat) : Nat :=
  if c = 867 then 4202102910640502958 else
  if c = 954 then 3851971491677551942 else
  if c = 1040 then 3534546819587801482 else
  if c = 1127 then 3240038112959141391 else
  if c = 1214 then 2970068727128105151 else 2725317930340126032

def floorWeight (c n : Nat) := grid * expDigits c^(2*n) / (n * (10^19)^(2*n))

def totalFloor (c : Nat) : Nat :=
  if c = 867 then 3914040806696506216501687182650690716220386520686272480377363866977411161961467644648887101360 else
  if c = 954 then 75158064027465669152620176795027853076665938164109226052928448029815253474569590027068121868 else
  if c = 1040 then 894640097938295625338410738520330044720017642416773369740838572096470210449975168402180310 else
  if c = 1127 then 10887285729671935557267493923788698175781290520665151850859036215807680890601641523378492 else
  if c = 1214 then 71418821704260574782017839141672034457151373283000766198855651847318879023161845751530 else
  505036804415484064839065272272372158697207298161054529215016012807657299124378830624

def weight (c : ℕ) : ℚ := expDigits c / 10^19

theorem weight_eq (c : ℕ) (hc : Scheduled c) :
    expHi ((c:ℚ)/1000) = weight c := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def loops (c : ℕ) (w : ℚ) : ℚ :=
  ∑ i ∈ range 52, (loopCount c (2*(i+1)):ℚ) * (w^(2*(i+1))/(i+1))

def arcs (c : ℕ) (w : ℚ) : ℚ :=
  ∑ i ∈ range 56, (maxArcCount c (i+1):ℚ) * w^(i+1)

def turnCost (r : ℚ) := (2*r-r*r)/(1-r)^2

def loopTail (r : ℚ) := r^106/(53*(1-r*r))

def arcTail (r : ℚ) := r^57/(2*(1-r))

def scriptPressure (c : ℕ) : ℚ :=
  let w := expHi ((c:ℚ)/1000)
  let r := 214/100*w
  roundHi 19 (upper 2 + 487872000^2 * (loops c w + loopTail r) +
    4*487872000 * (arcs c w + arcTail r) + 4*turnCost r)

def arcTerms (c : ℕ) : ℚ :=
  sumQ (fun i => (maxLookup c i:ℚ) * weight c ^ (i+1)) 56

theorem arcTerms_eq (c : ℕ) (hc : Scheduled c) : arcTerms c = arcs c (weight c) := by
  rw [arcTerms,sumQ_eq,arcs]
  exact sum_congr rfl fun _ hi => by rw [maxLookup_eq hc (mem_range.mp hi)]

def pressureAt (c : ℕ) (v : ℚ) : ℚ :=
  let r := 214/100*weight c
  upper 2 + 487872000^2 * (v + loopTail r) +
    4*487872000 * (arcTerms c + arcTail r) + 4*turnCost r

def low (c : ℕ) : ℚ := (totalFloor c:ℚ)/grid
def high (c : ℕ) : ℚ := (totalFloor c + 52*2^120:ℚ)/grid

theorem pressure_round (c : ℕ) (hc : Scheduled c) :
    let r := 214/100*weight c
    r < 1 ∧ arcTerms c + arcTail r + 4*turnCost r/1320 < 310741/1000000 ∧
    roundHi 19 (pressureAt c (low c)) = Paper.DepthNumbers.pressure ((c:ℚ)/1000) ∧
    roundHi 19 (pressureAt c (high c)) = Paper.DepthNumbers.pressure ((c:ℚ)/1000) := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end
end Paper.DepthProof.Precision
