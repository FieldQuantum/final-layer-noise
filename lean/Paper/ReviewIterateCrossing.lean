import Paper.ReviewIterateIntervals
import Paper.EmpiricalQEC

/-!
# Figure 4b–c. Rigorous crossings from the Exp8c measurements

Each saved mean equals an integer number of half-unit errors divided by
the number of circuits. For each noise model and lattice size, we use
all measurements to locate the first crossing, then bracket its log-log
interpolation by integer powers. In particular the decimal crossing
summary in the archive is unnecessary here. The counts are data.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Crossing
open Real Paper.Empirical.Fit Paper.Empirical.QEC

/-- The grid is expressed in units of 1 / 100000 for the scaled rate
`n * p`. True denotes simultaneous gate and measurement noise. -/
def grid : Bool → List ℕ
  | true => [0,4000,8000,12000,18000,25000,35000,50000,75000,110000]
  | false => [0,40000,70000,100000,130000,165000,210000,275000,375000]

/-- The first five fields encode the noisy-circuit traces. The last
three are proposed witnesses for an interval proof. -/
structure Trace where
  trials : ℕ
  earlier : List ℕ
  first : ℕ
  second : ℕ
  later : List ℕ
  tick : ℕ
  lower : ℕ
  upper : ℕ

def trace : Bool → Size → Trace
  | true, .l16 => ⟨2048, [1584, 1296, 1083, 886, 598], 446, 250, [134, 42, 5], 150, 26263, 26272⟩
  | true, .l20 => ⟨2048, [1526, 1331, 1033, 840, 619], 436, 288, [124, 34, 4], 154, 26297, 26307⟩
  | true, .l24 => ⟨2048, [1599, 1308, 1081, 824, 638], 427, 232, [113, 38, 6], 69, 25573, 25582⟩
  | true, .l28 => ⟨2048, [1582, 1263, 1071, 871], 603, 409, [300, 102, 29, 2], 1020, 24967, 24976⟩
  | true, .l32 => ⟨2048, [1581, 1300, 1078, 869], 591, 399, [284, 130, 33, 10], 955, 24452, 24461⟩
  | true, .l40 => ⟨1024, [739, 631, 511, 413, 340], 234, 118, [61, 22, 1], 199, 26689, 26699⟩
  | true, .l48 => ⟨1024, [750, 642, 508, 440, 308], 209, 109, [52, 8, 2], 31, 25255, 25265⟩
  | true, .l64 => ⟨512, [422, 324, 244, 183], 160, 99, [57, 24, 5, 0], 951, 24421, 24430⟩
  | false, .l16 => ⟨2048, [1507, 1024, 828, 638], 481, 355, [227, 133, 43], 541, 147450, 147485⟩
  | false, .l20 => ⟨2048, [1589, 1068, 875, 605], 496, 354, [246, 116, 46], 581, 148830, 148865⟩
  | false, .l24 => ⟨2048, [1548, 1158, 891, 635], 434, 335, [212, 101, 34], 228, 137087, 137120⟩
  | false, .l28 => ⟨2048, [1609, 1082, 822, 600], 442, 320, [241, 110, 56], 241, 137502, 137535⟩
  | false, .l32 => ⟨2048, [1561, 1121, 870, 639], 453, 372, [241, 133, 45], 523, 146833, 146868⟩
  | false, .l40 => ⟨2048, [1584, 1150, 806, 628], 518, 347, [236, 110, 51], 600, 149489, 149525⟩
  | false, .l48 => ⟨2048, [1517, 1067, 859, 675], 477, 374, [249, 125, 44], 641, 150923, 150959⟩
  | false, .l64 => ⟨1024, [757, 554, 411, 316], 235, 168, [110, 70, 20], 419, 143321, 143355⟩

def Trace.counts (t : Trace) := t.earlier ++ t.first :: t.second :: t.later

def Trace.left (t : Trace) (g : Bool) := (grid g)[t.earlier.length]?.getD 0

def Trace.right (t : Trace) (g : Bool) := (grid g)[t.earlier.length+1]?.getD 0

def sites (i : Size) := (table i).side^2

abbrev Located (g : Bool) (i : Size) (t : Trace) :=
  0 < sites i ∧ 0 < t.trials ∧ t.counts.length = (grid g).length ∧
  (∀ x ∈ t.earlier, 2*t.trials < 10*x) ∧ 2*t.trials < 10*t.first ∧
  0 < t.second ∧ 10*t.second < 2*t.trials ∧
  0 < t.left g ∧ t.left g < t.right g ∧
  t.earlier.length + 1 < (grid g).length

/-- The zero sample at the tail of one curve does not enter the log. -/
theorem locate (g : Bool) (i : Size) : Located g i (trace g i) := by
  cases g <;> cases i <;> decide +kernel

abbrev Powers (g : Bool) (t : Trace) :=
  let r := 1023-t.tick
  let s := t.tick
  0 < t.lower ∧ 0 < t.upper ∧ s < 1024 ∧
    (2*t.trials)^(r+1+s) ≤ (10*t.first)^(r+1) * (10*t.second)^s ∧
    (10*t.first)^r * (10*t.second)^(s+1) ≤ (2*t.trials)^(r+(s+1)) ∧
    t.lower^(r+1+s) ≤ (t.left g)^(r+1) * (t.right g)^s ∧
    (t.left g)^r * (t.right g)^(s+1) ≤ t.upper^(r+(s+1))

theorem powers (g : Bool) (i : Size) : Powers g (trace g i) := by
  cases g <;> cases i <;> decide +kernel

noncomputable section

def mean (t : Trace) (x : ℕ) : ℝ := x / (2 * (t.trials : ℝ))

def axis (i : Size) (x : ℕ) : ℝ := x / (100000 * (sites i : ℝ))

/-- Log-log interpolation of the unscaled rate and the mean TV bound. -/
def star (g : Bool) (i : Size) : ℝ :=
  let t := trace g i
  exp (interpolate (log (axis i (t.left g))) (log (axis i (t.right g)))
    (mean t t.first) (mean t t.second) (1/10))

private theorem fraction_eq (t : Trace) (hu : 0 < t.first) (hv : 0 < t.second)
    (hn : 0 < t.trials) :
    fraction (mean t t.first) (mean t t.second) (1/10) =
      fraction (↑(10 * t.first : ℕ)) (↑(10 * t.second : ℕ)) (↑(2 * t.trials : ℕ)) := by
  rw [← Figures.fraction_scale (a:=↑(10 * t.first : ℕ)) (b:=↑(10 * t.second : ℕ))
    (t:=↑(2 * t.trials : ℕ)) (c:=20 * t.trials)
    (by positivity) (by positivity) (by positivity) (by positivity)]
  push_cast
  unfold mean
  congr 1 <;> field_simp <;> ring

private theorem log_lower {a b x r s : ℕ} {z : ℝ}
    (ha : 0 < a) (hab : a < b) (hx : 0 < x) (hn : 0 < r+s)
    (hz : (s:ℝ)/(r+s : ℕ) ≤ z)
    (h : x^(r+s) ≤ a^r*b^s) :
    log x ≤ log a + (log b - log a) * z := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  have he := Real.log_le_log (pow_pos hx' (r+s))
    (show (x:ℝ)^(r+s) ≤ (a:ℝ)^r * (b:ℝ)^s by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at he
  have h' := (div_le_iff₀ (show (0:ℝ) < (r+s : ℕ) by exact_mod_cast hn)).mp hz
  have hd := sub_nonneg.mpr (log_lt_log ha' (by exact_mod_cast hab : (a:ℝ)<b)).le
  have hc := mul_le_mul_of_nonneg_left h' hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (r+s : ℕ) by exact_mod_cast hn)
  push_cast at he hc ⊢
  linarith only [hc,he]

private theorem log_upper {a b x r s : ℕ} {z : ℝ}
    (ha : 0 < a) (hab : a < b) (hn : 0 < r+s)
    (hz : z ≤ (s:ℝ)/(r+s : ℕ))
    (h : a^r*b^s ≤ x^(r+s)) :
    log a + (log b - log a) * z ≤ log x := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  have he := Real.log_le_log (mul_pos (pow_pos ha' r) (pow_pos hb' s))
    (show (a:ℝ)^r * (b:ℝ)^s ≤ (x:ℝ)^(r+s) by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at he
  have h' := (le_div_iff₀ (show (0:ℝ) < (r+s : ℕ) by exact_mod_cast hn)).mp hz
  have hd := sub_nonneg.mpr (log_lt_log ha' (by exact_mod_cast hab : (a:ℝ)<b)).le
  have hc := mul_le_mul_of_nonneg_left h' hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (r+s : ℕ) by exact_mod_cast hn)
  push_cast at he hc ⊢
  linarith only [hc,he]

theorem enclosure (g : Bool) (i : Size) :
    axis i (trace g i).lower ≤ star g i ∧ star g i ≤ axis i (trace g i).upper := by
  unfold star
  generalize ht : trace g i = t
  have h₁ := locate g i
  have h₂ := powers g i
  rw [ht] at h₁ h₂
  obtain ⟨hn,hm,_,_,hfu,hv,hvt,ha,hab,_⟩ := h₁
  obtain ⟨hlo,hhi,_,h₀,h₁,h₂,h₃⟩ := h₂
  have hu : 0 < t.first := by omega
  have hvu : 10*t.second < 10*t.first := hvt.trans hfu
  have hlow := Figures.fraction_lower (by omega) hvu (by omega) (by omega) h₀
  have hhigh := Figures.fraction_upper (by omega) hvu (by omega) (by omega) h₁
  have hl := log_lower ha hab hlo (by omega) hlow h₂
  have hh := log_upper ha hab (by omega) hhigh h₃
  have hb := ha.trans hab
  dsimp only [axis,interpolate]
  rw [fraction_eq t hu hv hm,← Real.log_le_log_iff (by positivity) (exp_pos _),
    ← Real.log_le_log_iff (exp_pos _) (by positivity),
    log_exp, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  constructor <;> linarith only [hl,hh]

/-- The log-linear segment between the selected measurements actually
takes value one tenth at the reported rate. -/
theorem interpolates (g : Bool) (i : Size) :
    let t := trace g i
    let x := axis i (t.left g)
    let y := axis i (t.right g)
    let a := mean t t.first
    let b := mean t t.second
    star g i ∈ Set.Icc x y ∧
      exp (log a + (log b - log a) *
        ((log (star g i) - log x) / (log y - log x))) = 1/10 := by
  unfold star
  generalize ht : trace g i = t
  have h := locate g i
  rw [ht] at h
  obtain ⟨hn,hm,_,_,hfu,hv,hvt,ha,hab,_⟩ := h
  have hb := ha.trans hab
  have ha' : 0 < axis i (t.left g) := by unfold axis; positivity
  have hb' : 0 < axis i (t.right g) := by unfold axis; positivity
  have hx : axis i (t.left g) < axis i (t.right g) :=
    div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)
  have hu' : (1:ℝ)/10 < mean t t.first := by
    unfold mean
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    rw [one_mul,mul_comm _ (10:ℝ)]
    exact_mod_cast hfu
  have hv' : mean t t.second < (1:ℝ)/10 := by
    unfold mean
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [one_mul,mul_comm _ (10:ℝ)]
    exact_mod_cast hvt
  obtain ⟨⟨hl,hu⟩,he⟩ := interpolate_spec (log_lt_log ha' hx) (hv'.trans hu')
    (show 0 < mean t t.second by unfold mean; positivity) hv'.le hu'.le
  dsimp only
  rw [log_exp]
  refine ⟨⟨?_,?_⟩,he⟩
  · exact (Real.log_le_log_iff ha' (exp_pos _)).mp (by rw [log_exp]; exact hl)
  · exact (Real.log_le_log_iff (exp_pos _) hb').mp (by rw [log_exp]; exact hu)

end
end Paper.ReviewIterate.Crossing
