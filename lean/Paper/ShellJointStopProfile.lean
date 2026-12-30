import Paper.DepthGeometryRecord
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A discrete primitive for the stopping argument in SM S11

The scaled variable is y = t/x². For a fixed slope q = x²/(2(ℓ−3)²)
the quantity log y + q y integrates dk/t. Adding a clipped copy at each
change of row gives the sharp lower bound on the increment even when one
step crosses several rows.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real Paper.DepthGeometry Paper.DepthNumbers
noncomputable section

def base (q y : ℝ) : ℝ := log y + q*y

theorem base_mono {q z y : ℝ} (hq : 0 ≤ q) (hz : 0 < z) (hy : z ≤ y) :
    base q z ≤ base q y :=
  add_le_add (log_le_log hz hy) (mul_le_mul_of_nonneg_left hy hq)

/-- A descending piecewise constant price together with its primitive.
The first price applies up to the first endpoint. -/
structure Profile where
  price : ℝ → ℝ
  primitive : ℝ → ℝ → ℝ
  first : ℝ
  endpoint : ℝ
  initial : ∀ y < endpoint, price y = first
  increment : ∀ {q z y}, 0 ≤ q → 0 < z → z ≤ y →
    price y * (base q y - base q z) ≤ primitive q y - primitive q z

def Profile.last (p : ℝ) : Profile where
  price _ := p
  primitive q y := p * base q y
  first := p
  endpoint := 487872000
  initial _ _ := rfl
  increment := by intros; rw [mul_sub]

/-- Prepend a more expensive interval and clip the difference in prices
at the new endpoint. -/
def Profile.prepend (T : Profile) (a p : ℝ) (ha : 0 < a)
    (hau : a ≤ T.endpoint) (hp : T.first ≤ p) : Profile where
  price y := if y < a then p else T.price y
  primitive q y := (p - T.first) * base q (min y a) + T.primitive q y
  first := p
  endpoint := a
  initial _ h := if_pos h
  increment := by
    intro q z y hq hz hzy
    have hi := T.increment hq hz hzy
    by_cases hy : y < a
    · rw [if_pos hy,min_eq_left hy.le,min_eq_left (hzy.trans hy.le)]
      rw [T.initial y (hy.trans_le hau)] at hi
      linarith only [hi]
    rw [if_neg hy]
    have he := base_mono hq (lt_min hz ha) (min_le_min_right a hzy)
    linarith only [hi,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp)]

/-- The last three prices pay once for population increases. The earlier
seven prices pay twice to include corner incidences. -/
def band10 := Profile.last (100/420)

def band9 := band10.prepend 100000000 (100/364) (by norm_num)
  (show (100000000:ℝ) ≤ 487872000 by norm_num) (show (100:ℝ)/420 ≤ 100/364 by norm_num)

def band8 := band9.prepend 20000000 (100/315) (by norm_num)
  (show (20000000:ℝ) ≤ 100000000 by norm_num) (show (100:ℝ)/364 ≤ 100/315 by norm_num)

def band7 := band8.prepend 4000000 (200/256) (by norm_num)
  (show (4000000:ℝ) ≤ 20000000 by norm_num) (show (100:ℝ)/315 ≤ 200/256 by norm_num)

def band6 := band7.prepend 1000000 (200/210) (by norm_num)
  (show (1000000:ℝ) ≤ 4000000 by norm_num) (show (200:ℝ)/256 ≤ 200/210 by norm_num)

def band5 := band6.prepend 250000 (200/170) (by norm_num)
  (show (250000:ℝ) ≤ 1000000 by norm_num) (show (200:ℝ)/210 ≤ 200/170 by norm_num)

def band4 := band5.prepend 100000 (200/129) (by norm_num)
  (show (100000:ℝ) ≤ 250000 by norm_num) (show (200:ℝ)/170 ≤ 200/129 by norm_num)

def band3 := band4.prepend 50000 (200/86) (by norm_num)
  (show (50000:ℝ) ≤ 100000 by norm_num) (show (200:ℝ)/129 ≤ 200/86 by norm_num)

def band2 := band3.prepend 30000 (200/49) (by norm_num)
  (show (30000:ℝ) ≤ 50000 by norm_num) (show (200:ℝ)/86 ≤ 200/49 by norm_num)

def band1 := band2.prepend 18000 (200/32) (by norm_num)
  (show (18000:ℝ) ≤ 30000 by norm_num) (show (200:ℝ)/49 ≤ 200/32 by norm_num)

def weight (y : ℝ) := band1.price y

def potential (q y : ℝ) := band1.primitive q y

theorem potential_step {q z y : ℝ} (hq : 0 ≤ q) (hz : 0 < z) (hy : z ≤ y) :
    weight y * (base q y - base q z) ≤ potential q y - potential q z :=
  band1.increment hq hz hy

theorem price_pos (y : ℝ) : 0 < ((table (bandAt y)).p:ℝ) := by
  cases bandAt y <;> norm_num [table]

theorem price_high {y : ℝ} (hy : 4000000 ≤ y) : (3:ℝ) ≤ (table (bandAt y)).p := by
  unfold bandAt
  split_ifs <;> first | linarith | norm_num [table]

theorem weight_price (y : ℝ) :
    weight y * ((table (bandAt y)).p : ℝ) = (if y < 4000000 then 2 else 1) := by
  simp only [weight,band1,band2,band3,band4,band5,band6,band7,band8,band9,band10,
    Profile.prepend,Profile.last,bandAt]
  split_ifs <;> norm_num [table] <;> linarith

theorem weight_nonneg (y : ℝ) : 0 ≤ weight y := by
  have hp := price_pos y
  apply nonneg_of_mul_nonneg_left _ hp
  rw [weight_price]
  split <;> norm_num

end
end Paper.ShellJoint.Stopping
