import Paper.EmpiricalScores

/-!
# Four-cycle exclusion in arXiv SM 2784–2787

The three entries in a row are the ideal self scores for one Sycamore instance.
They come from the ideal_self field in empirical/patch_reference.json, key
devices/67/records/4, circuit indices 0 through 19 in order, in units of 10⁻¹⁶.
The arithmetic concerns these supplied decimals. The underlying state-vector
calculation and the experimental records are separate inputs.
-/
set_option autoImplicit false
namespace Paper.NewHardware
open Finset Paper.Empirical Paper.ObservableMean
noncomputable section

def scale : ℕ := 10^16

def fourCycles : List (ℕ × ℕ × ℕ) := [
  (10264188822832905, 13109535780073829, 14600115518941883),
  (10495599901135440, 16632110157594133, 21032318196819224),
  (14242208929874267, 26727968188805233, 19532076915158698),
  (11041316556336107, 16900827767327318, 17297219229712000),
  (11762236995497220, 12031974020281258, 15509728882173515),
  (11860244468471600, 14061003044478242, 14182902783450775),
  (19386392325180420, 19352152512002383, 22564117177027520),
  (12440919029465856, 16041133439557096, 17038559687402413),
  (12007512403171088, 12558164583548637, 19310393948381748),
  (14720890782044060, 10166813451435912, 17315405714173150),
  (11637677599135552, 18390001435198200, 22095760239516850),
  (14700379603797327, 14972336751789732, 13962778834304660),
  (12731747860762090, 13986450866126208, 21339288214632240),
  (12760200006233720, 15057503572980084, 22459841056859378),
  (11751967137294380, 23615314374008730, 12265624787004406),
  (10951225938109630, 12601660425180174, 16737809440869870),
  (10903289031732615, 12066384196727250, 18773653182551210),
  (10016470695322361, 13259544994338888, 23753406791573477),
  (11313712988021725, 13727847291245423, 12901656357149558),
  (13202060096356810, 11780729678095740, 12803682726599175)]

def units (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

def productScore (t : ℕ × ℕ × ℕ) : ℝ :=
  (t.1 / (scale : ℝ)) * (t.2.1 / (scale : ℝ)) * (t.2.2 / (scale : ℝ))

/-- With independent patch batches, the three factors are the collision
self scores, regardless of patch dimensions and positive sample counts. -/
theorem self_product {Ω : Fin 3 → Type} [∀ i, Fintype (Ω i)]
    (n m : Fin 3 → ℕ) (p : ∀ i, Ω i → ℝ)
    (hp : ∀ i, ∑ x, p i x = 1) (hm : ∀ i, 0 < m i)
    (t : ℕ × ℕ × ℕ)
    (record : ∀ i, (2 : ℝ)^(n i) * (∑ x, p i x ^ 2) - 1 =
      ((![t.1, t.2.1, t.2.2] i : ℕ) : ℝ) / scale) :
    mean (fun xs : ∀ i, Fin (m i) → Ω i => ∏ i, iid (p i) (xs i))
      (fun xs => ∏ i, xeb (n i) (p i) (xs i)) = productScore t := by
  rw [patch_xeb_iid n m p p hp hm]
  simp_rw [← pow_two, record]
  rw [Fin.prod_univ_three]
  rfl

theorem product_units (xs : List (ℕ × ℕ × ℕ)) :
    (xs.map productScore).sum = ((xs.map units).sum : ℝ) / (scale : ℝ)^3 := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, units, productScore, Nat.cast_mul]
    ring

theorem four_cycles_count :
    fourCycles.length = 20 ∧ (fourCycles.map units).sum = 69479400832241747321353165804563103915052055684635 := by
  decide +kernel

def fourCycleMean : ℝ := (fourCycles.map productScore).sum / fourCycles.length

/-- The mean of the twenty patch products differs from 3.47 by less
than half a unit in the last printed place. Its gap above unity exceeds two. -/
theorem four_cycle_exclusion :
    |fourCycleMean - 3.47| < 0.005 ∧ 2 < fourCycleMean - 1 := by
  rw [fourCycleMean, product_units, four_cycles_count.1, four_cycles_count.2]
  norm_num [scale, abs_lt]

end
end Paper.NewHardware
