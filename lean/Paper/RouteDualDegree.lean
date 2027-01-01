import Paper.RouteDualFaces

/-!
# SM 1364–1366. Degrees as sums of the actual crossing indicators

Each selected primal edge contributes a separate dual edge, so distinct
edges with the same pair of incident faces are counted with multiplicity.
Merging triangular faces gives the four-side expression on an elementary
square. A single triangle sees its two sides and no cut on its diagonal.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset Edge} {e : Edge} {p x y : Point}

private theorem degree_sum_inc {F : Type} [DecidableEq F] (D : Edge → F × F)
    (h : ∀ e ∈ C, (D e).1 ≠ (D e).2) (q : F) :
    degree D C q = ∑ e ∈ C, if Inc D e q then 1 else 0 := by
  refine sum_congr rfl fun e he => ?_
  by_cases h₁ : (D e).1 = q
  · have h₂ : (D e).2 ≠ q := fun h₂ => h e he (h₁.trans h₂.symm)
    simp [Inc,h₁,h₂]
  · simp [Inc,h₁]

theorem degree_inc (hv : V ⊆ grid n) (hC : C ⊆ cut n V) (q : Face) :
    degree (ends n V) C q = ∑ e ∈ C, if Inc (ends n V) e q then 1 else 0 := by
  refine degree_sum_inc _ (fun e he => ?_) _
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv (hC he)
  exact ends_distinct hx hy hn hs V

theorem flat_degree_inc (hv : V ⊆ grid n) (hC : C ⊆ cut n V) (q : Option Point) :
    degree (flat n) C q = ∑ e ∈ C, if Inc (flat n) e q then 1 else 0 := by
  refine degree_sum_inc _ (fun e he => ?_) _
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv (hC he)
  exact flat_distinct hx hy hn hs

private def along (e : Edge) (x y : Point) : ℕ :=
  if e = (x,y) ∨ e = (y,x) then 1 else 0

private theorem along_sum (hC : C ⊆ cut n V) (x y : Point) :
    ∑ e ∈ C, along e x y = weight C x y := by
  have hn {a b : Point} (h : (a,b) ∈ C) : (b,a) ∉ C := fun h' =>
    (mem_sdiff.mp (mem_cut.mp (hC h)).2.1).2 (mem_cut.mp (hC h')).1
  by_cases h : (x,y) ∈ C
  · rw [sum_eq_single_of_mem (x,y) h]
    · simp [along,weight,h]
    · intro e he hne
      unfold along
      apply if_neg
      rintro (he'|he')
      · exact hne he'
      · exact hn h (he' ▸ he)
  by_cases h' : (y,x) ∈ C
  · rw [sum_eq_single_of_mem (y,x) h']
    · simp [along,weight,h']
    · intro e he hne
      unfold along
      apply if_neg
      rintro (he'|he')
      · exact h (he' ▸ he)
      · exact hne he'
  rw [weight,if_neg (not_or.mpr ⟨h,h'⟩)]
  refine sum_eq_zero fun _ he => ?_
  unfold along
  apply if_neg
  rintro (he'|he')
  · exact h (he' ▸ he)
  · exact h' (he' ▸ he)

private theorem side_cases (hs : side e.1 e.2) (hn : e.1 ≠ e.2) {i j : ℕ}
    (he : corner (i,j) e.1 ∧ corner (i,j) e.2) :
    e = ((i,j),(i+1,j)) ∨ e = ((i+1,j),(i,j)) ∨
    e = ((i+1,j),(i+1,j+1)) ∨ e = ((i+1,j+1),(i+1,j)) ∨
    e = ((i+1,j+1),(i,j+1)) ∨ e = ((i,j+1),(i+1,j+1)) ∨
    e = ((i,j+1),(i,j)) ∨ e = ((i,j),(i,j+1)) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := e
  simp only [side,touch,corner,ne_eq,Prod.ext_iff] at hs hn he
  rcases hs.2 with h|h
  · subst c
    have h₁ : a = i ∨ a = i+1 := by omega
    have h₂ : (b = j ∧ d = j+1) ∨ (b = j+1 ∧ d = j) := by omega
    rcases h₁ with rfl|rfl <;> rcases h₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · subst d
    have h₁ : b = j ∨ b = j+1 := by omega
    have h₂ : (a = i ∧ c = i+1) ∨ (a = i+1 ∧ c = i) := by omega
    rcases h₁ with rfl|rfl <;> rcases h₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

private theorem face_weights (hs : side e.1 e.2) (hn : e.1 ≠ e.2) (i j : ℕ) :
    (if corner (i,j) e.1 ∧ corner (i,j) e.2 then 1 else 0) =
      along e (i,j) (i+1,j) + along e (i+1,j) (i+1,j+1) +
      along e (i+1,j+1) (i,j+1) + along e (i,j+1) (i,j) := by
  split
  · next he =>
      rcases side_cases hs hn he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [along]
  · next he =>
      have hz {a b : Point} (ha : corner (i,j) a) (hb : corner (i,j) b) : along e a b = 0 := by
        apply if_neg
        rintro (rfl|rfl)
        · exact he ⟨ha,hb⟩
        · exact he ⟨hb,ha⟩
      have ha : corner (i,j) (i,j) := by simp [corner]
      have hb : corner (i,j) (i+1,j) := by simp [corner]
      have hc : corner (i,j) (i+1,j+1) := by simp [corner]
      have hd : corner (i,j) (i,j+1) := by simp [corner]
      simp only [hz ha hb,hz hb hc,hz hc hd,hz hd ha,zero_add]

theorem square_degree (hv : V ⊆ grid n) (hC : C ⊆ cut n V) (i j : ℕ)
    (hi : i+1 < n) (hj : j+1 < n) :
    degree (flat n) C (some (i,j)) =
      weight C (i,j) (i+1,j) + weight C (i+1,j) (i+1,j+1) +
      weight C (i+1,j+1) (i,j+1) + weight C (i,j+1) (i,j) := by
  have hc : cell n (i,j) := ⟨hi,hj⟩
  rw [flat_degree_inc hv hC]
  simp_rw [← along_sum hC]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv (hC he)
  simp only [flat_inc hx hy hn hs,hc,true_and]
  exact face_weights hs hn i j

theorem undivided_degree (hv : V ⊆ grid n) (hC : C ⊆ cut n V) (hd : ¬divided V p) :
    degree (ends n V) C (some (p,none)) = degree (flat n) C (some p) := by
  rw [degree_inc hv hC,flat_degree_inc hv hC]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv (hC he)
  simp only [cut_inc hv (hC he),flat_inc hx hy hn hs,if_neg hd,and_true]

theorem triangle_inc (hv : V ⊆ grid n) (he : e ∈ cut n V) (hd : diagonal V x y) :
    Inc (ends n V) e (some (base x y,some (elbow x y))) ↔
      e = (x,elbow x y) ∨ e = (y,elbow x y) := by
  rw [cut_inc hv he,if_pos (diagonal_divides hd),Option.some.injEq]
  constructor
  · rintro ⟨⟨_,ha,_⟩,hb⟩
    rcases (inside_corners hd ha).mp (mem_cut.mp he).1 with h|h
    · exact .inl (Prod.ext h hb)
    · exact .inr (Prod.ext h hb)
  · have hz := (corners hd (elbow x y)).mpr (.inr (.inr (.inl rfl)))
    rintro (rfl|rfl)
    · exact ⟨⟨diagonal_cell hv hd,(corners hd x).mpr (.inl rfl),hz⟩,rfl⟩
    · exact ⟨⟨diagonal_cell hv hd,(corners hd y).mpr (.inr (.inl rfl)),hz⟩,rfl⟩

theorem triangle_degree (hv : V ⊆ grid n) (hC : C ⊆ cut n V) (hd : diagonal V x y) :
    degree (ends n V) C (some (base x y,some (elbow x y))) =
      weight C x (elbow x y) + weight C (elbow x y) y := by
  rw [degree_inc hv hC,← along_sum hC,← along_sum hC,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hz (a : Point) : e ≠ (elbow x y,a) := by
    rintro rfl
    exact hd.2.2.2.1 (mem_cut.mp (hC he)).1
  simp only [triangle_inc hv (hC he) hd,along,hz,or_false,false_or]
  by_cases h : e = (x,elbow x y)
  · have hn : e ≠ (y,elbow x y) := fun h' =>
      (diagonal_ne hd).1 (congrArg (fun k : Edge => k.1.1) (h.symm.trans h'))
    simp [h,if_neg hn,(diagonal_ne hd).1,show x ≠ y from
      fun h' => (diagonal_ne hd).1 (congrArg Prod.fst h')]
  · simp [h]

end
end Paper.RouteDual
