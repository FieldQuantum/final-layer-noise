import Paper.ShellCutCausal

/-!
# Conditional disintegration for arbitrary terminal cuts

This generalizes the measure and unitary arguments of
`Paper.CircuitDisintegration` to an arbitrary circuit ordering and a cut
satisfying the four causal properties proved in `Paper.ShellCutCausal`.
The kernel samples common exterior gates followed by a Born-weighted
exterior outcome. Its normalized state can be entangled across boxes.
-/

set_option autoImplicit false

namespace Paper.ShellCut

open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.LightCone Paper.CoarseGrid Paper.LocalGeometry
open Paper.CircuitDisintegration Paper.CycleCircuit
open scoped Kronecker ComplexConjugate Classical

noncomputable section

variable {σ : ℕ → Fin 4}

/-- Helper: index-based partition commutation on ANY strictly increasing sublist `ks` of `Fin edges.length`. -/
private lemma finSublist_commute_partition {V : Type} [DecidableEq V]
    (edges : List (V × V)) (U : Fin edges.length → Gate EdgeSpace)
    (P : Fin edges.length → Bool)
    (ks : List (Fin edges.length)) (hord : ks.Pairwise (· < ·))
    (hclosed : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ < k₂ → P k₁ = true → P k₂ = false →
      (edges.get k₁).1 ≠ (edges.get k₂).1 ∧ (edges.get k₁).1 ≠ (edges.get k₂).2 ∧
      (edges.get k₁).2 ≠ (edges.get k₂).1 ∧ (edges.get k₁).2 ≠ (edges.get k₂).2)
    (φ : State V) :
    applyGateList (ks.map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ =
      applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))
        (applyGateList ((ks.filter fun k => !P k).map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ) := by
  induction ks generalizing φ with
  | nil => rfl
  | cons k ks ih =>
    rw [List.pairwise_cons] at hord
    rcases hord with ⟨hlt, htail⟩
    have hclosed_tail : ∀ k₁ ∈ ks, ∀ k₂ ∈ ks, k₁ < k₂ → P k₁ = true → P k₂ = false →
        (edges.get k₁).1 ≠ (edges.get k₂).1 ∧ (edges.get k₁).1 ≠ (edges.get k₂).2 ∧
        (edges.get k₁).2 ≠ (edges.get k₂).1 ∧ (edges.get k₁).2 ≠ (edges.get k₂).2 :=
      fun k₁ h1 k₂ h2 => hclosed k₁ (List.mem_cons_of_mem k h1) k₂ (List.mem_cons_of_mem k h2)
    have hcomm_one : ∀ (js : List (Fin edges.length)) (χ : State V),
        (∀ j ∈ js, (edges.get k).1 ≠ (edges.get j).1 ∧ (edges.get k).1 ≠ (edges.get j).2 ∧
          (edges.get k).2 ≠ (edges.get j).1 ∧ (edges.get k).2 ≠ (edges.get j).2) →
        applyGateList (js.map fun j => ((edges.get j).1, (edges.get j).2, U j))
          (applyGate (edges.get k) (U k) χ) =
        applyGate (edges.get k) (U k)
          (applyGateList (js.map fun j => ((edges.get j).1, (edges.get j).2, U j)) χ) := by
      intro js
      induction js with
      | nil => intro _ _; rfl
      | cons j js' ihj =>
        intro χ hdisj
        have hd := hdisj j List.mem_cons_self
        change applyGateList (js'.map _) (applyGate (edges.get j) (U j) (applyGate (edges.get k) (U k) χ)) =
          applyGate (edges.get k) (U k) (applyGateList (js'.map _) (applyGate (edges.get j) (U j) χ))
        rw [applyGate_comm hd.1.symm hd.2.2.1.symm hd.2.1.symm hd.2.2.2.symm]
        exact ihj _ (fun j' hj' => hdisj j' (List.mem_cons_of_mem j hj'))
    cases hp : P k
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact ih htail hclosed_tail (applyGate (edges.get k) (U k) φ)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      change applyGateList (ks.map fun k => ((edges.get k).1, (edges.get k).2, U k))
          (applyGate (edges.get k) (U k) φ) =
        applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))
          (applyGate (edges.get k) (U k)
            (applyGateList ((ks.filter fun k => !P k).map fun k => ((edges.get k).1, (edges.get k).2, U k)) φ))
      rw [ih htail hclosed_tail (applyGate (edges.get k) (U k) φ)]
      refine congrArg (applyGateList ((ks.filter fun k => P k).map fun k => ((edges.get k).1, (edges.get k).2, U k))) ?_
      refine hcomm_one _ φ fun j hj => ?_
      have ⟨hmem, hpf⟩ := List.mem_filter.mp hj
      have hpf' : P j = false := by simpa using hpf
      exact hclosed k List.mem_cons_self j (List.mem_cons_of_mem k hmem) (hlt j hmem) hp hpf'

/-- Helper: `|⟨φ | Z_T | φ⟩.re| ≤ 1` for every unit state `φ`. -/
private lemma innerState_applyZ_abs_le_one {V : Type} [DecidableEq V] [Fintype V]
    (φ : State V) (hφ : normSqState φ = 1) (T : Finset V) :
    |(innerState φ (applyZ T φ)).re| ≤ 1 := by
  rw [← walsh_bornProb_eq_expectZ]
  unfold walsh
  calc |∑ x, bornProb φ x * character x T|
      ≤ ∑ x, |bornProb φ x * character x T| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, bornProb φ x := sum_congr rfl fun x _ => by
        have hc : |character x T| = 1 := by
          unfold character; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun v _ => by cases x v <;> simp [signBit]
        rw [abs_mul, abs_of_nonneg (bornProb_nonneg _ _), hc, mul_one]
    _ = 1 := bornProb_sum _ hφ

/-- Helper: measurability of a single matrix entry `(U k).val a b`. -/
private lemma measurable_gateEntry {ι : Type} [Fintype ι] (k : ι) (a b : EdgeSpace) :
    Measurable (fun U : ι → Gate EdgeSpace => (U k).val a b) := by
  have hc : Continuous (fun U : ι → Gate EdgeSpace => (U k).val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp
      (continuous_subtype_val.comp (continuous_apply k)))
  exact hc.measurable

/-- Helper: applying a filtered sublist of `edges σ L d` using a gate tuple on `S`. -/
private def applySub (L d : ℕ) (S : Finset (Fin (edges σ L d).length))
    (U_S : ↥S → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
  applyGateList (((List.finRange (edges σ L d).length).filter fun k => k ∈ S).attach.map fun k =>
    let e := (edges σ L d).get k.1
    (e.1, e.2, U_S ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ

private lemma applySub_restrict (L d : ℕ) (S : Finset (Fin (edges σ L d).length))
    (U : Fin (edges σ L d).length → Gate EdgeSpace) (ψ : State (Site L)) :
    applySub L d S (fun k => U k.1) ψ =
    applyGateList (((List.finRange (edges σ L d).length).filter fun k => k ∈ S).map fun k =>
      ((edges σ L d).get k |>.1, (edges σ L d).get k |>.2, U k)) ψ := by
  unfold applySub
  refine congrArg (fun l => applyGateList l ψ) ?_
  refine List.ext_getElem (by simp only [List.length_map, List.length_attach]) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_attach]

private lemma applySub_normSq (L d : ℕ) (S : Finset (Fin (edges σ L d).length))
    (U_S : ↥S → Gate EdgeSpace) (ψ : State (Site L)) (hψ : normSqState ψ = 1) :
    normSqState (applySub L d S U_S ψ) = 1 := by
  unfold applySub
  rw [applyGateList_normSq _ _ ψ, hψ]
  intro g hg
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
  rcases hg with ⟨k, _, rfl⟩
  exact (edges_proper (List.get_mem _ k)).1

private lemma continuous_applySub (L d : ℕ) (S : Finset (Fin (edges σ L d).length))
    (ψ : State (Site L)) (x : Config (Site L)) :
    Continuous (fun U_S : ↥S → Gate EdgeSpace => applySub L d S U_S ψ x) := by
  suffices ∀ (ks : List ↥S) (x : Config (Site L)),
      Continuous (fun U_S : ↥S → Gate EdgeSpace =>
        applyGateList (ks.map fun k => ((edges σ L d).get k.1 |>.1,
          (edges σ L d).get k.1 |>.2, U_S k)) ψ x) by
    have h := this (((List.finRange (edges σ L d).length).filter fun k => k ∈ S).attach.map
      fun k => ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩) x
    simpa only [applySub, List.map_map, Function.comp_def] using h
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro x; simpa [applyGateList] using continuous_const
  | append_singleton ks k ih =>
    intro x
    have hfold : ∀ U_S : ↥S → Gate EdgeSpace,
        applyGateList ((ks ++ [k]).map fun j => ((edges σ L d).get j.1 |>.1,
          (edges σ L d).get j.1 |>.2, U_S j)) ψ x =
        applyGate ((edges σ L d).get k.1) (U_S k)
          (applyGateList (ks.map fun j => ((edges σ L d).get j.1 |>.1,
            (edges σ L d).get j.1 |>.2, U_S j)) ψ) x := fun U_S => by
      simp [applyGateList, List.map_append, List.foldl_append]
    simp_rw [hfold]
    exact continuous_applyGate _ (continuous_apply k) ih x

private lemma measurable_applySub_comp {Ω : Type} [MeasurableSpace Ω] (L d : ℕ)
    (S : Finset (Fin (edges σ L d).length))
    (U_f : Ω → ↥S → Gate EdgeSpace) (hU : Measurable U_f)
    (ψ_f : Ω → State (Site L)) (hψ : ∀ x, Measurable (fun ω => ψ_f ω x))
    (x : Config (Site L)) :
    Measurable (fun ω => applySub L d S (U_f ω) (ψ_f ω) x) := by
  suffices ∀ (ks : List ↥S) (x : Config (Site L)),
      Measurable (fun ω =>
        applyGateList (ks.map fun k => ((edges σ L d).get k.1 |>.1,
          (edges σ L d).get k.1 |>.2, U_f ω k)) (ψ_f ω) x) by
    have h := this (((List.finRange (edges σ L d).length).filter fun k => k ∈ S).attach.map
      fun k => ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩) x
    simpa only [applySub, List.map_map, Function.comp_def] using h
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro x; exact hψ x
  | append_singleton ks k ih =>
    intro x
    have hfold : ∀ ω,
        applyGateList ((ks ++ [k]).map fun j => ((edges σ L d).get j.1 |>.1,
          (edges σ L d).get j.1 |>.2, U_f ω j)) (ψ_f ω) x =
        applyGate ((edges σ L d).get k.1) (U_f ω k)
          (applyGateList (ks.map fun j => ((edges σ L d).get j.1 |>.1,
            (edges σ L d).get j.1 |>.2, U_f ω j)) (ψ_f ω)) x := fun ω => by
      simp [applyGateList, List.map_append, List.foldl_append]
    simp_rw [hfold]
    unfold applyGate
    refine Finset.measurable_sum _ fun a _ => ?_
    exact ((measurable_gateEntry k _ a).comp hU).mul (ih _)

private lemma abs_sum_expectZ_char_le {L : ℕ} {A_kept : Finset (Site L)}
    (keep : Finset {x : Site L // x ∈ A_kept} → Prop) [DecidablePred keep]
    (φ : State (Site L)) (hφ : normSqState φ = 1) (z_in : {x : Site L // x ∈ A_kept} → Bool) :
    |∑ S ∈ univ.filter keep,
      (innerState φ (applyZ (S.image Subtype.val) φ)).re * character z_in S| ≤
    (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by
  calc |∑ S ∈ univ.filter keep, _|
      ≤ ∑ S ∈ univ.filter keep,
          |(innerState φ (applyZ (S.image Subtype.val) φ)).re * character z_in S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ univ.filter keep, (1 : ℝ) := sum_le_sum fun S _ => by
        rw [abs_mul]
        have hch : |character z_in S| = 1 := by
          unfold character; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun v _ => by cases z_in v <;> simp [signBit]
        rw [hch, mul_one]
        exact innerState_applyZ_abs_le_one φ hφ (S.image Subtype.val)
    _ ≤ (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        have hle := card_le_univ (univ.filter keep)
        rw [Fintype.card_finset] at hle; exact_mod_cast hle

private lemma integral_unifBool_le_const {I : Type} [DecidableEq I] [Fintype I]
    {f : (I → Bool) → ℝ} {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    |∫ z, f z ∂unifBool I| ≤ C := by
  rw [integral_unifBool, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (2 : ℝ) ^ Fintype.card I) * |∑ z, f z|
      ≤ (1 / (2 : ℝ) ^ Fintype.card I) * ∑ z, |f z| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ Fintype.card I) * ∑ _z : I → Bool, C :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hf z) (by positivity)
    _ = C := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
        have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
        field_simp [hpos]

private lemma boolToQubit_eq_iff (b₁ b₂ : Bool) : boolToQubit b₁ = boolToQubit b₂ ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> decide

private lemma innerState_applyZ_smul_real {V : Type} [DecidableEq V] [Fintype V]
    (c : ℝ) (φ : State V) (S : Finset V) :
    (innerState (fun x => (c : ℂ) * φ x) (applyZ S (fun x => (c : ℂ) * φ x))).re =
    (c * c) * (innerState φ (applyZ S φ)).re := by
  unfold innerState applyZ
  simp only [Complex.re_sum, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro x _
  set s : ℂ := ((∏ v ∈ S, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ)
  have hre : (starRingEnd ℂ) (φ x) * (c : ℂ) * (s * ((c : ℂ) * φ x)) =
      ((c * c : ℝ) : ℂ) * ((starRingEnd ℂ) (φ x) * (s * φ x)) := by push_cast; ring
  rw [hre, Complex.re_ofReal_mul]

private lemma measurable_innerState_applyZ_applySub {Ω : Type} [MeasurableSpace Ω] (L d : ℕ)
    (S : Finset (Fin (edges σ L d).length)) (T : Finset (Site L))
    (U_f : Ω → ↥S → Gate EdgeSpace) (hU : Measurable U_f)
    (ψ_f : Ω → State (Site L)) (hψ : ∀ x, Measurable (fun ω => ψ_f ω x)) :
    Measurable (fun ω => (innerState (applySub L d S (U_f ω) (ψ_f ω))
      (applyZ T (applySub L d S (U_f ω) (ψ_f ω)))).re) := by
  have hst : ∀ x, Measurable (fun ω => applySub L d S (U_f ω) (ψ_f ω) x) :=
    measurable_applySub_comp L d S U_f hU ψ_f hψ
  unfold innerState applyZ
  exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
    (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))

private def tdKAll {L d : ℕ} (M_sites : Finset (Site L)) (cfg : Cut σ L d) :
    Finset (Fin (edges σ L d).length) :=
  univ.filter fun k => reaches σ L d ((cfg.allowed ∩ M_sites) ∪ (M_sites \ cfg.region)) k

private def tdGTerm {L d : ℕ} (M_sites : Finset (Site L)) (cfg : Cut σ L d) :
    Finset (Fin (edges σ L d).length) :=
  (cfg.retained).filter fun k => reaches σ L d (cfg.allowed ∩ M_sites) k

private def tdKExt {L d : ℕ} (M_sites : Finset (Site L)) (cfg : Cut σ L d) :
    Finset (Fin (edges σ L d).length) :=
  tdKAll (d := d) M_sites cfg \ tdGTerm (d := d) M_sites cfg

private def tdPhiExt {L d : ℕ} (M_sites : Finset (Site L)) (cfg : Cut σ L d)
    (U_ext : ↥(tdKExt (d := d) M_sites cfg) → Gate EdgeSpace) : State (Site L) :=
  applySub L d (tdKExt (d := d) M_sites cfg) U_ext (ketZero (Site L))

private def tdPExt {L d : ℕ} (M_sites : Finset (Site L)) (cfg : Cut σ L d)
    (U_ext : ↥(tdKExt (d := d) M_sites cfg) → Gate EdgeSpace)
    (z_ext : {x : Site L // x ∈ M_sites \ cfg.region} → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Site L → Bool =>
    ∀ v : {x : Site L // x ∈ M_sites \ cfg.region}, x v.1 = z_ext v),
    bornProb (tdPhiExt (d := d) M_sites cfg U_ext) x

private def tdPsiCond {L d : ℕ} (M_sites : Finset (Site L)) (cfg : Cut σ L d)
    (ξ : (↥(tdKExt (d := d) M_sites cfg) → Gate EdgeSpace) ×
      ({x : Site L // x ∈ M_sites \ cfg.region} → Bool)) : State (Site L) :=
  if 0 < tdPExt (d := d) M_sites cfg ξ.1 ξ.2 then
    fun x => ((1 / Real.sqrt (tdPExt (d := d) M_sites cfg ξ.1 ξ.2) : ℝ) : ℂ) *
      projectState (M_sites \ cfg.region) ξ.2 (tdPhiExt (d := d) M_sites cfg ξ.1) x
  else ketZero (Site L)

private lemma td_causal_facts {L d : ℕ} (M_sites : Finset (Site L))
    (cfg : Cut σ L d) :
    let V_union : Finset (Site L) := cfg.region
    let A_kept : Finset (Site L) := cfg.allowed ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all := cfg.retained
    let K_all := tdKAll (d := d) M_sites cfg
    let G_term := tdGTerm (d := d) M_sites cfg
    let K_ext := tdKExt (d := d) M_sites cfg
    Disjoint A_kept E_sites ∧
    G_term ⊆ K_all ∧
    G_term ⊆ G_all ∧
    (∀ k₁ k₂ : Fin (edges σ L d).length, k₁ < k₂ →
      (decide (k₁ ∉ K_all)) = true → (decide (k₂ ∉ K_all)) = false →
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2) ∧
    (∀ k : Fin (edges σ L d).length, k ∉ K_all →
      ((edges σ L d).get k).1 ∉ A_kept ∪ E_sites ∧ ((edges σ L d).get k).2 ∉ A_kept ∪ E_sites) ∧
    (∀ k₁ k₂ : Fin (edges σ L d).length, k₁ < k₂ →
      k₁ ∈ G_term → k₂ ∈ K_ext →
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2) ∧
    (∀ k₁ k₂ : Fin (edges σ L d).length, k₁ < k₂ →
      k₁ ∈ G_all \ G_term → k₂ ∈ G_term →
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2) ∧
    (∀ k : Fin (edges σ L d).length, k ∈ G_all \ G_term →
      ((edges σ L d).get k).1 ∉ A_kept ∧ ((edges σ L d).get k).2 ∉ A_kept) ∧
    (∀ k ∈ G_term, ((edges σ L d).get k).1 ∉ E_sites ∧ ((edges σ L d).get k).2 ∉ E_sites) := by
  intro V_union A_kept E_sites G_all K_all G_term K_ext

  have hA_sub_V : A_kept ⊆ V_union := fun _ hx => cfg.subset (mem_inter.mp hx).1
  have hdisj_AE : Disjoint A_kept E_sites := by
    rw [Finset.disjoint_left]; intro x hxA hxE
    exact (mem_sdiff.mp hxE).2 (hA_sub_V hxA)
  have hGt_sub_K : G_term ⊆ K_all := fun k hk => by
    have ⟨_, a, ha, hpath⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ k, a, mem_union_left _ ha, hpath⟩
  have hGt_sub_G : G_term ⊆ G_all := filter_subset _ _
  have hshare_step : ∀ {S : Finset (Site L)} {k₁ k₂ : Fin (edges σ L d).length},
      k₁ < k₂ →
      ¬ ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∨
      ¬ ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∨
      ¬ ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∨
      ¬ ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2 →
      reaches σ L d S k₂ → reaches σ L d S k₁ := by
    intro S k₁ k₂ hlt htouch hreach2
    have hlay_le : layerOf σ L d k₁ ≤ layerOf σ L d k₂ := layerOf_mono hlt.le
    have hlay_lt : layerOf σ L d k₁ < layerOf σ L d k₂ := by
      refine lt_of_le_of_ne hlay_le fun heq => ?_
      have hd := layer_disjoint hlt.ne heq
      rcases htouch with h | h | h | h
      · exact h hd.1
      · exact h hd.2.1
      · exact h hd.2.2.1
      · exact h hd.2.2.2
    rcases hreach2 with ⟨a, ha, hp2⟩
    have hm2 := (layerOf_spec σ L d k₂).2
    have hstep_v : ∀ v w : Site L,
        (v = ((edges σ L d).get k₂).1 ∨ v = ((edges σ L d).get k₂).2) →
        (w = ((edges σ L d).get k₂).1 ∨ w = ((edges σ L d).get k₂).2) →
        FwdPath σ L d (layerOf σ L d k₁ + 1) v (layerOf σ L d k₂ + 1) w := fun v w hv hw => by
      have hstay : FwdPath σ L d (layerOf σ L d k₁ + 1) v (layerOf σ L d k₂) v :=
        fwdPath_stay_le (by omega) v
      by_cases hvw : v = w
      · subst hvw; exact FwdPath.stay hstay
      · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact (hvw rfl).elim
        · exact FwdPath.cross hstay (Or.inl hm2)
        · exact FwdPath.cross hstay (Or.inr hm2)
        · exact (hvw rfl).elim
    push_neg at htouch
    rcases htouch with h11 | h12 | h21 | h22
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inl (fwdPath_trans (hstep_v _ _ (Or.inl h11) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inl (fwdPath_trans (hstep_v _ _ (Or.inl h11) (Or.inr rfl)) hp)⟩
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inl (fwdPath_trans (hstep_v _ _ (Or.inr h12) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inl (fwdPath_trans (hstep_v _ _ (Or.inr h12) (Or.inr rfl)) hp)⟩
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inr (fwdPath_trans (hstep_v _ _ (Or.inl h21) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inr (fwdPath_trans (hstep_v _ _ (Or.inl h21) (Or.inr rfl)) hp)⟩
    · rcases hp2 with hp | hp
      · exact ⟨a, ha, Or.inr (fwdPath_trans (hstep_v _ _ (Or.inr h22) (Or.inl rfl)) hp)⟩
      · exact ⟨a, ha, Or.inr (fwdPath_trans (hstep_v _ _ (Or.inr h22) (Or.inr rfl)) hp)⟩
  have hK_closed : ∀ k₁ k₂ : Fin (edges σ L d).length, k₁ < k₂ →
      (decide (k₁ ∉ K_all)) = true → (decide (k₂ ∉ K_all)) = false →
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2 := by
    intro k₁ k₂ hlt h1 h2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at h1 h2
    have hr2 : reaches σ L d (A_kept ∪ E_sites) k₂ := (mem_filter.mp h2).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply h1 <;> refine mem_filter.mpr ⟨mem_univ k₁, ?_⟩
    · exact hshare_step hlt (Or.inl (not_not.mpr heq)) hr2
    · exact hshare_step hlt (Or.inr (Or.inl (not_not.mpr heq))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inl (not_not.mpr heq)))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inr (not_not.mpr heq)))) hr2
  have hnotK_out : ∀ k : Fin (edges σ L d).length, k ∉ K_all →
      ((edges σ L d).get k).1 ∉ A_kept ∪ E_sites ∧ ((edges σ L d).get k).2 ∉ A_kept ∪ E_sites := by
    intro k hk
    have hlt := (layerOf_spec σ L d k).1
    constructor <;> intro hmem <;> apply hk <;> refine mem_filter.mpr ⟨mem_univ k, _, hmem, ?_⟩
    · exact Or.inl (fwdPath_stay_le (by omega) _)
    · exact Or.inr (fwdPath_stay_le (by omega) _)
  have hGt_Kext_disj : ∀ k₁ k₂ : Fin (edges σ L d).length, k₁ < k₂ →
      k₁ ∈ G_term → k₂ ∈ K_ext →
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2 := by
    intro k₁ k₂ hlt hk1 hk2

    obtain ⟨hk1G,a,ha,hpath⟩ := mem_filter.mp hk1
    have hr1 : reaches σ L d cfg.allowed k₁ := ⟨a,(mem_inter.mp ha).1,hpath⟩
    obtain ⟨hk2K,hk2_notGt⟩ := mem_sdiff.mp hk2
    obtain ⟨z,hz,hp2⟩ := (mem_filter.mp hk2K).2
    have hcontra :
        ¬ ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∨
        ¬ ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∨
        ¬ ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∨
        ¬ ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2 →
        False := by
      intro htouch
      have hp1 : reaches σ L d {z} k₁ := hshare_step hlt htouch
        (show reaches σ L d {z} k₂ from ⟨z, mem_singleton_self _, hp2⟩)
      have hz_in := cfg.stays k₁ hk1G hr1 z hp1
      have hzA : z ∈ A_kept := (mem_union.mp hz).resolve_right fun h =>
        (mem_sdiff.mp h).2 hz_in
      apply hk2_notGt
      refine mem_filter.mpr ⟨?_,z,hzA,hp2⟩
      push_neg at htouch
      rcases htouch with h|h|h|h
      · exact cfg.forward _ hk1G hr1 _ hlt _ (Or.inl rfl) (Or.inl h)
      · exact cfg.forward _ hk1G hr1 _ hlt _ (Or.inl rfl) (Or.inr h)
      · exact cfg.forward _ hk1G hr1 _ hlt _ (Or.inr rfl) (Or.inl h)
      · exact cfg.forward _ hk1G hr1 _ hlt _ (Or.inr rfl) (Or.inr h)
    push_neg at hcontra
    exact ⟨fun h => hcontra (Or.inl h), fun h => hcontra (Or.inr (Or.inl h)),
      fun h => hcontra (Or.inr (Or.inr (Or.inl h))), fun h => hcontra (Or.inr (Or.inr (Or.inr h)))⟩
  have hdead_Gt_disj : ∀ k₁ k₂ : Fin (edges σ L d).length, k₁ < k₂ →
      k₁ ∈ G_all \ G_term → k₂ ∈ G_term →
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).1 ≠ ((edges σ L d).get k₂).2 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).1 ∧
      ((edges σ L d).get k₁).2 ≠ ((edges σ L d).get k₂).2 := by
    intro k₁ k₂ hlt hk1 hk2
    have ⟨hk1G, hk1not⟩ := mem_sdiff.mp hk1
    have hr2 : reaches σ L d A_kept k₂ := (mem_filter.mp hk2).2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hk1not <;> refine mem_filter.mpr ⟨hk1G, ?_⟩
    · exact hshare_step hlt (Or.inl (not_not.mpr heq)) hr2
    · exact hshare_step hlt (Or.inr (Or.inl (not_not.mpr heq))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inl (not_not.mpr heq)))) hr2
    · exact hshare_step hlt (Or.inr (Or.inr (Or.inr (not_not.mpr heq)))) hr2
  have hdead_out_A : ∀ k : Fin (edges σ L d).length, k ∈ G_all \ G_term →
      ((edges σ L d).get k).1 ∉ A_kept ∧ ((edges σ L d).get k).2 ∉ A_kept := by
    intro k hk
    have ⟨hkG, hknot⟩ := mem_sdiff.mp hk
    have hlt := (layerOf_spec σ L d k).1
    constructor <;> intro hmem <;> apply hknot <;> refine mem_filter.mpr ⟨hkG, _, hmem, ?_⟩
    · exact Or.inl (fwdPath_stay_le (by omega) _)
    · exact Or.inr (fwdPath_stay_le (by omega) _)
  have hGt_out_E : ∀ k ∈ G_term,
      ((edges σ L d).get k).1 ∉ E_sites ∧ ((edges σ L d).get k).2 ∉ E_sites := by
    intro k hk

    have hin := cfg.inside _ (hGt_sub_G hk)
    exact ⟨fun h => (mem_sdiff.mp h).2 (hin _ (Or.inl rfl)),
      fun h => (mem_sdiff.mp h).2 (hin _ (Or.inr rfl))⟩
  exact ⟨hdisj_AE, hGt_sub_K, hGt_sub_G, hK_closed, hnotK_out, hGt_Kext_disj, hdead_Gt_disj, hdead_out_A, hGt_out_E⟩

private lemma td_ext_props {L d : ℕ} (M_sites : Finset (Site L))
    (cfg : Cut σ L d) :
    let E_sites : Finset (Site L) := M_sites \ cfg.region
    let φ_ext := tdPhiExt (d := d) M_sites cfg
    let p_ext := tdPExt (d := d) M_sites cfg
    let ψ_cond := tdPsiCond (d := d) M_sites cfg
    (∀ U_ext, normSqState (φ_ext U_ext) = 1) ∧
    (∀ U_ext z_ext, 0 ≤ p_ext U_ext z_ext) ∧
    (∀ U_ext, ∑ z_ext, p_ext U_ext z_ext = 1) ∧
    (∀ z_ext, Continuous (fun U_ext => p_ext U_ext z_ext)) ∧
    (∀ U_ext z_ext, normSqState (projectState E_sites z_ext (φ_ext U_ext)) = p_ext U_ext z_ext) ∧
    (∀ ξ, normSqState (ψ_cond ξ) = 1) ∧
    (∀ x : Config (Site L), Measurable (fun ξ => ψ_cond ξ x)) := by
  intro E_sites φ_ext p_ext ψ_cond
  let K_ext := tdKExt (d := d) M_sites cfg
  have hφ_ext_norm : ∀ U_ext, normSqState (φ_ext U_ext) = 1 := fun U_ext =>
    applySub_normSq L d K_ext U_ext (ketZero (Site L)) (ketZero_normSq (Site L))
  have hp_ext_nn : ∀ U_ext z_ext, 0 ≤ p_ext U_ext z_ext := fun _ _ =>
    sum_nonneg fun _ _ => bornProb_nonneg _ _
  have hp_ext_sum : ∀ U_ext, ∑ z_ext, p_ext U_ext z_ext = 1 := fun U_ext => by
    unfold p_ext tdPExt
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset (Site L → Bool)))
      (t := (univ : Finset ({x : Site L // x ∈ E_sites} → Bool)))
      (g := fun (x : Site L → Bool) (v : {x : Site L // x ∈ E_sites}) => x v.1)
      (fun _ _ => mem_univ _) (bornProb (φ_ext U_ext))
    have hfilt : ∀ z_ext,
        univ.filter (fun x : Site L → Bool => (fun v : {x : Site L // x ∈ E_sites} => x v.1) = z_ext) =
        univ.filter (fun x : Site L → Bool => ∀ v : {x : Site L // x ∈ E_sites}, x v.1 = z_ext v) := fun _ => by
      ext x; simp [funext_iff]
    simp_rw [hfilt] at hfib
    rw [hfib, bornProb_sum _ (hφ_ext_norm U_ext)]
  have hp_ext_cont : ∀ z_ext, Continuous (fun U_ext => p_ext U_ext z_ext) := fun z_ext =>
    continuous_finset_sum _ fun x _ => ((continuous_applySub L d K_ext (ketZero (Site L)) _).norm).pow 2
  have hproj_normSq : ∀ U_ext z_ext,
      normSqState (projectState E_sites z_ext (φ_ext U_ext)) = p_ext U_ext z_ext := fun U_ext z_ext => by
    unfold normSqState projectState p_ext tdPExt
    rw [← Equiv.sum_comp (configBoolEquiv (Site L)), Finset.sum_filter]
    apply sum_congr rfl; intro x _
    have hcond : (∀ v : {x : Site L // x ∈ E_sites}, configBoolEquiv (Site L) x v.1 = boolToQubit (z_ext v)) ↔
        (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = z_ext v) :=
      forall_congr' fun v => boolToQubit_eq_iff (x v.1) (z_ext v)
    simp only [hcond, bornProb]
    split_ifs <;> simp [φ_ext]
  have hψ_cond_norm : ∀ ξ, normSqState (ψ_cond ξ) = 1 := fun ⟨U_ext, z_ext⟩ => by
    unfold ψ_cond tdPsiCond
    split_ifs with hpos
    · unfold normSqState
      have hterm : ∀ x, ‖((1 / Real.sqrt (tdPExt (d := d) M_sites cfg U_ext z_ext) : ℝ) : ℂ) *
            projectState (M_sites \ cfg.region) z_ext
              (tdPhiExt (d := d) M_sites cfg U_ext) x‖ ^ 2 =
          (1 / tdPExt (d := d) M_sites cfg U_ext z_ext) *
            ‖projectState (M_sites \ cfg.region) z_ext
              (tdPhiExt (d := d) M_sites cfg U_ext) x‖ ^ 2 := fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow,
          Real.sq_sqrt hpos.le, one_div]
      simp_rw [hterm, ← Finset.mul_sum]
      change (1 / p_ext U_ext z_ext) * normSqState (projectState E_sites z_ext (φ_ext U_ext)) = 1
      rw [hproj_normSq, one_div, inv_mul_cancel₀ hpos.ne']
    · exact ketZero_normSq (Site L)
  have hψ_cond_meas : ∀ x : Config (Site L), Measurable (fun ξ => ψ_cond ξ x) := fun x => by
    refine measurable_prod_finite_right fun z_ext => ?_
    have hrew : (fun a : ↥K_ext → Gate EdgeSpace => ψ_cond (a, z_ext) x) =
        fun a => if 0 < p_ext a z_ext then
          ((1 / Real.sqrt (p_ext a z_ext) : ℝ) : ℂ) * projectState E_sites z_ext (φ_ext a) x
        else ketZero (Site L) x := by
      funext a; unfold ψ_cond tdPsiCond; split_ifs <;> rfl
    rw [hrew]
    refine Measurable.ite (measurableSet_lt measurable_const (hp_ext_cont z_ext).measurable) ?_ measurable_const
    refine (Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (Real.continuous_sqrt.measurable.comp (hp_ext_cont z_ext).measurable))).mul ?_
    unfold projectState
    split_ifs
    · exact (continuous_applySub L d K_ext (ketZero (Site L)) x).measurable
    · exact measurable_const
  exact ⟨hφ_ext_norm, hp_ext_nn, hp_ext_sum, hp_ext_cont, hproj_normSq, hψ_cond_norm, hψ_cond_meas⟩

private lemma td_quantum_identities {L d : ℕ} (M_sites : Finset (Site L))
    (cfg : Cut σ L d)
    (keep : Finset {x : Site L // x ∈ cfg.allowed ∩ M_sites} → Prop) :
    let V_union : Finset (Site L) := cfg.region
    let A_kept : Finset (Site L) := cfg.allowed ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all := cfg.retained
    let G_term := tdGTerm (d := d) M_sites cfg
    let p_ext := tdPExt (d := d) M_sites cfg
    let ψ_cond := tdPsiCond (d := d) M_sites cfg
    let m_in : ((Fin (edges σ L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff (table σ L d M_sites) fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    have hGt_sub_G : G_term ⊆ G_all := (td_causal_facts M_sites cfg).2.2.1
    (∀ (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) (S : Finset (Site L)), S ⊆ A_kept →
      (innerState (applySub L d G_all U_G ψ) (applyZ S (applySub L d G_all U_G ψ))).re =
      (innerState (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ)
        (applyZ S (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ))).re) ∧
    (∀ (U : Fin (edges σ L d).length → Gate EdgeSpace) (z : {x : Site L // x ∈ M_sites} → Bool),
      series m_in (U, z) =
        (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
        p_ext (fun k => U k.1) (fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩) *
        ∑ S ∈ univ.filter keep,
          (innerState (applySub L d G_term (fun k => U k.1)
              (ψ_cond (fun k => U k.1, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩)))
            (applyZ (S.image Subtype.val)
              (applySub L d G_term (fun k => U k.1)
                (ψ_cond (fun k => U k.1, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩))))).re *
          character (fun v => z ⟨v.1, (mem_inter.mp v.2).2⟩) S) := by
  intro V_union A_kept E_sites G_all G_term p_ext ψ_cond m_in hGt_sub_G
  let K_all := tdKAll (d := d) M_sites cfg
  let K_ext := tdKExt (d := d) M_sites cfg
  let φ_ext := tdPhiExt (d := d) M_sites cfg
  obtain ⟨hdisj_AE, hGt_sub_K, _, hK_closed, hnotK_out, hGt_Kext_disj, hdead_Gt_disj, hdead_out_A, hGt_out_E⟩ :=
    td_causal_facts (d := d) M_sites cfg
  obtain ⟨_, hp_ext_nn, _, _, hproj_normSq, _, _⟩ := td_ext_props (d := d) M_sites cfg
  have hfactor_K : ∀ U : Fin (edges σ L d).length → Gate EdgeSpace,
      applySub L d K_all (fun k => U k.1) (ketZero (Site L)) =
      applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1)) := fun U => by
    rw [applySub_restrict L d K_all, applySub_restrict L d G_term]
    dsimp only [φ_ext, tdPhiExt]
    rw [applySub_restrict L d K_ext]
    let ks := (List.finRange (edges σ L d).length).filter fun k => k ∈ K_all
    have hord : ks.Pairwise (· < ·) := List.Pairwise.filter _ (by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
    have hmemK : ∀ k ∈ ks, k ∈ K_all := fun k hk => by simpa [ks] using (List.mem_filter.mp hk).2
    have h := finSublist_commute_partition (edges σ L d) U (fun k => decide (k ∈ G_term)) ks hord
      (fun k₁ h1 k₂ h2 hlt hp1 hp2 => hGt_Kext_disj k₁ k₂ hlt (by simpa using hp1)
        (mem_sdiff.mpr ⟨hmemK k₂ h2, by simpa using hp2⟩)) (ketZero (Site L))
    have hf1 : ks.filter (fun k => decide (k ∈ G_term)) =
        (List.finRange (edges σ L d).length).filter (fun k => k ∈ G_term) := by
      dsimp only [ks]; rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      by_cases hgt : k ∈ G_term
      · have hkK : k ∈ K_all := hGt_sub_K hgt
        simp [hgt, hkK]
      · simp [hgt]
    have hf2 : ks.filter (fun k => !decide (k ∈ G_term)) =
        (List.finRange (edges σ L d).length).filter (fun k => k ∈ K_ext) := by
      dsimp only [ks]; rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      by_cases hk : k ∈ K_all <;> by_cases hgt : k ∈ G_term <;> simp [K_ext, tdKExt, K_all, G_term, hk, hgt]
    rw [hf1, hf2] at h
    exact h
  have hG_eq_Gt_expectZ : ∀ (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L))
      (S : Finset (Site L)), S ⊆ A_kept →
      (innerState (applySub L d G_all U_G ψ) (applyZ S (applySub L d G_all U_G ψ))).re =
      (innerState (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ)
        (applyZ S (applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ))).re := by
    intro U_G ψ S hS
    let U_extG : Fin (edges σ L d).length → Gate EdgeSpace :=
      fun k => if h : k ∈ G_all then U_G ⟨k, h⟩ else 1
    have h1 : applySub L d G_all U_G ψ = applySub L d G_all (fun k => U_extG k.1) ψ := by
      unfold applySub
      refine congrArg (fun l => applyGateList l ψ) (List.map_congr_left fun k _ => ?_)
      have hk : k.1 ∈ G_all := by simpa using (List.mem_filter.mp k.2).2
      simp [U_extG, hk]
    have h2 : applySub L d G_term (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) ψ =
        applySub L d G_term (fun k => U_extG k.1) ψ := by
      unfold applySub
      refine congrArg (fun l => applyGateList l ψ) (List.map_congr_left fun k _ => ?_)
      have hk : k.1 ∈ G_all := hGt_sub_G (by simpa using (List.mem_filter.mp k.2).2)
      simp [U_extG, hk]
    rw [h1, h2, applySub_restrict L d G_all, applySub_restrict L d G_term]
    let gs := (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
    have hord_g : gs.Pairwise (· < ·) := List.Pairwise.filter _ (by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
    have hmemG : ∀ k ∈ gs, k ∈ G_all := fun k hk => by simpa [gs] using (List.mem_filter.mp hk).2
    have hfac := finSublist_commute_partition (edges σ L d) U_extG (fun k => decide (k ∉ G_term)) gs hord_g
      (fun k₁ h1 k₂ h2 hlt hp1 hp2 => hdead_Gt_disj k₁ k₂ hlt
        (mem_sdiff.mpr ⟨hmemG k₁ h1, by simpa using hp1⟩) (by simpa using hp2)) ψ
    rw [hfac]
    have hfg : gs.filter (fun k => !decide (k ∉ G_term)) =
        (List.finRange (edges σ L d).length).filter fun k => k ∈ G_term := by
      dsimp only [gs]; rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      by_cases hgt : k ∈ G_term
      · simp [hgt, hGt_sub_G hgt]
      · simp [hgt]
    rw [hfg]
    refine applyGateList_expectZ_outside _ ?_ ?_ _
    · intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact (edges_proper (List.get_mem _ k)).1
    · intro g hg
      simp only [List.mem_map, List.mem_filter] at hg
      rcases hg with ⟨k, ⟨hkG, hknot⟩, rfl⟩
      have hd := hdead_out_A k (mem_sdiff.mpr ⟨hmemG k hkG, by simpa using hknot⟩)
      exact ⟨fun h => hd.1 (hS h), fun h => hd.2 (hS h)⟩
  refine ⟨hG_eq_Gt_expectZ, fun U z => ?_⟩
  let splitE (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ E_sites} → Bool :=
    fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩
  let splitA (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ A_kept} → Bool :=
    fun v => z ⟨v.1, (mem_inter.mp v.2).2⟩
  have hK_expectZ : ∀ T : Finset (Site L), T ⊆ E_sites ∪ A_kept →
      walsh (born σ L d U) T =
      walsh (bornProb (applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1)))) T := fun T hT => by
    rw [← hfactor_K U]
    unfold born
    rw [walsh_bornProb_eq_expectZ, walsh_bornProb_eq_expectZ]
    unfold state
    rw [zipGates_commute_partition (edges σ L d) U (fun k => decide (k ∉ K_all)) hK_closed]
    have hfK : ((List.finRange (edges σ L d).length).filter fun k => !decide (k ∉ K_all)) =
        (List.finRange (edges σ L d).length).filter fun k => k ∈ K_all := by
      refine List.filter_congr fun k _ => by simp
    rw [hfK, ← applySub_restrict L d K_all]
    refine applyGateList_expectZ_outside _ ?_ ?_ _
    · intro g hg
      simp only [List.mem_map] at hg
      rcases hg with ⟨k, _, rfl⟩
      exact (edges_proper (List.get_mem _ k)).1
    · intro g hg
      simp only [List.mem_map, List.mem_filter] at hg
      rcases hg with ⟨k, ⟨_, hnot⟩, rfl⟩
      have hd := hnotK_out k (by simpa using hnot)
      exact ⟨fun h => hd.1 (by have := hT h; rw [union_comm]; exact this),
             fun h => hd.2 (by have := hT h; rw [union_comm]; exact this)⟩
  let embedEA : (Finset {x : Site L // x ∈ E_sites} × Finset {x : Site L // x ∈ A_kept}) →
      Finset {x : Site L // x ∈ M_sites} := fun ⟨SE, SA⟩ =>
    (SE.image fun v => ⟨v.1, (mem_sdiff.mp v.2).1⟩) ∪ (SA.image fun v => ⟨v.1, (mem_inter.mp v.2).2⟩)
  have hseries_split : series m_in (U, z) =
      ∑ SA ∈ univ.filter keep, ∑ SE : Finset {x : Site L // x ∈ E_sites},
        walsh (bornProb (applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1))))
          ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
        character (splitE z) SE * character (splitA z) SA := by
    unfold series m_in scaleCoeff
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter (p := fun S : Finset {x : Site L // x ∈ M_sites} =>
      (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
      keep (univ.filter fun a : {x : Site L // x ∈ A_kept} => ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S))]
    rw [Finset.sum_comm, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => embedEA p) ?_ ?_ ?_ ?_
    · rintro ⟨SE, SA⟩ hp
      have hSA : keep SA := (mem_filter.mp (mem_product.mp hp).2).2
      have himg_sub : (embedEA (SE, SA)).image Subtype.val ⊆ E_sites ∪ A_kept := by
        intro x hx
        rcases mem_image.mp hx with ⟨v, hv, rfl⟩
        rcases mem_union.mp hv with hvE | hvA
        · rcases mem_image.mp hvE with ⟨w, _, heq⟩; exact mem_union_left _ (heq ▸ w.2)
        · rcases mem_image.mp hvA with ⟨w, _, heq⟩; exact mem_union_right _ (heq ▸ w.2)
      have hfiltA : (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
          ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ embedEA (SE, SA)) = SA := by
        ext a
        simp only [mem_filter, mem_univ, true_and, embedEA, mem_union, mem_image, Subtype.mk.injEq]
        constructor
        · rintro (⟨w, _, hw⟩ | ⟨w, hw, heq⟩)
          · exact absurd (hw ▸ w.2) (Finset.disjoint_left.mp hdisj_AE a.2)
          · exact (Subtype.ext heq) ▸ hw
        · intro ha; exact Or.inr ⟨a, ha, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, himg_sub, hfiltA.symm ▸ hSA⟩
    · rintro ⟨SE₁, SA₁⟩ _ ⟨SE₂, SA₂⟩ _ heq
      dsimp only at heq
      apply Prod.ext
      · ext e
        have hm : (⟨e.1, (mem_sdiff.mp e.2).1⟩ : {x : Site L // x ∈ M_sites}) ∈ embedEA (SE₁, SA₁) ↔
            ⟨e.1, (mem_sdiff.mp e.2).1⟩ ∈ embedEA (SE₂, SA₂) := by rw [heq]
        simp only [embedEA, mem_union, mem_image, Subtype.mk.injEq] at hm
        have hnoA : ∀ (SA : Finset {x : Site L // x ∈ A_kept}),
            ¬ ∃ w ∈ SA, w.1 = e.1 := fun SA ⟨w, _, hw⟩ =>
          Finset.disjoint_left.mp hdisj_AE w.2 (hw ▸ e.2)
        simp only [hnoA, or_false] at hm
        exact ⟨fun h => by rcases hm.mp ⟨e, h, rfl⟩ with ⟨w, hw, hwe⟩; exact (Subtype.ext hwe) ▸ hw,
               fun h => by rcases hm.mpr ⟨e, h, rfl⟩ with ⟨w, hw, hwe⟩; exact (Subtype.ext hwe) ▸ hw⟩
      · ext a
        have hm : (⟨a.1, (mem_inter.mp a.2).2⟩ : {x : Site L // x ∈ M_sites}) ∈ embedEA (SE₁, SA₁) ↔
            ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ embedEA (SE₂, SA₂) := by rw [heq]
        simp only [embedEA, mem_union, mem_image, Subtype.mk.injEq] at hm
        have hnoE : ∀ (SE : Finset {x : Site L // x ∈ E_sites}),
            ¬ ∃ w ∈ SE, w.1 = a.1 := fun SE ⟨w, _, hw⟩ =>
          Finset.disjoint_left.mp hdisj_AE a.2 (hw ▸ w.2)
        simp only [hnoE, false_or] at hm
        exact ⟨fun h => by rcases hm.mp ⟨a, h, rfl⟩ with ⟨w, hw, hwa⟩; exact (Subtype.ext hwa) ▸ hw,
               fun h => by rcases hm.mpr ⟨a, h, rfl⟩ with ⟨w, hw, hwa⟩; exact (Subtype.ext hwa) ▸ hw⟩
    · intro S hS
      have ⟨hsub, hkeep⟩ := (mem_filter.mp hS).2
      let SE : Finset {x : Site L // x ∈ E_sites} := univ.filter fun e => ⟨e.1, (mem_sdiff.mp e.2).1⟩ ∈ S
      let SA : Finset {x : Site L // x ∈ A_kept} := univ.filter fun a => ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S
      refine ⟨(SE, SA), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hkeep⟩⟩, ?_⟩
      ext v
      simp only [embedEA, SE, SA, mem_union, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩) <;> assumption
      · intro hv
        rcases mem_union.mp (hsub (mem_image_of_mem _ hv)) with hvE | hvA
        · exact Or.inl ⟨⟨v.1, hvE⟩, hv, rfl⟩
        · exact Or.inr ⟨⟨v.1, hvA⟩, hv, rfl⟩
    · rintro ⟨SE, SA⟩ _
      unfold table signedWalsh
      rw [walsh_marginal]
      have himg : (embedEA (SE, SA)).image Subtype.val = (SE.image Subtype.val) ∪ (SA.image Subtype.val) := by
        ext x
        simp only [embedEA, mem_image, mem_union]
        constructor
        · rintro ⟨v, ⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩, rfl⟩
          · exact Or.inl ⟨e, he, rfl⟩
          · exact Or.inr ⟨a, ha, rfl⟩
        · rintro (⟨e, he, rfl⟩ | ⟨a, ha, rfl⟩)
          · exact ⟨⟨e.1, (mem_sdiff.mp e.2).1⟩, Or.inl ⟨e, he, rfl⟩, rfl⟩
          · exact ⟨⟨a.1, (mem_inter.mp a.2).2⟩, Or.inr ⟨a, ha, rfl⟩, rfl⟩
      rw [himg, hK_expectZ _ (union_subset (fun x hx => by
          rcases mem_image.mp hx with ⟨w, _, rfl⟩; exact mem_union_left _ w.2)
        (fun x hx => by
          rcases mem_image.mp hx with ⟨w, _, rfl⟩; exact mem_union_right _ w.2))]
      have hdisj_img : Disjoint (SE.image fun v : {x : Site L // x ∈ E_sites} =>
            (⟨v.1, (mem_sdiff.mp v.2).1⟩ : {x : Site L // x ∈ M_sites}))
          (SA.image fun v : {x : Site L // x ∈ A_kept} =>
            (⟨v.1, (mem_inter.mp v.2).2⟩ : {x : Site L // x ∈ M_sites})) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases mem_image.mp hv1 with ⟨e, _, rfl⟩
        rcases mem_image.mp hv2 with ⟨a, _, ha⟩
        exact Finset.disjoint_left.mp hdisj_AE a.2 ((congrArg Subtype.val ha) ▸ e.2)
      have hch : character z (embedEA (SE, SA)) = character (splitE z) SE * character (splitA z) SA := by
        unfold embedEA character
        rw [Finset.prod_union hdisj_img]
        congr 1
        · exact Finset.prod_image (f := fun x : {x : Site L // x ∈ M_sites} => signBit (z x))
            fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∈ M_sites} → Site L) h)
        · exact Finset.prod_image (f := fun x : {x : Site L // x ∈ M_sites} => signBit (z x))
            fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∈ M_sites} → Site L) h)
      rw [hch, mul_assoc]
  rw [hseries_split, Finset.mul_sum]
  apply sum_congr rfl; intro SA _
  let φG : State (Site L) := applySub L d G_term (fun k => U k.1) (φ_ext (fun k => U k.1))
  have hsum_SE : (∑ SE : Finset {x : Site L // x ∈ E_sites},
      walsh (bornProb φG) ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
        character (splitE z) SE) =
      (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
      (innerState (projectState E_sites (splitE z) φG)
        (applyZ (SA.image Subtype.val) (projectState E_sites (splitE z) φG))).re := by
    unfold walsh
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hterm : ∀ x : Site L → Bool,
        (∑ SE : Finset {x : Site L // x ∈ E_sites},
          bornProb φG x * (character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
            character (splitE z) SE)) =
        (if ∀ v : {x : Site L // x ∈ E_sites}, x v.1 = splitE z v then
          (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
            (bornProb φG x * character x (SA.image Subtype.val)) else 0) := fun x => by
      have hdisj_SA : ∀ SE : Finset {x : Site L // x ∈ E_sites},
          Disjoint (SE.image Subtype.val) (SA.image Subtype.val) := fun SE => by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        rcases mem_image.mp hw1 with ⟨e, _, rfl⟩
        rcases mem_image.mp hw2 with ⟨a, _, ha⟩
        exact Finset.disjoint_left.mp hdisj_AE a.2 (ha ▸ e.2)
      have hch_split : ∀ SE : Finset {x : Site L // x ∈ E_sites},
          character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) =
          character (fun v : {x : Site L // x ∈ E_sites} => x v.1) SE *
            character x (SA.image Subtype.val) := fun SE => by
        unfold character
        rw [Finset.prod_union (hdisj_SA SE),
          Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
      have hrew : ∀ SE : Finset {x : Site L // x ∈ E_sites},
          bornProb φG x * (character x ((SE.image Subtype.val) ∪ (SA.image Subtype.val)) *
            character (splitE z) SE) =
          (bornProb φG x * character x (SA.image Subtype.val)) *
            (character (fun v : {x : Site L // x ∈ E_sites} => x v.1) SE *
              character (splitE z) SE) := fun SE => by rw [hch_split SE]; ring
      simp_rw [hrew, ← Finset.mul_sum, walsh_orthogonal]
      have hfun : ((fun v : {x : Site L // x ∈ E_sites} => x v.1) = splitE z) ↔
          (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = splitE z v) := funext_iff
      simp only [hfun]
      split_ifs <;> ring
    simp_rw [hterm, ← walsh_bornProb_eq_expectZ]
    unfold walsh
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro x _
    unfold bornProb projectState
    have hcond : (∀ v : {x : Site L // x ∈ E_sites},
          configBoolEquiv (Site L) x v.1 = boolToQubit (splitE z v)) ↔
        (∀ v : {x : Site L // x ∈ E_sites}, x v.1 = splitE z v) :=
      forall_congr' fun v => boolToQubit_eq_iff (x v.1) (splitE z v)
    simp only [hcond]
    split_ifs <;> simp
  rw [← Finset.sum_mul, hsum_SE]
  have hcomm_proj : projectState E_sites (splitE z) φG =
      applySub L d G_term (fun k => U k.1) (projectState E_sites (splitE z) (φ_ext (fun k => U k.1))) := by
    dsimp only [φG, applySub]
    symm
    refine applyGateList_projectState_comm _ ?_ _ _
    intro g hg
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
    rcases hg with ⟨k, hk, rfl⟩
    exact hGt_out_E k (by simpa using (List.mem_filter.mp hk).2)
  rw [hcomm_proj]
  by_cases hpos : 0 < p_ext (fun k => U k.1) (splitE z)
  · have hscale : applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE z)) =
        fun x => ((1 / Real.sqrt (p_ext (fun k => U k.1) (splitE z)) : ℝ) : ℂ) *
          applySub L d G_term (fun k => U k.1) (projectState E_sites (splitE z) (φ_ext (fun k => U k.1))) x := by
      unfold ψ_cond tdPsiCond
      rw [if_pos hpos]
      exact applyGateList_smul _ _ _
    rw [hscale, innerState_applyZ_smul_real]
    have hc2 : (1 / Real.sqrt (p_ext (fun k => U k.1) (splitE z))) *
        (1 / Real.sqrt (p_ext (fun k => U k.1) (splitE z))) =
        1 / p_ext (fun k => U k.1) (splitE z) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
    rw [hc2]
    have hpne : p_ext (fun k => U k.1) (splitE z) ≠ 0 := hpos.ne'
    field_simp [hpne]; ring
  · have hp0 : p_ext (fun k => U k.1) (splitE z) = 0 :=
      le_antisymm (not_lt.mp hpos) (hp_ext_nn _ _)
    have hproj0 : projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) = fun _ => 0 := by
      have hn0 : normSqState (projectState E_sites (splitE z) (φ_ext (fun k => U k.1))) = 0 := by
        rw [hproj_normSq]; exact hp0
      funext x
      have hsq : ‖projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) x‖ ^ 2 = 0 := by
        have hle := single_le_sum (f := fun y => ‖projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) y‖ ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ x)
        dsimp only at hle
        unfold normSqState at hn0
        linarith [sq_nonneg ‖projectState E_sites (splitE z) (φ_ext (fun k => U k.1)) x‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hzero_st : applySub L d G_term (fun k => U k.1) (fun _ => (0 : ℂ)) = fun _ => 0 := by
      have h := applyGateList_smul
        (((List.finRange (edges σ L d).length).filter fun k => k ∈ G_term).attach.map fun k =>
          let e := (edges σ L d).get k.1
          (e.1, e.2, U k.1)) 0 (fun _ => 0)
      simpa [applySub] using h
    rw [hp0, hproj0, hzero_st]
    simp [innerState, applyZ]

private lemma td_flipLaw {L d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (G_all : Finset (Fin (edges σ L d).length)) (A_kept : Finset (Site L))
    (keep : Finset {x : Site L // x ∈ A_kept} → Prop)
    (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ_cond : Ξ → State (Site L))
    (hψ_cond_norm : ∀ ξ, normSqState (ψ_cond ξ) = 1)
    (hψ_cond_meas : ∀ x : Config (Site L), Measurable (fun ξ => ψ_cond ξ x)) :
    FlipLaw (μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept})))
      (fun u S =>
        if keep S then
          (innerState (applySub L d G_all u.2.1 (ψ_cond u.1))
            (applyZ (S.image Subtype.val) (applySub L d G_all u.2.1 (ψ_cond u.1)))).re *
          character u.2.2 S
        else 0) := by
  let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
      Finset {x : Site L // x ∈ A_kept} → ℝ :=
    fun u S =>
      if keep S then
        (innerState (applySub L d G_all u.2.1 (ψ_cond u.1))
          (applyZ (S.image Subtype.val) (applySub L d G_all u.2.1 (ψ_cond u.1)))).re *
        character u.2.2 S
      else 0
  have hstat_b : ∀ S, Statistic (fun u => b u S) := fun S => by
    refine ⟨?_, 1, fun ⟨ξ, U_G, z_in⟩ => ?_⟩
    · dsimp only [b]
      by_cases hk : keep S
      · simp only [hk, ↓reduceIte]
        have h1 : Measurable (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            (innerState (applySub L d G_all u.2.1 (ψ_cond u.1))
              (applyZ (S.image Subtype.val) (applySub L d G_all u.2.1 (ψ_cond u.1)))).re) :=
          measurable_innerState_applyZ_applySub
            (Ω := Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool))
            L d G_all (S.image Subtype.val)
            (fun u => u.2.1) (measurable_fst.comp measurable_snd)
            (fun u => ψ_cond u.1) (fun y => (hψ_cond_meas y).comp measurable_fst)
        have h2 : Measurable (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            character u.2.2 S) :=
          (measurable_of_finite (fun z : {x : Site L // x ∈ A_kept} → Bool => character z S)).comp
            (measurable_snd.comp measurable_snd)
        exact h1.mul h2
      · simp only [hk, ↓reduceIte]; exact measurable_const
    · dsimp only [b]
      split_ifs
      · rw [abs_mul]
        have hch : |character z_in S| = 1 := by
          unfold character; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun v _ => by cases z_in v <;> simp [signBit]
        rw [hch, mul_one]
        exact innerState_applyZ_abs_le_one (applySub L d G_all U_G (ψ_cond ξ))
          (applySub_normSq L d G_all U_G (ψ_cond ξ) (hψ_cond_norm ξ)) (S.image Subtype.val)
      · norm_num
  refine ⟨hstat_b, fun i => ⟨fun ⟨ξ, U_G, z_in⟩ => (ξ, U_G, invertBit z_in i),
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_invertBit i)),
    fun ⟨ξ, U_G, z_in⟩ S => ?_⟩⟩
  dsimp only [b]
  split_ifs
  · rw [character_flip, mul_assoc]
  · simp


/-- The signed projected Walsh coefficients on the measured sites have
the conditional first moment and conditional sum of squares of the
retained circuit. The conditioning kernel is independent of the fresh
Haar gates on the retained list. -/
theorem disintegration {L d : ℕ}
    (M_sites : Finset (Site L))
    (cfg : Cut σ L d)
    (keep : Finset {x : Site L // x ∈ cfg.allowed ∩ M_sites} → Prop) :
    let V_union : Finset (Site L) := cfg.region
    let A_kept : Finset (Site L) := cfg.allowed ∩ M_sites
    let E_sites : Finset (Site L) := M_sites \ V_union
    let G_all := cfg.retained
    let gList_all : List (Fin (edges σ L d).length) :=
      (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (edges σ L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    let m_in : ((Fin (edges σ L d).length → Gate EdgeSpace) × ({x : Site L // x ∈ M_sites} → Bool)) →
        Finset {x : Site L // x ∈ M_sites} → ℝ :=
      scaleCoeff (table σ L d M_sites) fun S =>
        if (S.image Subtype.val ⊆ E_sites ∪ A_kept) ∧
           keep (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
             ⟨a.1, (mem_inter.mp a.2).2⟩ ∈ S) then 1 else 0
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (μ₀ : Measure Ξ) (_ : IsProbabilityMeasure μ₀)
      (ψ_cond : Ξ → State (Site L)),
      (∀ ξ, normSqState (ψ_cond ξ) = 1) ∧
      (∀ x, Measurable (fun ξ => ψ_cond ξ x)) ∧
      let μ : Measure (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) :=
        μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
      let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
          Finset {x : Site L // x ∈ A_kept} → ℝ :=
        fun u S =>
          if keep S then
            (innerState (applyG u.2.1 (ψ_cond u.1))
              (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
          else 0
      FlipLaw μ b ∧
      avgNorm (flipMeasure σ L d M_sites) m_in = avgNorm μ b ∧
      (∑ S : Finset {x : Site L // x ∈ A_kept}, ∫ u, (b u S) ^ 2 ∂μ) =
        ∑ S ∈ univ.filter keep,
          ∫ ξ, (∫ U_G,
            ((innerState (applyG U_G (ψ_cond ξ))
              (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
            ∂circuitHaar ↥G_all) ∂μ₀ := by
  intro V_union A_kept E_sites G_all gList_all applyG m_in
  -- Pull causal decomposition, exterior kernel properties, and exact quantum identities.
  let G_term := tdGTerm (d := d) M_sites cfg
  let K_ext := tdKExt (d := d) M_sites cfg
  let p_ext := tdPExt (d := d) M_sites cfg
  let ψ_cond := tdPsiCond (d := d) M_sites cfg
  have happlyG_eq : applyG = applySub L d G_all := rfl
  obtain ⟨hdisj_AE, _, hGt_sub_G, _, _, _, _, _, _⟩ :=
    td_causal_facts (d := d) M_sites cfg
  obtain ⟨_, hp_ext_nn, hp_ext_sum, hp_ext_cont, _, hψ_cond_norm, hψ_cond_meas⟩ :=
    td_ext_props (d := d) M_sites cfg
  obtain ⟨hG_eq_Gt_expectZ, hseries_eq⟩ :=
    td_quantum_identities (d := d) M_sites cfg keep
  let Ξ := (↥K_ext → Gate EdgeSpace) × ({x : Site L // x ∈ E_sites} → Bool)
  let μ₀ : Measure Ξ := kernelMeasure (circuitHaar ↥K_ext) p_ext
  haveI hprob_μ₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_kernelMeasure (circuitHaar ↥K_ext) p_ext
      (fun z => (hp_ext_cont z).measurable) hp_ext_nn hp_ext_sum
  let splitE (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ E_sites} → Bool :=
    fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩
  let splitA (z : {x : Site L // x ∈ M_sites} → Bool) : {x : Site L // x ∈ A_kept} → Bool :=
    fun v => z ⟨v.1, (mem_inter.mp v.2).2⟩
  -- Step 4: Package `(Ξ, μ₀, ψ_cond)` and verify `FlipLaw μ b`, `avgNorm ν_M m_in = avgNorm μ b`,
  -- and the squared-coefficient sum identity.
  refine ⟨Ξ, inferInstance, μ₀, hprob_μ₀, ψ_cond, hψ_cond_norm, hψ_cond_meas, ?_, ?_, ?_⟩
  · -- (1) `FlipLaw μ b`.
    dsimp only
    rw [happlyG_eq]
    exact td_flipLaw G_all A_kept keep μ₀ ψ_cond hψ_cond_norm hψ_cond_meas
  · -- (2) `avgNorm (flipMeasure σ L d M_sites) m_in = avgNorm μ b`.
    dsimp only
    let μ := μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
    let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
        Finset {x : Site L // x ∈ A_kept} → ℝ :=
      fun u S =>
        if keep S then
          (innerState (applyG u.2.1 (ψ_cond u.1))
            (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
        else 0
    -- Write both sides as the SAME iterated integral over `U_ext ~ circuitHaar K_ext`,
    -- `z_ext : E_sites → Bool`, `U_Gt ~ circuitHaar G_term`, `z_in ~ unifBool A_kept`.
    let innerVal (U_ext : ↥K_ext → Gate EdgeSpace) (z_ext : {x : Site L // x ∈ E_sites} → Bool)
        (U_Gt : ↥G_term → Gate EdgeSpace) (z_in : {x : Site L // x ∈ A_kept} → Bool) : ℝ :=
      |∑ S ∈ univ.filter keep,
        (innerState (applySub L d G_term U_Gt (ψ_cond (U_ext, z_ext)))
          (applyZ (S.image Subtype.val) (applySub L d G_term U_Gt (ψ_cond (U_ext, z_ext))))).re *
        character z_in S|
    have hinnerVal_bd : ∀ U_ext z_ext U_Gt z_in,
        |innerVal U_ext z_ext U_Gt z_in| ≤ (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} :=
      fun U_ext z_ext U_Gt z_in => by
        unfold innerVal; rw [abs_abs]
        exact abs_sum_expectZ_char_le keep _
          (applySub_normSq L d G_term U_Gt (ψ_cond (U_ext, z_ext)) (hψ_cond_norm _)) z_in
    -- Express LHS (`avgNorm ν_M m_in`) in terms of `innerVal`:
    have hlhs : avgNorm (flipMeasure σ L d M_sites) m_in =
        ∫ U_ext, (∑ z_ext, p_ext U_ext z_ext *
          ∫ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept})
            ∂circuitHaar ↥G_term) ∂circuitHaar ↥K_ext := by
      unfold avgNorm flipMeasure
      have hflip_in : FlipLaw (flipMeasure σ L d M_sites) m_in :=
        flip_scaled (table_flipLaw σ L d M_sites) _
      have hint_lhs : Integrable (fun u => |series m_in u|)
          ((circuitHaar _).prod (unifBool _)) := (stat_int (flip_stat hflip_in)).abs
      rw [integral_prod _ hint_lhs]
      -- First integrate over `z : M_sites → Bool` using `E_sites ⊔ A_kept ⊔ (M_sites \ (E_sites ∪ A_kept))`.
      have hinner_z : ∀ U : Fin (edges σ L d).length → Gate EdgeSpace,
          (∫ z, |series m_in (U, z)| ∂unifBool {x : Site L // x ∈ M_sites}) =
          ∑ z_ext : {x : Site L // x ∈ E_sites} → Bool,
            p_ext (fun k => U k.1) z_ext *
            ∫ z_in, innerVal (fun k => U k.1) z_ext (fun k => U k.1) z_in
              ∂unifBool {x : Site L // x ∈ A_kept} := fun U => by
        rw [integral_unifBool]
        have hserU : ∀ z : {x : Site L // x ∈ M_sites} → Bool,
            series m_in (U, z) =
              (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
              p_ext (fun k => U k.1) (splitE z) *
              ∑ S ∈ univ.filter keep,
                (innerState (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE z)))
                  (applyZ (S.image Subtype.val)
                    (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE z))))).re *
                character (splitA z) S := hseries_eq U
        simp_rw [hserU]
        -- Partition `M_sites` into `E_sites`, `A_kept`, and `R_sites := M_sites \ (E_sites ∪ A_kept)`.
        let R_sites : Finset (Site L) := M_sites \ (E_sites ∪ A_kept)
        have hdisj_EA_R : Disjoint (E_sites ∪ A_kept) R_sites := disjoint_sdiff_self_right
        have hunion_M : E_sites ∪ A_kept ∪ R_sites = M_sites := by
          ext x
          simp only [R_sites, E_sites, A_kept, mem_union, mem_sdiff, mem_inter]
          tauto
        let eqvM : ({x : Site L // x ∈ M_sites} → Bool) ≃
            (({x : Site L // x ∈ E_sites} → Bool) × ({x : Site L // x ∈ A_kept} → Bool) ×
             ({x : Site L // x ∈ R_sites} → Bool)) := {
          toFun := fun z => (splitE z, splitA z, fun v => z ⟨v.1, (mem_sdiff.mp v.2).1⟩)
          invFun := fun ⟨zE, zA, zR⟩ v =>
            if hE : v.1 ∈ E_sites then zE ⟨v.1, hE⟩
            else if hA : v.1 ∈ A_kept then zA ⟨v.1, hA⟩
            else zR ⟨v.1, mem_sdiff.mpr ⟨v.2, by simp [hE, hA]⟩⟩
          left_inv := fun z => by
            funext v
            by_cases hE : v.1 ∈ E_sites
            · simp [splitE, hE]
            · by_cases hA : v.1 ∈ A_kept
              · simp [splitA, hE, hA]
              · simp [hE, hA]
          right_inv := fun ⟨zE, zA, zR⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext v; simp [splitE, v.2]
            · funext v
              have hnotE : v.1 ∉ E_sites := Finset.disjoint_left.mp hdisj_AE v.2
              simp [splitA, hnotE, v.2]
            · funext v
              have hnotEA := (mem_sdiff.mp v.2).2
              have hnotE : v.1 ∉ E_sites := fun h => hnotEA (mem_union_left _ h)
              have hnotA : v.1 ∉ A_kept := fun h => hnotEA (mem_union_right _ h)
              simp [hnotE, hnotA]
        }
        have hcard_M : Fintype.card {x : Site L // x ∈ M_sites} =
            Fintype.card {x : Site L // x ∈ E_sites} +
            Fintype.card {x : Site L // x ∈ A_kept} +
            Fintype.card {x : Site L // x ∈ R_sites} := by
          simp only [Fintype.card_coe]
          rw [← hunion_M, card_union_of_disjoint hdisj_EA_R, card_union_of_disjoint hdisj_AE.symm]
        rw [← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hsimpl : ∀ zE zA zR,
            |(2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
              p_ext (fun k => U k.1) (splitE (eqvM.symm (zE, zA, zR))) *
              ∑ S ∈ univ.filter keep,
                (innerState (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE (eqvM.symm (zE, zA, zR)))))
                  (applyZ (S.image Subtype.val)
                    (applySub L d G_term (fun k => U k.1) (ψ_cond (fun k => U k.1, splitE (eqvM.symm (zE, zA, zR))))))).re *
                character (splitA (eqvM.symm (zE, zA, zR))) S| =
            (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} *
              p_ext (fun k => U k.1) zE * innerVal (fun k => U k.1) zE (fun k => U k.1) zA := fun zE zA zR => by
          have hE_eq : splitE (eqvM.symm (zE, zA, zR)) = zE := by
            have := eqvM.apply_symm_apply (zE, zA, zR); exact congrArg Prod.fst this
          have hA_eq : splitA (eqvM.symm (zE, zA, zR)) = zA := by
            have := eqvM.apply_symm_apply (zE, zA, zR); exact congrArg (Prod.fst ∘ Prod.snd) this
          rw [hE_eq, hA_eq, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (hp_ext_nn _ _))]
        simp_rw [hsimpl, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul, ← Finset.mul_sum, integral_unifBool]
        conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun zE _ => ?_
        rw [hcard_M, pow_add, pow_add]
        push_cast
        have h2E : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ E_sites} ≠ 0 := by positivity
        have h2A : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} ≠ 0 := by positivity
        have h2R : (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ R_sites} ≠ 0 := by positivity
        field_simp [h2E, h2A, h2R]; ring
      simp_rw [hinner_z]
      -- Now split `circuitHaar (Fin (edges σ L d).length)` into `K_ext`, `G_term`, and the rest.
      have hdisj_KG : Disjoint K_ext G_term := disjoint_sdiff_self_left
      let RestG : Finset (Fin (edges σ L d).length) := univ \ (K_ext ∪ G_term)
      let eqvU : Fin (edges σ L d).length ≃ (↥K_ext ⊕ (↥G_term ⊕ ↥RestG)) := {
        toFun := fun k =>
          if h1 : k ∈ K_ext then Sum.inl ⟨k, h1⟩
          else if h2 : k ∈ G_term then Sum.inr (Sum.inl ⟨k, h2⟩)
          else Sum.inr (Sum.inr ⟨k, mem_sdiff.mpr ⟨mem_univ k, by simp [h1, h2]⟩⟩)
        invFun := fun s => match s with
          | Sum.inl k => k.1
          | Sum.inr (Sum.inl k) => k.1
          | Sum.inr (Sum.inr k) => k.1
        left_inv := fun k => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with k | (k | k)
          · simp [k.2]
          · have hnot : k.1 ∉ K_ext := Finset.disjoint_right.mp hdisj_KG k.2
            simp [hnot, k.2]
          · have hnot := (mem_sdiff.mp k.2).2
            have h1 : k.1 ∉ K_ext := fun h => hnot (mem_union_left _ h)
            have h2 : k.1 ∉ G_term := fun h => hnot (mem_union_right _ h)
            simp [h1, h2]
      }
      have hmp1 := measurePreserving_circuitHaar_equiv eqvU
      have hmp2 := measurePreserving_circuitHaar_sum (α := ↥K_ext) (β := ↥G_term ⊕ ↥RestG)
      have hmp3 := (MeasurePreserving.id (circuitHaar ↥K_ext)).prod (measurePreserving_circuitHaar_sum (α := ↥G_term) (β := ↥RestG))
      have hmp : MeasurePreserving
          (fun U : Fin (edges σ L d).length → Gate EdgeSpace =>
            ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1))))
          (circuitHaar (Fin (edges σ L d).length))
          ((circuitHaar ↥K_ext).prod ((circuitHaar ↥G_term).prod (circuitHaar ↥RestG))) := by
        have hcomp := hmp3.comp (hmp2.comp hmp1)
        have hfun : (fun U : Fin (edges σ L d).length → Gate EdgeSpace =>
            ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1)))) =
            (Prod.map id (fun U : (↥G_term ⊕ ↥RestG) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr))) ∘
            (fun U : (↥K_ext ⊕ (↥G_term ⊕ ↥RestG)) → Gate EdgeSpace => (U ∘ Sum.inl, U ∘ Sum.inr)) ∘
            (fun U b => U (eqvU.symm b)) := by
          funext U; apply Prod.ext; · funext k; rfl
          apply Prod.ext <;> funext k <;> rfl
        rw [hfun]; exact hcomp
      let F3 : ((↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace))) → ℝ :=
        fun p =>
          ∑ z_ext, p_ext p.1 z_ext *
            ∫ z_in, innerVal p.1 z_ext p.2.1 z_in ∂unifBool {x : Site L // x ∈ A_kept}
      have hF3_meas : Measurable F3 := by
        refine Finset.measurable_sum _ fun z_ext _ => ?_
        have hm1 : Measurable (fun p : (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)) =>
            p_ext p.1 z_ext) := (hp_ext_cont z_ext).measurable.comp measurable_fst
        have hst : ∀ x : Config (Site L), Measurable (fun p : (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)) =>
            applySub L d G_term p.2.1 (ψ_cond (p.1, z_ext)) x) := fun x =>
          measurable_applySub_comp
            (Ω := (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)))
            L d G_term (fun p => p.2.1) (measurable_fst.comp measurable_snd)
            (fun p => ψ_cond (p.1, z_ext))
            (fun y => ((hψ_cond_meas y).comp (measurable_id.prodMk measurable_const)).comp measurable_fst) x
        have hm2 : ∀ z_in, Measurable (fun p : (↥K_ext → Gate EdgeSpace) × ((↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace)) =>
            innerVal p.1 z_ext p.2.1 z_in) := fun z_in => by
          unfold innerVal innerState applyZ
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
              (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).mul
              measurable_const)
        refine hm1.mul ?_
        simp_rw [integral_unifBool]
        exact measurable_const.mul (Finset.measurable_sum _ fun z_in _ => hm2 z_in)
      have hF3_bd : ∀ p, |F3 p| ≤ (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := fun ⟨U_ext, U_Gt, _⟩ => by
        dsimp only [F3]
        calc |∑ z_ext, p_ext U_ext z_ext * ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _|
            ≤ ∑ z_ext, |p_ext U_ext z_ext * ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ z_ext, p_ext U_ext z_ext * (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} :=
              sum_le_sum fun z_ext _ => by
                rw [abs_mul, abs_of_nonneg (hp_ext_nn _ _)]
                exact mul_le_mul_of_nonneg_left
                  (integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt))
                  (hp_ext_nn _ _)
          _ = (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by
              rw [← Finset.sum_mul, hp_ext_sum, one_mul]
      have hF3_int : Integrable F3 ((circuitHaar ↥K_ext).prod ((circuitHaar ↥G_term).prod (circuitHaar ↥RestG))) :=
        integrable_of_bounded_measurable hF3_meas hF3_bd
      have hmap_eq : (∫ U, F3 ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1)))
          ∂circuitHaar (Fin (edges σ L d).length)) =
          ∫ p, F3 p ∂((circuitHaar ↥K_ext).prod ((circuitHaar ↥G_term).prod (circuitHaar ↥RestG))) :=
        mp_integral_comp hmp hF3_meas
      have hrew_F3 : (∫ U, (∑ z_ext, p_ext (fun k => U k.1) z_ext *
          ∫ z_in, innerVal (fun k => U k.1) z_ext (fun k => U k.1) z_in ∂unifBool {x : Site L // x ∈ A_kept})
          ∂circuitHaar (Fin (edges σ L d).length)) =
          ∫ U, F3 ((fun k : ↥K_ext => U k.1), ((fun k : ↥G_term => U k.1), (fun k : ↥RestG => U k.1)))
          ∂circuitHaar (Fin (edges σ L d).length) := rfl
      rw [hrew_F3, hmap_eq, integral_prod _ hF3_int]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun U_ext => ?_
      have hm_Ugt : ∀ z_ext, Measurable (fun U_Gt : ↥G_term → Gate EdgeSpace =>
          p_ext U_ext z_ext * ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept}) :=
        fun z_ext => by
          refine measurable_const.mul ?_
          simp_rw [integral_unifBool]
          refine measurable_const.mul (Finset.measurable_sum _ fun z_in _ => ?_)
          unfold innerVal innerState applyZ
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
              (Complex.continuous_conj.comp (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x)).measurable.mul
                (measurable_const.mul (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x).measurable))).mul
              measurable_const)
      have h_fst := integral_prod_fst (μ := circuitHaar ↥G_term) (ν := circuitHaar ↥RestG)
        (Finset.measurable_sum univ fun z_ext _ => hm_Ugt z_ext)
      change (∫ q : (↥G_term → Gate EdgeSpace) × (↥RestG → Gate EdgeSpace), _ ∂_) = _
      rw [h_fst]
      rw [integral_finset_sum _ fun z_ext _ => ?_]
      · apply sum_congr rfl; intro z_ext _
        rw [integral_const_mul]
      · refine integrable_of_bounded_measurable (hm_Ugt z_ext) (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept}) ?_
        intro U_Gt
        have hle1 : p_ext U_ext z_ext ≤ 1 := by
          rw [← hp_ext_sum U_ext]
          exact single_le_sum (f := p_ext U_ext) (fun y _ => hp_ext_nn U_ext y) (mem_univ z_ext)
        rw [abs_mul, abs_of_nonneg (hp_ext_nn _ _)]
        calc p_ext U_ext z_ext * |∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _|
            ≤ 1 * (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} :=
              mul_le_mul hle1 (integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt))
                (abs_nonneg _) zero_le_one
          _ = (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := one_mul _
    -- Express RHS (`avgNorm μ b`) in terms of the EXACT SAME integral over `innerVal` using `hG_eq_Gt_expectZ`.
    have hrhs : avgNorm μ b =
        ∫ U_ext, (∑ z_ext, p_ext U_ext z_ext *
          ∫ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept})
            ∂circuitHaar ↥G_term) ∂circuitHaar ↥K_ext := by
      unfold avgNorm
      -- First rewrite `|series b (ξ, U_G, z_in)|` using `hG_eq_Gt_expectZ`.
      have hser_b : ∀ ξ U_G z_in,
          |series b (ξ, U_G, z_in)| =
          innerVal ξ.1 ξ.2 (fun k => U_G ⟨k.1, hGt_sub_G k.2⟩) z_in := fun ξ U_G z_in => by
        unfold series b innerVal
        rw [← Finset.sum_filter]
        refine congrArg abs (sum_congr rfl fun S _ => ?_)
        refine congrArg (· * character z_in S) ?_
        rw [happlyG_eq]
        exact hG_eq_Gt_expectZ U_G (ψ_cond ξ) (S.image Subtype.val) fun x hx => by
          rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
      simp_rw [hser_b]
      -- Split `μ = μ₀ × (circuitHaar G_all × unifBool A_kept)`, then split `G_all` into `G_term ⊔ (G_all \ G_term)`.
      let hG_split := measurePreserving_circuitHaar_partition (ι := ↥G_all) (fun k => k.1 ∈ G_term)
      let eGt : {k : ↥G_all // k.1 ∈ G_term} ≃ ↥G_term := {
        toFun := fun k => ⟨k.1.1, k.2⟩
        invFun := fun k => ⟨⟨k.1, hGt_sub_G k.2⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      have hmp_Gt : MeasurePreserving
          (fun U_G : ↥G_all → Gate EdgeSpace => (fun k : ↥G_term => U_G ⟨k.1, hGt_sub_G k.2⟩))
          (circuitHaar ↥G_all) (circuitHaar ↥G_term) := by
        have h1 := (measurePreserving_circuitHaar_equiv eGt).comp
          ((mp_fst_prob _ _).comp hG_split)
        have hfun : (fun U_G : ↥G_all → Gate EdgeSpace => (fun k : ↥G_term => U_G ⟨k.1, hGt_sub_G k.2⟩)) =
            (fun (f : {k : ↥G_all // k.1 ∈ G_term} → Gate EdgeSpace) k => f (eGt.symm k)) ∘
            Prod.fst ∘
            (fun U : ↥G_all → Gate EdgeSpace =>
              ((fun k : {k : ↥G_all // k.1 ∈ G_term} => U k.1),
               (fun k : {k : ↥G_all // ¬ k.1 ∈ G_term} => U k.1))) := by
          funext U_G k; rfl
        rw [hfun]; exact h1
      have hint_rhs : Integrable
          (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            innerVal u.1.1 u.1.2 (fun k => u.2.1 ⟨k.1, hGt_sub_G k.2⟩) u.2.2) μ := by
        refine integrable_of_bounded_measurable ?_ (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept})
          (fun ⟨ξ, U_G, z_in⟩ => hinnerVal_bd ξ.1 ξ.2 _ z_in)
        have hst : ∀ x : Config (Site L), Measurable
            (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
              applySub L d G_term (fun k => u.2.1 ⟨k.1, hGt_sub_G k.2⟩) (ψ_cond u.1) x) := fun x =>
          measurable_applySub_comp
            (Ω := Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool))
            L d G_term (fun u k => u.2.1 ⟨k.1, hGt_sub_G k.2⟩)
            (hmp_Gt.measurable.comp (measurable_fst.comp measurable_snd))
            (fun u => ψ_cond u.1) (fun y => (hψ_cond_meas y).comp measurable_fst) x
        unfold innerVal innerState applyZ
        refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
          (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
            (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).mul
            ((measurable_of_finite (fun z : {x : Site L // x ∈ A_kept} → Bool => character z S)).comp
              (measurable_snd.comp measurable_snd)))
      rw [integral_prod _ hint_rhs]
      have hinner_G : ∀ ξ : Ξ,
          (∫ q : (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool),
            innerVal ξ.1 ξ.2 (fun k => q.1 ⟨k.1, hGt_sub_G k.2⟩) q.2
            ∂((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))) =
          ∫ U_Gt, (∫ z_in, innerVal ξ.1 ξ.2 U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept})
            ∂circuitHaar ↥G_term := fun ξ => by
        have hcont_Gt : ∀ z_in, Continuous (fun U_Gt : ↥G_term → Gate EdgeSpace =>
            innerVal ξ.1 ξ.2 U_Gt z_in) := fun z_in => by
          unfold innerVal innerState applyZ
          refine continuous_abs.comp (continuous_finset_sum _ fun S _ =>
            (Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
              (Complex.continuous_conj.comp (continuous_applySub L d G_term (ψ_cond ξ) x)).mul
                (continuous_const.mul (continuous_applySub L d G_term (ψ_cond ξ) x)))).mul continuous_const)
        have hint_q : Integrable (fun q : (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
            innerVal ξ.1 ξ.2 (fun k => q.1 ⟨k.1, hGt_sub_G k.2⟩) q.2)
            ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept})) :=
          integrable_of_bounded_measurable
            (measurable_prod_finite_right fun z_in => ((hcont_Gt z_in).measurable).comp hmp_Gt.measurable)
            (fun ⟨U_G, z_in⟩ => hinnerVal_bd ξ.1 ξ.2 _ z_in)
        rw [integral_prod _ hint_q]
        have hcont_int : Continuous (fun U_Gt : ↥G_term → Gate EdgeSpace =>
            ∫ z_in, innerVal ξ.1 ξ.2 U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept}) := by
          simp_rw [integral_unifBool]
          exact continuous_const.mul (continuous_finset_sum _ fun z_in _ => hcont_Gt z_in)
        exact mp_integral_comp hmp_Gt hcont_int.measurable
      simp_rw [hinner_G]
      -- Expand `∫ ξ, ... ∂μ₀` via `integral_kernelMeasure`.
      refine integral_kernelMeasure (circuitHaar ↥K_ext) p_ext
        (fun z => (hp_ext_cont z).measurable) hp_ext_nn hp_ext_sum ?_
        (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept}) ?_
      · intro z_ext
        have hst : ∀ x : Config (Site L), Measurable
            (fun p : (↥K_ext → Gate EdgeSpace) × (↥G_term → Gate EdgeSpace) =>
              applySub L d G_term p.2 (ψ_cond (p.1, z_ext)) x) := fun x =>
          measurable_applySub_comp
            (Ω := (↥K_ext → Gate EdgeSpace) × (↥G_term → Gate EdgeSpace))
            L d G_term Prod.snd measurable_snd
            (fun p => ψ_cond (p.1, z_ext))
            (fun y => ((hψ_cond_meas y).comp (measurable_id.prodMk measurable_const)).comp measurable_fst) x
        have hm_pair : Measurable (fun p : (↥K_ext → Gate EdgeSpace) × (↥G_term → Gate EdgeSpace) =>
            ∫ z_in, innerVal p.1 z_ext p.2 z_in ∂unifBool {x : Site L // x ∈ A_kept}) := by
          simp_rw [integral_unifBool]
          refine measurable_const.mul (Finset.measurable_sum _ fun z_in _ => ?_)
          unfold innerVal innerState applyZ
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
              (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).mul
              measurable_const)
        exact MeasureTheory.StronglyMeasurable.integral_prod_right hm_pair.stronglyMeasurable |>.measurable
      · intro U_ext z_ext
        have hnn : ∀ U_Gt, 0 ≤ ∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept} :=
          fun _ => integral_nonneg fun _ => abs_nonneg _
        have hle_c : ∀ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool {x : Site L // x ∈ A_kept}) ≤
            (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := fun U_Gt => by
          have := integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt)
          rwa [abs_of_nonneg (hnn U_Gt)] at this
        rw [abs_of_nonneg (integral_nonneg hnn)]
        calc ∫ U_Gt, (∫ z_in, innerVal U_ext z_ext U_Gt z_in ∂unifBool _) ∂circuitHaar ↥G_term
            ≤ ∫ _U_Gt, ((2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept}) ∂circuitHaar ↥G_term := by
              refine integral_mono ?_ (integrable_const _) hle_c
              refine integrable_of_bounded_measurable ?_
                (C := (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept})
                (fun U_Gt => integral_unifBool_le_const (hinnerVal_bd U_ext z_ext U_Gt))
              simp_rw [integral_unifBool]
              refine measurable_const.mul (Finset.measurable_sum _ fun z_in _ => ?_)
              unfold innerVal innerState applyZ
              refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun S _ =>
                (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
                  (Complex.continuous_conj.comp (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x)).measurable.mul
                    (measurable_const.mul (continuous_applySub L d G_term (ψ_cond (U_ext, z_ext)) x).measurable))).mul
                  measurable_const)
          _ = (2 : ℝ) ^ Fintype.card {x : Site L // x ∈ A_kept} := by simp
    rw [hlhs, hrhs]
  · -- (3) `∑ S, ∫ u, (b u S)^2 ∂μ = ∑ S ∈ univ.filter keep, ∫ ξ, ∫ U_G, ⟨U_G ψ_cond ξ | Z_S | U_G ψ_cond ξ⟩^2`.
    dsimp only
    let μ := μ₀.prod ((circuitHaar ↥G_all).prod (unifBool {x : Site L // x ∈ A_kept}))
    let b : (Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool)) →
        Finset {x : Site L // x ∈ A_kept} → ℝ :=
      fun u S =>
        if keep S then
          (innerState (applyG u.2.1 (ψ_cond u.1))
            (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re * character u.2.2 S
        else 0
    have hzero : ∀ S : Finset {x : Site L // x ∈ A_kept}, ¬ keep S → ∫ u, (b u S) ^ 2 ∂μ = 0 := fun S hS => by
      have : ∀ u, (b u S) ^ 2 = 0 := fun ⟨_, _, _⟩ => by simp [b, hS]
      simp [this]
    rw [← Finset.sum_subset (filter_subset _ _) (fun S _ hS => hzero S (fun hk => hS (mem_filter.mpr ⟨mem_univ S, hk⟩)))]
    apply sum_congr rfl; intro S hS
    have hk : keep S := (mem_filter.mp hS).2
    have hsq_eq : ∀ u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool),
        (b u S) ^ 2 =
        ((innerState (applyG u.2.1 (ψ_cond u.1))
          (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re) ^ 2 := fun ⟨ξ, U_G, z_in⟩ => by
      dsimp only [b]; rw [if_pos hk, mul_pow]
      have hch2 : character z_in S ^ 2 = 1 := by
        unfold character; rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun v _ => by cases z_in v <;> norm_num [signBit]
      rw [hch2, mul_one]
    simp_rw [hsq_eq]
    have hint_sq : Integrable (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
        ((innerState (applyG u.2.1 (ψ_cond u.1))
          (applyZ (S.image Subtype.val) (applyG u.2.1 (ψ_cond u.1)))).re) ^ 2) μ := by
      refine integrable_of_bounded_measurable ?_ (C := 1) ?_
      · have hst : ∀ x : Config (Site L), Measurable
            (fun u : Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool) =>
              applyG u.2.1 (ψ_cond u.1) x) := fun x => by
          rw [happlyG_eq]
          exact measurable_applySub_comp
            (Ω := Ξ × (↥G_all → Gate EdgeSpace) × ({x : Site L // x ∈ A_kept} → Bool))
            L d G_all (fun u => u.2.1) (measurable_fst.comp measurable_snd)
            (fun u => ψ_cond u.1) (fun y => (hψ_cond_meas y).comp measurable_fst) x
        unfold innerState applyZ
        exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
          (Complex.continuous_conj.measurable.comp (hst x)).mul (measurable_const.mul (hst x)))).pow_const 2
      · intro ⟨ξ, U_G, _⟩
        dsimp only
        rw [abs_of_nonneg (sq_nonneg _)]
        have hle1 := innerState_applyZ_abs_le_one (applyG U_G (ψ_cond ξ))
          (applySub_normSq L d G_all U_G (ψ_cond ξ) (hψ_cond_norm ξ)) (S.image Subtype.val)
        exact (sq_le_one_iff_abs_le_one _).mpr hle1
    rw [integral_prod _ hint_sq]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp only
    refine integral_prod_fst (μ := circuitHaar ↥G_all) (ν := unifBool {x : Site L // x ∈ A_kept})
      (f := fun U_G : ↥G_all → Gate EdgeSpace =>
        ((innerState (applyG U_G (ψ_cond ξ))
          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2) ?_
    unfold innerState applyZ
    exact (Complex.continuous_re.comp (continuous_finset_sum _ fun x _ =>
      (Complex.continuous_conj.comp (continuous_applySub L d G_all (ψ_cond ξ) x)).mul
        (continuous_const.mul (continuous_applySub L d G_all (ψ_cond ξ) x)))).pow 2 |>.measurable

end
end Paper.ShellCut
