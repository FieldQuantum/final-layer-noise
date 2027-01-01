import Paper.ShellCutDisintegration

/-!
# Conditional square and twirl on the active register

The support decomposition adapts that of `Paper.LocalEstimateConcrete`.
The relaxed Pauli output now includes all touched eligible wires, even
when the measured set omits some of them.
-/

set_option autoImplicit false

namespace Paper.ShellCut

open Finset Matrix MeasureTheory Real FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.LightCone Paper.CoarseGrid Paper.LocalGeometry
open Paper.CircuitDisintegration Paper.CycleCircuit
open scoped Kronecker ComplexConjugate Classical

noncomputable section

variable {σ : ℕ → Fin 4}

/-- Helper: `form (reduced φ z) (wordZ S) = innerState` on the combined `Config V_act × A_aux` register. -/
private lemma form_reduced_wordZ_eq_innerState {L : ℕ}
    (V_act_set : Finset (Site L))
    (φ : State (Site L))
    (S_act : Finset {x : Site L // x ∈ V_act_set})
    (d_id : Finset {x : Site L // x ∉ V_act_set}) :
    let V_act := {x : Site L // x ∈ V_act_set}
    let A_aux := Config {x : Site L // x ∉ V_act_set}
    let merge : Config V_act → A_aux → Config (Site L) := fun x_act x_aux v =>
      if hv : v ∈ V_act_set then x_act ⟨v, hv⟩ else x_aux ⟨v, hv⟩
    let φ_act : Config V_act → A_aux → ℂ := fun x_act x_aux => φ (merge x_act x_aux)
    let z_act : A_aux → ℝ := fun x_aux => ∏ v ∈ d_id, if x_aux v = 1 then (-1 : ℝ) else 1
    let S_full : Finset (Site L) := (S_act.image Subtype.val) ∪ (d_id.image Subtype.val)
    (form (reduced φ_act z_act) (wordZ S_act)).re = (innerState φ (applyZ S_full φ)).re := by
  intro V_act A_aux merge φ_act z_act S_full
  have hstr_diag : ∀ x y : Config V_act,
      stringEntry (wordZ S_act) x y =
      if x = y then ((∏ v ∈ S_act, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 0 := fun x y => by
    unfold stringEntry wordZ
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have hterm : ∀ v : V_act, pauli (if v ∈ S_act then 3 else 0) (x v) (x v) =
          if v ∈ S_act then ((if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 1 := fun v => by
        by_cases hv : v ∈ S_act
        · simp only [hv, ↓reduceIte]
          match x v with
          | ⟨0, _⟩ => simp [pauli]
          | ⟨1, _⟩ => simp [pauli]
        · simp only [hv, ↓reduceIte]
          match x v with
          | ⟨0, _⟩ => simp [pauli]
          | ⟨1, _⟩ => simp [pauli]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const_one, mul_one]
      push_cast; rfl
    · rw [if_neg hxy]
      have hex : ∃ v : V_act, x v ≠ y v := Classical.byContradiction fun h =>
        hxy (funext fun v => Classical.byContradiction fun hne => h ⟨v, hne⟩)
      obtain ⟨v, hv⟩ := hex
      refine Finset.prod_eq_zero (mem_univ v) ?_
      by_cases hvs : v ∈ S_act
      · simp only [hvs, ↓reduceIte]
        match hx : x v, hy : y v with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (hx.trans hy.symm) hv
        | ⟨0, _⟩, ⟨1, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (hx.trans hy.symm) hv
      · simp only [hvs, ↓reduceIte]
        match hx : x v, hy : y v with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (hx.trans hy.symm) hv
        | ⟨0, _⟩, ⟨1, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [pauli]
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (hx.trans hy.symm) hv
  -- Collapse `form` to diagonal `x = y`, then reindex `(x_act, x_aux) ≃ Config (Site L)`.
  have hform_eq : form (reduced φ_act z_act) (wordZ S_act) = innerState φ (applyZ S_full φ) := by
    unfold form
    have hdiag : ∀ x : Config V_act,
        (∑ y : Config V_act, reduced φ_act z_act x y * stringEntry (wordZ S_act) x y) =
        reduced φ_act z_act x x * ((∏ v ∈ S_act, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) := fun x => by
      rw [Finset.sum_eq_single x]
      · rw [hstr_diag x x, if_pos rfl]
      · intro y _ hyx; rw [hstr_diag x y, if_neg hyx.symm, mul_zero]
      · intro h; exact absurd (mem_univ x) h
    simp_rw [hdiag, reduced, Matrix.of_apply, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let eqv : (Config V_act × A_aux) ≃ Config (Site L) := {
      toFun := fun p => merge p.1 p.2
      invFun := fun x => (fun v => x v.1, fun w => x w.1)
      left_inv := fun ⟨x_act, x_aux⟩ => by
        apply Prod.ext
        · funext v; simp [merge, v.2]
        · funext w; simp [merge, w.2]
      right_inv := fun x => by
        funext v; by_cases hv : v ∈ V_act_set <;> simp [merge, hv]
    }
    unfold innerState
    rw [← Equiv.sum_comp eqv (fun x : Config (Site L) =>
      star (φ x) * (applyZ S_full φ x))]
    apply sum_congr rfl
    rintro ⟨x_act, x_aux⟩ _
    dsimp only [eqv, Equiv.coe_fn_mk, φ_act, z_act, applyZ]
    have hdisj_sd : Disjoint (S_act.image Subtype.val) (d_id.image Subtype.val) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rcases mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases mem_image.mp h2 with ⟨b, _, hb⟩
      exact b.2 (hb ▸ a.2)
    have hprod_S : (∏ v ∈ S_full, if merge x_act x_aux v = 1 then (-1 : ℝ) else 1) =
        (∏ v ∈ S_act, if x_act v = 1 then (-1 : ℝ) else 1) *
        (∏ v ∈ d_id, if x_aux v = 1 then (-1 : ℝ) else 1) := by
      dsimp only [S_full]
      rw [Finset.prod_union hdisj_sd]
      congr 1
      · rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        exact prod_congr rfl fun v _ => by simp [merge, v.2]
      · rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
        exact prod_congr rfl fun v _ => by simp [merge, v.2]
    rw [hprod_S]; push_cast; ring
  exact congrArg Complex.re hform_eq


/-- Any superset Y of the measured active outputs may be used in the
twirled selector. The support family itself remains unchanged. -/
theorem layer_input_sum_eq {L d r : ℕ}
    (G_all : Finset (Fin (edges σ L d).length))
    (V_act_set A_kept : Finset (Site L))
    (Y : Finset {x : Site L // x ∈ V_act_set})
    (hY : ∀ v : {x : Site L // x ∈ V_act_set}, v.1 ∈ A_kept → v ∈ Y)
    (hk_endpoints_act : ∀ k ∈ G_all,
      ((edges σ L d).get k).1 ∈ V_act_set ∧ ((edges σ L d).get k).2 ∈ V_act_set)
    (keep_in : Finset {x : Site L // x ∈ A_kept} → Prop)
    [DecidablePred keep_in]
    (marks_act : Fin r → Set (Set {x : Site L // x ∈ V_act_set}))
    {Ξ : Type} [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (ψ_cond : Ξ → State (Site L))
    (hψ_meas : ∀ x, Measurable (fun ξ => ψ_cond ξ x))
    (hgList_act_touch : ∀ v : {x : Site L // x ∈ V_act_set},
      let gList_all := (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
      let gList_act : List ({x : Site L // x ∈ V_act_set} × {x : Site L // x ∈ V_act_set}) :=
        gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
          have hk : k.1 ∈ G_all := by simpa [gList_all] using (List.mem_filter.mp k.2).2
          have hact := hk_endpoints_act k.1 hk
          (⟨((edges σ L d).get k.1).1, hact.1⟩, ⟨((edges σ L d).get k.1).2, hact.2⟩)
      (touchingIndices gList_act v).Nonempty)
    (hfam_hits : ∀ (d_id : Finset {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set})
      (S : Finset {x : Site L // x ∈ V_act_set}),
      S ∈ ((univ.filter fun v : {x : Site L // x ∈ V_act_set} => v.1 ∈ A_kept).powerset.filter fun S_act =>
        keep_in (univ.filter fun a : {x : Site L // x ∈ A_kept} =>
          (∃ v ∈ S_act, v.1 = a.1) ∨ (∃ w ∈ d_id, w.1 = a.1))) →
      hitsAll marks_act S) :
    let V_act := {x : Site L // x ∈ V_act_set}
    let A_aux := Config {x : Site L // x ∉ V_act_set}
    let D := Finset {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set}
    let merge : Config V_act → A_aux → Config (Site L) := fun x_act x_aux v =>
      if hv : v ∈ V_act_set then x_act ⟨v, hv⟩ else x_aux ⟨v, hv⟩
    let ψ_act : Ξ → Config V_act → A_aux → ℂ := fun ξ x_act x_aux => ψ_cond ξ (merge x_act x_aux)
    let z_act : D → A_aux → ℝ := fun d_id x_aux =>
      ∏ v ∈ d_id, if x_aux ⟨v.1, v.2.2⟩ = 1 then (-1 : ℝ) else 1
    let gList_all : List (Fin (edges σ L d).length) :=
      (List.finRange (edges σ L d).length).filter fun k => k ∈ G_all
    let applyG (U_G : ↥G_all → Gate EdgeSpace) (ψ : State (Site L)) : State (Site L) :=
      applyGateList (gList_all.attach.map fun k =>
        let e := (edges σ L d).get k.1
        (e.1, e.2, U_G ⟨k.1, by simpa using (List.mem_filter.mp k.2).2⟩)) ψ
    let gList_act : List (V_act × V_act) :=
      gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
        have hk : k.1 ∈ G_all := by simpa [gList_all] using (List.mem_filter.mp k.2).2
        have hact := hk_endpoints_act k.1 hk
        (⟨((edges σ L d).get k.1).1, hact.1⟩, ⟨((edges σ L d).get k.1).2, hact.2⟩)
    let U_act : Finset V_act := univ.filter fun v : V_act => v.1 ∈ A_kept
    let combineSD (S_act : Finset V_act) (d_id : D) : Finset {x : Site L // x ∈ A_kept} :=
      univ.filter fun a => (∃ v ∈ S_act, v.1 = a.1) ∨ (∃ w ∈ d_id, w.1 = a.1)
    let family : D → Finset (Finset V_act) := fun d_id =>
      U_act.powerset.filter fun S_act => keep_in (combineSD S_act d_id)
    (∑ S ∈ univ.filter keep_in,
      ∫ ξ, (∫ U_G,
        ((innerState (applyG U_G (ψ_cond ξ))
          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2
        ∂circuitHaar ↥G_all) ∂μ₀) =
    ∑ d_id : D, ∑ p : Word V_act,
      selected Y marks_act (family d_id) p * heisAvg μ₀ ψ_act (z_act d_id) gList_act 0 p := by
  intro V_act A_aux D merge ψ_act z_act gList_all applyG gList_act U_act combineSD family
  have _ := hψ_meas
  have hgList_act_len : gList_act.length = gList_all.length := by simp [gList_act]
  have hgList_act_prop : ∀ e ∈ gList_act, e.1 ≠ e.2 := by
    intro e he
    simp only [gList_act, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨k, _, rfl⟩
    intro heq
    exact (edges_proper (List.get_mem _ k)).1 (congrArg Subtype.val heq)
  have hfam_sub : ∀ d_id, ∀ S ∈ family d_id, S ⊆ U_act := fun _ _ hS =>
    mem_powerset.mp (mem_filter.mp hS).1
  have hrhs_twirl : ∀ d_id : D,
      (∑ p : Word V_act,
        selected Y marks_act (family d_id) p * heisAvg μ₀ ψ_act (z_act d_id) gList_act 0 p) =
      ∑ S_act ∈ family d_id, heisAvg μ₀ ψ_act (z_act d_id) gList_act 0 (wordZ S_act) := fun d_id =>
    (output_twirl_selected μ₀ ψ_act (z_act d_id) gList_act hgList_act_prop hgList_act_touch
      Y marks_act (family d_id) (fun S hS v hv => hY _ (mem_filter.mp (hfam_sub d_id S hS hv)).2) (hfam_hits d_id)).symm
  simp_rw [hrhs_twirl]
  rw [Finset.sum_sigma']
  let splitS (S : Finset {x : Site L // x ∈ A_kept}) : Σ _d : D, Finset V_act :=
    ⟨univ.filter fun w : {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set} => ⟨w.1, w.2.1⟩ ∈ S,
     univ.filter fun v : V_act => ∃ a ∈ S, a.1 = v.1⟩
  refine Finset.sum_bij (fun S _ => splitS S) ?_ ?_ ?_ ?_
  · intro S hS
    have hkeepS : keep_in S := (mem_filter.mp hS).2
    refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_powerset.mpr fun v hv => ?_, ?_⟩⟩
    · rcases (mem_filter.mp hv).2 with ⟨a, _, hav⟩
      exact mem_filter.mpr ⟨mem_univ v, hav ▸ a.2⟩
    · have hcomb_eq : combineSD (splitS S).2 (splitS S).1 = S := by
        ext a
        simp only [combineSD, splitS, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨v, ⟨b, hbS, hbv⟩, hva⟩ | ⟨w, hwS, hwa⟩)
          · exact (Subtype.ext (hbv.trans hva)) ▸ hbS
          · have hwa' : (⟨w.1, w.2.1⟩ : {x : Site L // x ∈ A_kept}) = a := Subtype.ext hwa
            exact hwa' ▸ (mem_filter.mp hwS).2
        · intro haS
          by_cases hva : a.1 ∈ V_act_set
          · exact Or.inl ⟨⟨a.1, hva⟩, ⟨a, haS, rfl⟩, rfl⟩
          · exact Or.inr ⟨⟨a.1, a.2, hva⟩, mem_filter.mpr ⟨mem_univ _, haS⟩, rfl⟩
      rw [hcomb_eq]; exact hkeepS
  · intro S₁ _ S₂ _ heq
    ext a
    by_cases hva : a.1 ∈ V_act_set
    · have h2 : (⟨a.1, hva⟩ : V_act) ∈ (splitS S₁).2 ↔ ⟨a.1, hva⟩ ∈ (splitS S₂).2 := by
        have := congrArg Sigma.snd heq; dsimp only at this; rw [this]
      simp only [splitS, mem_filter, mem_univ, true_and] at h2
      exact ⟨fun h => by rcases h2.mp ⟨a, h, rfl⟩ with ⟨b, hb, hba⟩; exact (Subtype.ext hba) ▸ hb,
             fun h => by rcases h2.mpr ⟨a, h, rfl⟩ with ⟨b, hb, hba⟩; exact (Subtype.ext hba) ▸ hb⟩
    · have h1 : (⟨a.1, a.2, hva⟩ : {x : Site L // x ∈ A_kept ∧ x ∉ V_act_set}) ∈ (splitS S₁).1 ↔
          ⟨a.1, a.2, hva⟩ ∈ (splitS S₂).1 := by
        have := congrArg Sigma.fst heq; dsimp only at this; rw [this]
      dsimp only [splitS] at h1
      rw [mem_filter, mem_filter] at h1
      simpa only [mem_univ, true_and, Subtype.eta] using h1
  · rintro ⟨d_id, S_act⟩ hp
    have hS_fam := (mem_sigma.mp hp).2
    have hS_sub : S_act ⊆ U_act := mem_powerset.mp (mem_filter.mp hS_fam).1
    have hkeep_comb : keep_in (combineSD S_act d_id) := (mem_filter.mp hS_fam).2
    refine ⟨combineSD S_act d_id, mem_filter.mpr ⟨mem_univ _, hkeep_comb⟩, ?_⟩
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · ext w
      simp only [splitS, combineSD, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨v, _, hvw⟩ | ⟨u, hu, huw⟩)
        · exact absurd (hvw ▸ v.2) w.2.2
        · exact (Subtype.ext huw) ▸ hu
      · intro hw; exact Or.inr ⟨w, hw, rfl⟩
    · ext v
      simp only [splitS, combineSD, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨u, hu, hua⟩ | ⟨w, _, hwa⟩, hav⟩
        · exact (Subtype.ext (hua.trans hav)) ▸ hu
        · exact absurd (hwa.trans hav ▸ v.2) w.2.2
      · intro hv
        have hva : v.1 ∈ A_kept := (mem_filter.mp (hS_sub hv)).2
        exact ⟨⟨v.1, hva⟩, Or.inl ⟨v, hv, rfl⟩, rfl⟩
  · intro S _
    dsimp only [heisAvg]
    simp only [Nat.sub_zero]
    apply integral_congr_ae; refine Filter.Eventually.of_forall fun ξ => ?_
    have hg_nodup : gList_all.Nodup := (List.nodup_finRange _).filter _
    have hg_mem_iff : ∀ k : Fin (edges σ L d).length, k ∈ gList_all ↔ k ∈ G_all := fun k => by
      simp [gList_all]
    let fG : Fin gList_act.length → ↥G_all := fun idx =>
      let k := gList_all.get ⟨idx.1, hgList_act_len ▸ idx.2⟩
      ⟨k, (hg_mem_iff k).mp (List.get_mem _ _)⟩
    have hfG_bij : Function.Bijective fG := by
      constructor
      · intro i j hij
        have hval : gList_all[i.1]'(hgList_act_len ▸ i.2) = gList_all[j.1]'(hgList_act_len ▸ j.2) :=
          congrArg Subtype.val hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hg_nodup).mp hval)
      · intro k
        obtain ⟨idx, hidx⟩ := List.get_of_mem ((hg_mem_iff k.1).mpr k.2)
        exact ⟨⟨idx.1, hgList_act_len.symm ▸ idx.2⟩, Subtype.ext hidx⟩
    let eG : ↥G_all ≃ Fin gList_act.length := (Equiv.ofBijective fG hfG_bij).symm
    have hmpG := measurePreserving_circuitHaar_equiv eG
    have hst_eq : ∀ U_G : ↥G_all → Gate EdgeSpace,
        applyPrefixAux gList_act gList_act.length le_rfl (fun idx => U_G (eG.symm idx)) (ψ_act ξ) =
        fun x_act x_aux => applyG U_G (ψ_cond ξ) (merge x_act x_aux) := fun U_G => by
      have hstep : ∀ (gs : List (Fin (edges σ L d).length))
          (hgs : ∀ k ∈ gs, k ∈ G_all) (ψ : State (Site L)) (x_act : Config V_act) (x_aux : A_aux),
          applyGateList (gs.attach.map fun (k : {x // x ∈ gs}) =>
            have hact := hk_endpoints_act k.1 (hgs k.1 k.2)
            ((⟨((edges σ L d).get k.1).1, hact.1⟩ : V_act),
             (⟨((edges σ L d).get k.1).2, hact.2⟩ : V_act),
              U_G ⟨k.1, hgs k.1 k.2⟩))
            (fun y => ψ (merge y x_aux)) x_act =
          applyGateList (gs.attach.map fun (k : {x // x ∈ gs}) =>
            (((edges σ L d).get k.1).1, ((edges σ L d).get k.1).2, U_G ⟨k.1, hgs k.1 k.2⟩))
            ψ (merge x_act x_aux) := by
        intro gs
        induction gs with
        | nil => intro _ _ _ _; rfl
        | cons k ks ih =>
          intro hgs ψ x_act x_aux
          have hkG : k ∈ G_all := hgs k List.mem_cons_self
          have hksG : ∀ k' ∈ ks, k' ∈ G_all := fun k' hk' => hgs k' (List.mem_cons_of_mem k hk')
          have hact := hk_endpoints_act k hkG
          have hne_e := (edges_proper (List.get_mem _ k)).1
          have hne_e' : (⟨((edges σ L d).get k).1, hact.1⟩ : V_act) ≠
              ⟨((edges σ L d).get k).2, hact.2⟩ := fun h => hne_e (congrArg Subtype.val h)
          have hone : ∀ y_act,
              applyGate (⟨((edges σ L d).get k).1, hact.1⟩, ⟨((edges σ L d).get k).2, hact.2⟩)
                (U_G ⟨k, hkG⟩) (fun y => ψ (merge y x_aux)) y_act =
              applyGate ((edges σ L d).get k) (U_G ⟨k, hkG⟩) ψ (merge y_act x_aux) := fun y_act => by
            unfold applyGate
            simp only [merge, hact.1, hact.2, ↓reduceDIte]
            apply sum_congr rfl; intro ab _
            congr 2
            funext v
            have hact1 : (edges σ L d)[k.1].1 ∈ V_act_set := hact.1
            have hact2 : (edges σ L d)[k.1].2 ∈ V_act_set := hact.2
            have hne1 : (edges σ L d)[k.1].1 ≠ (edges σ L d)[k.1].2 := hne_e
            simp only [List.get_eq_getElem]
            by_cases h1 : v = (edges σ L d)[k.1].1
            · subst h1; simp [Function.update, merge, hact1, hne1, hne_e']
            · by_cases h2 : v = (edges σ L d)[k.1].2
              · subst h2
                have hne21 : (⟨(edges σ L d)[k.1].2, hact2⟩ : V_act) ≠ ⟨(edges σ L d)[k.1].1, hact1⟩ :=
                  fun h => h1 (congrArg Subtype.val h)
                simp [Function.update, merge, h1, hact2, hne21]
              · by_cases hv : v ∈ V_act_set
                · have h1' : (⟨v, hv⟩ : V_act) ≠ ⟨(edges σ L d)[k.1].1, hact1⟩ :=
                    fun h => h1 (congrArg Subtype.val h)
                  have h2' : (⟨v, hv⟩ : V_act) ≠ ⟨(edges σ L d)[k.1].2, hact2⟩ :=
                    fun h => h2 (congrArg Subtype.val h)
                  simp [Function.update, merge, h1, h2, hv, h1', h2']
                · simp [Function.update, merge, h1, h2, hv]
          have hcons_l : (k :: ks).attach.map (fun (j : {x // x ∈ k :: ks}) =>
              have ha := hk_endpoints_act j.1 (hgs j.1 j.2)
              ((⟨((edges σ L d).get j.1).1, ha.1⟩ : V_act),
               (⟨((edges σ L d).get j.1).2, ha.2⟩ : V_act),
                U_G ⟨j.1, hgs j.1 j.2⟩)) =
              ((⟨((edges σ L d).get k).1, hact.1⟩ : V_act),
               (⟨((edges σ L d).get k).2, hact.2⟩ : V_act), U_G ⟨k, hkG⟩) ::
              ks.attach.map (fun (j : {x // x ∈ ks}) =>
                have ha := hk_endpoints_act j.1 (hksG j.1 j.2)
                ((⟨((edges σ L d).get j.1).1, ha.1⟩ : V_act),
                 (⟨((edges σ L d).get j.1).2, ha.2⟩ : V_act),
                  U_G ⟨j.1, hksG j.1 j.2⟩)) := by
            simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
          have hcons_r : (k :: ks).attach.map (fun (j : {x // x ∈ k :: ks}) =>
              (((edges σ L d).get j.1).1, ((edges σ L d).get j.1).2, U_G ⟨j.1, hgs j.1 j.2⟩)) =
              (((edges σ L d).get k).1, ((edges σ L d).get k).2, U_G ⟨k, hkG⟩) ::
              ks.attach.map (fun (j : {x // x ∈ ks}) =>
                (((edges σ L d).get j.1).1, ((edges σ L d).get j.1).2, U_G ⟨j.1, hksG j.1 j.2⟩)) := by
            simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
          rw [hcons_l, hcons_r]
          change applyGateList _ (applyGate _ _ _) x_act = applyGateList _ (applyGate _ _ _) (merge x_act x_aux)
          have hfun : applyGate (⟨((edges σ L d).get k).1, hact.1⟩, ⟨((edges σ L d).get k).2, hact.2⟩)
              (U_G ⟨k, hkG⟩) (fun y => ψ (merge y x_aux)) =
              fun y => applyGate ((edges σ L d).get k) (U_G ⟨k, hkG⟩) ψ (merge y x_aux) :=
            funext hone
          rw [hfun]
          exact ih hksG _ x_act x_aux
      funext x_act x_aux
      have hlist_match : ((List.finRange gList_act.length).map fun j =>
          ((gList_act.get j).1, (gList_act.get j).2, U_G (eG.symm j))) =
          gList_all.attach.map fun (k : {x // x ∈ gList_all}) =>
            have hact := hk_endpoints_act k.1 ((hg_mem_iff k.1).mp k.2)
            ((⟨((edges σ L d).get k.1).1, hact.1⟩ : V_act),
             (⟨((edges σ L d).get k.1).2, hact.2⟩ : V_act),
              U_G ⟨k.1, (hg_mem_iff k.1).mp k.2⟩) := by
        refine List.ext_getElem (by simp [hgList_act_len]) fun idx h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_attach, List.get_eq_getElem,
          gList_act, eG, Equiv.symm_symm, Equiv.ofBijective_apply, fG]
        rfl
      unfold applyPrefixAux applyGateListAux
      rw [hlist_match]
      exact hstep gList_all (fun k hk => (hg_mem_iff k).mp hk) (ψ_cond ξ) x_act x_aux
    have hint_eq : ∀ U_G : ↥G_all → Gate EdgeSpace,
        ((innerState (applyG U_G (ψ_cond ξ))
          (applyZ (S.image Subtype.val) (applyG U_G (ψ_cond ξ)))).re) ^ 2 =
        (form (reduced (applyPrefixAux gList_act gList_act.length le_rfl
          (fun idx => U_G (eG.symm idx)) (ψ_act ξ)) (z_act (splitS S).1)) (wordZ (splitS S).2)).re ^ 2 := by
      intro U_G
      rw [hst_eq U_G]
      let d_id_out : Finset {x : Site L // x ∉ V_act_set} :=
        (splitS S).1.image fun w => ⟨w.1, w.2.2⟩
      have hz_eq : z_act (splitS S).1 = fun x_aux =>
          ∏ v ∈ d_id_out, if x_aux v = 1 then (-1 : ℝ) else 1 := by
        funext x_aux
        dsimp only [z_act, d_id_out]
        symm
        exact Finset.prod_image (f := fun v : {x : Site L // x ∉ V_act_set} =>
            if x_aux v = 1 then (-1 : ℝ) else 1)
          fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : {x : Site L // x ∉ V_act_set} → Site L) h)
      have hS_full_eq : ((splitS S).2.image Subtype.val) ∪ (d_id_out.image Subtype.val) =
          S.image Subtype.val := by
        ext x
        simp only [d_id_out, splitS, mem_union, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨v, ⟨a, ha, hav⟩, hvx⟩ | ⟨w, ⟨u, hu, huw⟩, hwx⟩)
          · exact ⟨a, ha, hav.trans hvx⟩
          · exact ⟨⟨u.1, u.2.1⟩, hu, (congrArg Subtype.val huw).trans hwx⟩
        · rintro ⟨a, ha, rfl⟩
          by_cases hv : a.1 ∈ V_act_set
          · exact Or.inl ⟨⟨a.1, hv⟩, ⟨a, ha, rfl⟩, rfl⟩
          · exact Or.inr ⟨⟨a.1, hv⟩, ⟨⟨a.1, a.2, hv⟩, ha, rfl⟩, rfl⟩
      rw [hz_eq, form_reduced_wordZ_eq_innerState V_act_set (applyG U_G (ψ_cond ξ)) (splitS S).2 d_id_out,
        hS_full_eq]
    simp_rw [hint_eq]
    have hmeas_U : Measurable (fun U : Fin gList_act.length → Gate EdgeSpace =>
        (form (reduced (applyPrefixAux gList_act gList_act.length le_rfl U (ψ_act ξ))
          (z_act (splitS S).1)) (wordZ (splitS S).2)).re ^ 2) := by
      have hst_m : ∀ x a, Measurable (fun U : Fin gList_act.length → Gate EdgeSpace =>
          applyPrefixAux gList_act gList_act.length le_rfl U (ψ_act ξ) x a) := by
        suffices ∀ (js : List (Fin gList_act.length)) (x : Config V_act) (a : A_aux),
            Measurable (fun U : Fin gList_act.length → Gate EdgeSpace =>
              applyGateList (js.map fun j => ((gList_act.get j).1, (gList_act.get j).2, U j))
                (fun y => ψ_act ξ y a) x) by
          intro x a; exact this (List.finRange gList_act.length) x a
        intro js
        induction js using List.reverseRecOn with
        | nil => intro x a; exact measurable_const
        | append_singleton js j ih =>
          intro x a
          have hfold : ∀ U : Fin gList_act.length → Gate EdgeSpace,
              applyGateList ((js ++ [j]).map fun i => ((gList_act.get i).1, (gList_act.get i).2, U i))
                (fun y => ψ_act ξ y a) x =
              applyGate (gList_act.get j) (U j)
                (applyGateList (js.map fun i => ((gList_act.get i).1, (gList_act.get i).2, U i))
                  (fun y => ψ_act ξ y a)) x := fun U => by
            simp [applyGateList, List.map_append, List.foldl_append]
          simp_rw [hfold]; unfold applyGate
          have hmeas_g : ∀ (j : Fin gList_act.length) (a b : EdgeSpace),
              Measurable (fun U : Fin gList_act.length → Gate EdgeSpace => (U j).1 a b) := fun j a b => by
            have hc : Continuous (fun U : Fin gList_act.length → Gate EdgeSpace => (U j).1 a b) :=
              (continuous_apply b).comp ((continuous_apply a).comp
                (continuous_subtype_val.comp (continuous_apply j)))
            exact hc.measurable
          exact Finset.measurable_sum _ fun c _ => (hmeas_g j _ c).mul (ih _ a)
      unfold form reduced
      exact (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun x _ =>
        Finset.measurable_sum _ fun y _ =>
          (Finset.measurable_sum _ fun a _ =>
            ((Complex.continuous_conj.measurable.comp (hst_m x a)).mul (hst_m y a)).mul measurable_const).mul
            measurable_const)).pow_const 2
    exact mp_integral_comp hmpG hmeas_U

end
end Paper.ShellCut
