import Paper.EmpiricalUnsigned

/-!
# Figure 4. Binary implementation of the complete measured statistic

Normal instructions contain a word in H₀, H₁, S₀, S₁ and controlled-NOT.
Reset instructions have no operator word. The binary implementation starts
with the Z identity in row-major order, propagates its columns and calls
the stamped sweep. Any decoder for the 720 actions gives the same result.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Replay

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.Sampler Paper.Empirical.Suffix
noncomputable section

abbrev Decoder := Generator.Action → List Generator.Op

def Correct (C : Decoder) : Prop :=
  ∀ a, forward (Generator.build (C a)) = a.1

theorem decoder_exists : ∃ C, Correct C :=
  ⟨fun a => (Generator.generated a).choose,representative_forward⟩

variable {V : Type} [DecidableEq V] {L : ℕ}

abbrev Column (V : Type) := (V → F) × (V → F)

def x (i : V) : Column V := (fun j => if j = i then 1 else 0, 0)
def z (i : V) : Column V := (0, fun j => if j = i then 1 else 0)

theorem x_eq (i : V) : Generator.rows (letter i 1) = x i := by
  exact Prod.ext (funext fun j => (letter_rows i j).1) (funext fun j => (letter_rows i j).2.1)

theorem z_eq (i : V) : Generator.rows (letter i 3) = z i := by
  exact Prod.ext (funext fun j => (letter_rows i j).2.2.1)
    (funext fun j => (letter_rows i j).2.2.2)

abbrev Packet (V : Type) := (V × V) × Option (List Generator.Op)

def encode (C : Decoder) (g : Pulse V) : Packet V :=
  (g.edge, if h : g.reset = false then some (C (asAction g.U (g.clifford h))) else none)

def step (M : List (Column V)) (u : Packet V) : List (Column V) :=
  let e := u.1
  match u.2 with
  | some ops =>
    M.map fun c => Generator.replace c e (Generator.applyOps ops (Generator.read c e))
  | none =>
    (M.map fun c => Generator.replace c e (0,0,0,0)) ++ [x e.1,x e.2,z e.1,z e.2]

theorem step_spec {C : Decoder} (hC : Correct C) (M : List (Word V)) (g : Pulse V) :
    step (M.map Generator.rows) (encode C g) = (update M g).map Generator.rows := by
  cases hg : g.reset
  · have he : forward (Generator.build (C (asAction g.U (g.clifford hg)))) = forward g.U :=
      hC _
    rw [encode,dif_pos hg]
    simp only [step,List.map_map,update,hg,Bool.false_eq_true,↓reduceIte]
    congr 1
    funext p
    simp only [Function.comp_apply,frameStep,Generator.rows_writePair,← he,
      Generator.quad_build,Generator.read_rows]
  · rw [encode,dif_neg (show g.reset ≠ false by simp [hg])]
    simp only [step,update,hg,↓reduceIte,
      replaceColumns,fresh,List.map_append,List.map_cons,List.map_nil,x_eq,z_eq,List.map_map]
    congr 2
    funext p
    simp only [Function.comp_apply,clear,Generator.rows_writePair]
    rfl

def ordered (L : ℕ) : List (Word (Site L)) :=
  List.ofFn fun i => letter (rowMajor L i) 3

def initial (L : ℕ) : List (Column (Site L)) :=
  List.ofFn fun i => z (rowMajor L i)

theorem ordered_init : (ordered L).map Generator.rows = initial L := by
  simp [ordered,initial,List.map_ofFn,Function.comp_def,z_eq]

theorem ordered_represents : Represents (Ensemble.start (Site L)) (ordered L) := by
  refine ⟨start_represents.discrete,fun p => ?_⟩
  rw [start_represents.test]
  have hz (i : Site L) : wordZ {i} = letter i 3 := by funext j; simp [wordZ,letter]
  simp only [ordered, seed, List.forall_mem_ofFn_iff,List.forall_mem_map,
    Finset.mem_toList,mem_univ,forall_const,hz]
  exact (rowMajor L).surjective.forall

def execute (qs : List (Packet (Site L))) : List (Column (Site L)) :=
  qs.foldl step (initial L)

theorem execute_spec {C : Decoder} (hC : Correct C) (gs : List (Pulse (Site L))) :
    ∃ M : List (Word (Site L)), Represents (run gs) M ∧
      execute (gs.map (encode C)) = M.map Generator.rows := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨_, ordered_represents, ordered_init.symm⟩
  | append_singleton gs g ih =>
    obtain ⟨M,hM,he⟩ := ih
    have hr : run (gs ++ [g]) = advance (run gs) g := by simp [run]
    refine ⟨update M g,hr.symm ▸ hM.advance g,?_⟩
    rw [List.map_append, List.map_singleton, execute,List.foldl_append,
      List.foldl_cons,List.foldl_nil, ← execute, he, step_spec hC]

/-- X rows submitted for elimination. -/
def measured (N : List (Column V)) : Fin N.length → V → F := fun i => (N.get i).1

theorem measured_span {μ : Ensemble (Site L)} {M : List (Word (Site L))}
    (h : Represents μ M) :
    directions μ.law = Submodule.span F (Set.range (measured (M.map Generator.rows))) := by
  apply directions_eq_span
  intro A
  have ht := h.test (wordZ A)
  rw [Ensemble.coeff_Z] at ht
  simp_rw [wordPhase_Z] at ht
  have hne : walsh μ.law A ≠ 0 ↔ walsh μ.law A ^ 2 = 1 := by
    constructor
    · intro ha
      have hd := h.discrete (wordZ A)
      rw [Ensemble.coeff_Z] at hd
      exact hd.resolve_left (pow_ne_zero _ ha)
    · intro he hz
      rw [hz] at he
      norm_num at he
  rw [hne,ht]
  constructor
  · intro ha i
    have hq := List.get_mem (M.map Generator.rows) i
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hq
    rw [measured, ← he]
    exact ha q hq
  · intro ha q hq
    obtain ⟨i,he⟩ := List.get_of_mem (List.mem_map_of_mem (f := Generator.rows) hq)
    have hh := ha i
    rw [measured,he] at hh
    exact hh

def count (qs : List (Packet (Site L))) (T : Finset (Site L)) (w : ℕ) : ℕ :=
  hits (measured (execute qs)) T w

theorem count_eq {C : Decoder} (hC : Correct C) (gs : List (Pulse (Site L)))
    (T : Finset (Site L)) (w : ℕ) :
    (count (gs.map (encode C)) T w : ℝ) / 2 =
      ∑ i ∈ T, bitError (run gs).law T w i := by
  obtain ⟨M,hM,he⟩ := execute_spec hC gs
  rw [count, he, ← hits_eq, ← measured_span hM,
    rank_sum (run gs).law_nonneg (run gs).law_sum (run_spectrum gs)]

theorem observable_eq {C : Decoder} (hC : Correct C) (gs : List (Pulse (Site L)))
    (S : Finset (Site L)) (w : ℕ) :
    observable gs S w = (count (gs.map (encode C)) (univ \ S) w : ℝ) / 2 := by
  rw [count_eq hC,run_hits]
  rfl

end
end Paper.Empirical.Binary.Replay
