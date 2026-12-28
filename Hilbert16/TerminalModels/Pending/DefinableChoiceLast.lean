import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Interfaces.AnalyticCellRefinement
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinableReducedWritings
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-! # Definable choice in the last coordinate -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set
open Hilbert16.Preparation (Space GloballySubanalytic GloballySubanalyticOn IsAnalyticCell)

/- Proof sketch. Apply `Hilbert16.Blueprint.Packages.analytic_cell_refinement`
with `n + 1`, `M = 1`, `S = ![T]`, `N = 0`: cells `D.cell i` covering
`Space (n + 1)`, each inside `T` or disjoint from it. By `cases` on
`D.analyticCell i` (the `point` constructor is impossible at index `n + 1`),
each cell is a graph `f`, band `f < g`, upper `f <`, lower `< f` or cylinder over
a base cell `B i ⊆ Space n`; put `s i := f`, `(f + g) / 2`, `f + 1`, `f - 1`,
`0`. Then `s i` is definable on `B i` (`GloballySubanalyticOn.add`, `.const`,
`globallySubanalyticOn_const_mul`), `B i` is definable
(`IsAnalyticCell.globallySubanalytic`), and `Fin.snoc p (s i p) ∈ D.cell i` for
`p ∈ B i`. Let `t p := s i p` for the least `i` with `D.cell i ⊆ T` and
`p ∈ B i`, and `0` if there is none; definability by
`GloballySubanalyticOn.of_finite_cover` on the definable pieces
`{p | p ∈ B i ∧ ∀ j < i, ¬ (D.cell j ⊆ T ∧ p ∈ B j)}` (or `ite_univ`
iterated over `Fin count`). If `Fin.snoc p y ∈ T`, its cell `i` meets `T`,
hence lies in `T`, and `p ∈ B i` since `Fin.init (Fin.snoc p y) = p`. -/
private theorem isAnalyticCell_section {n : ℕ} {C : Set (Space (n + 1))}
    (hC : IsAnalyticCell C) :
    ∃ (B : Set (Space n)) (s : Space n → ℝ),
      GloballySubanalytic B ∧
      GloballySubanalyticOn B s ∧
      (∀ p ∈ B, (Fin.snoc p (s p) : Space (n + 1)) ∈ C) ∧
      (∀ z ∈ C, Fin.init z ∈ B) := by
  cases hC with
  | graph hB f hf ha =>
      refine ⟨_, f, hB.globallySubanalytic, hf, ?_, ?_⟩
      · intro p hp
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hp, and_self]
      · intro z hz
        exact hz.1
  | band hB f g hf hg haf hag hlt =>
      have hBdef := hB.globallySubanalytic
      have hfg := hf.add hg hBdef
      have hconst := GloballySubanalyticOn.const hBdef (1 / 2 : ℝ)
      have hs := hfg.mul hconst hBdef
      refine ⟨_, fun p => (f p + g p) * (1 / 2), hBdef, hs, ?_, ?_⟩
      · intro p hp
        have hltp := hlt p hp
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hp, true_and]
        constructor <;> linarith
      · intro z hz
        exact hz.1
  | upperRegion hB f hf ha =>
      have hBdef := hB.globallySubanalytic
      have h1 := GloballySubanalyticOn.const hBdef 1
      have hs := hf.add h1 hBdef
      refine ⟨_, fun p => f p + 1, hBdef, hs, ?_, ?_⟩
      · intro p hp
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hp, true_and]
        linarith
      · intro z hz
        exact hz.1
  | lowerRegion hB f hf ha =>
      have hBdef := hB.globallySubanalytic
      have hneg1 := GloballySubanalyticOn.const hBdef (-1)
      have hs := hf.add hneg1 hBdef
      refine ⟨_, fun p => f p + (-1), hBdef, hs, ?_, ?_⟩
      · intro p hp
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hp, true_and]
        linarith
      · intro z hz
        exact hz.1
  | cylinder hB =>
      have hBdef := hB.globallySubanalytic
      have hs := GloballySubanalyticOn.const hBdef 0
      refine ⟨_, fun _ => 0, hBdef, hs, ?_, ?_⟩
      · intro p hp
        simp only [mem_ofPred_eq, Fin.init_snoc, hp]
      · intro z hz
        exact hz

private theorem piece_globallySubanalytic {n : ℕ} {K : ℕ}
    (D_cell : Fin K → Set (Space (n + 1))) (T : Set (Space (n + 1)))
    (B : Fin K → Set (Space n)) (hB : ∀ j, GloballySubanalytic (B j))
    (i : Fin K) :
    GloballySubanalytic {p : Space n | D_cell i ⊆ T ∧ p ∈ B i ∧ ∀ j : Fin K, j < i → ¬ (D_cell j ⊆ T ∧ p ∈ B j)} := by
  classical
  by_cases hi : D_cell i ⊆ T
  · have heq : {p : Space n | D_cell i ⊆ T ∧ p ∈ B i ∧ ∀ j : Fin K, j < i → ¬ (D_cell j ⊆ T ∧ p ∈ B j)} =
        B i ∩ {p : Space n | ∀ j ∈ Finset.filter (fun j : Fin K => j < i) Finset.univ, ¬ (D_cell j ⊆ T ∧ p ∈ B j)} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, hi, true_and, Finset.mem_filter, Finset.mem_univ]
    rw [heq]
    refine (hB i).inter (GloballySubanalytic.forall_finset _ (fun j _ => ?_))
    by_cases hj : D_cell j ⊆ T
    · have heqj : {p : Space n | ¬ (D_cell j ⊆ T ∧ p ∈ B j)} = (B j)ᶜ := by
        ext p
        simp only [mem_ofPred_eq, hj, true_and, mem_compl_iff]
      rw [heqj]
      exact (hB j).compl
    · have heqj : {p : Space n | ¬ (D_cell j ⊆ T ∧ p ∈ B j)} = univ := by
        ext p
        simp only [mem_ofPred_eq, hj, false_and, not_false_eq_true, mem_univ]
      rw [heqj]
      exact GloballySubanalytic.univ
  · have heq : {p : Space n | D_cell i ⊆ T ∧ p ∈ B i ∧ ∀ j : Fin K, j < i → ¬ (D_cell j ⊆ T ∧ p ∈ B j)} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, hi, false_and, mem_empty_iff_false]
    rw [heq]
    exact GloballySubanalytic.empty

private theorem ite_piece_globallySubanalyticOn {n : ℕ}
    {P : Set (Space n)} (hP : GloballySubanalytic P)
    {B : Set (Space n)} (hPB : P ⊆ B)
    {s : Space n → ℝ} (hs : GloballySubanalyticOn B s)
    [DecidablePred (· ∈ P)] :
    GloballySubanalyticOn univ (fun p => if p ∈ P then s p else 0) := by
  have hP_cyl : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ P} := by
    simpa only [Fin.init_def] using hP.coordinatePreimage Fin.castSucc
  have hPc_cyl : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ Pᶜ} := by
    simpa only [Fin.init_def] using hP.compl.coordinatePreimage Fin.castSucc
  have hG1 : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ P ∧ z (Fin.last n) = s (Fin.init z)} := by
    convert hP_cyl.inter hs using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hzP, hz_eq⟩
      exact ⟨hzP, hPB hzP, hz_eq⟩
    · rintro ⟨hzP, _, hz_eq⟩
      exact ⟨hzP, hz_eq⟩
  have hzero : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ univ ∧ z (Fin.last n) = 0} :=
    GloballySubanalyticOn.const GloballySubanalytic.univ 0
  have hG2 : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ Pᶜ ∧ z (Fin.last n) = 0} := by
    convert hPc_cyl.inter hzero using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, true_and]
  unfold GloballySubanalyticOn
  convert hG1.union hG2 using 1
  ext z
  simp only [mem_ofPred_eq, mem_univ, true_and, mem_union, mem_compl_iff]
  by_cases hz : Fin.init z ∈ P
  · simp [hz]
  · simp [hz]

theorem exists_definable_choice_last {n : ℕ} {T : Set (Space (n + 1))}
    (hT : GloballySubanalytic T) :
    ∃ t : Space n → ℝ, GloballySubanalyticOn univ t ∧
      ∀ (p : Space n) (y : ℝ), (Fin.snoc p y : Space (n + 1)) ∈ T →
        (Fin.snoc p (t p) : Space (n + 1)) ∈ T := by
  classical
  obtain ⟨D, hDT, _⟩ := Hilbert16.Blueprint.Packages.analytic_cell_refinement
    (n + 1) 1 0 (fun _ => T) (fun i => Fin.elim0 i) (fun _ => hT) (fun j => Fin.elim0 j)
  have hcell_T (c : Fin D.count) : D.cell c ⊆ T ∨ Disjoint (D.cell c) T := hDT c 0
  have hsec (c : Fin D.count) := isAnalyticCell_section (D.analyticCell c)
  choose B s hB hs hsnoc hinit using hsec
  let P (i : Fin D.count) : Set (Space n) :=
    {p : Space n | D.cell i ⊆ T ∧ p ∈ B i ∧ ∀ j : Fin D.count, j < i → ¬ (D.cell j ⊆ T ∧ p ∈ B j)}
  have hP (i : Fin D.count) : GloballySubanalytic (P i) :=
    piece_globallySubanalytic D.cell T B hB i
  have hPB (i : Fin D.count) : P i ⊆ B i := fun p hp => hp.2.1
  let g (i : Fin D.count) : Space n → ℝ := fun p => if p ∈ P i then s i p else 0
  have hg (i : Fin D.count) : GloballySubanalyticOn univ (g i) :=
    ite_piece_globallySubanalyticOn (hP i) (hPB i) (hs i)
  let t : Space n → ℝ := fun p => ∑ i : Fin D.count, g i p
  have ht : GloballySubanalyticOn univ t :=
    GloballySubanalyticOn.finset_sum GloballySubanalytic.univ Finset.univ (fun i _ => hg i)
  refine ⟨t, ht, ?_⟩
  intro p y hy
  have hcover := (D.cover (Fin.snoc p y)).mp trivial
  obtain ⟨c, hc⟩ := hcover
  have hcT : D.cell c ⊆ T := by
    rcases hcell_T c with hsub | hdisj
    · exact hsub
    · have hmem : Fin.snoc p y ∈ D.cell c ∩ T := ⟨hc, hy⟩
      exact False.elim (Set.disjoint_iff.mp hdisj hmem)
  have hcB : p ∈ B c := by
    have := hinit c (Fin.snoc p y) hc
    rwa [Fin.init_snoc] at this
  let S : Finset (Fin D.count) :=
    Finset.filter (fun j => D.cell j ⊆ T ∧ p ∈ B j) Finset.univ
  have hSc : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcT, hcB⟩
  have hSne : S.Nonempty := ⟨c, hSc⟩
  let m : Fin D.count := S.min' hSne
  have hmS : m ∈ S := Finset.min'_mem S hSne
  have hmS_prop : D.cell m ⊆ T ∧ p ∈ B m := (Finset.mem_filter.mp hmS).2
  have hmP : p ∈ P m := by
    refine ⟨hmS_prop.1, hmS_prop.2, ?_⟩
    intro j hj hbad
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩
    have := Finset.min'_le S j hjS
    exact (lt_irrefl _) (hj.trans_le this)
  have hg_other (j : Fin D.count) (hj : j ≠ m) : g j p = 0 := by
    dsimp [g]
    split_ifs with hjP
    · exfalso
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjP.1, hjP.2.1⟩
        have := Finset.min'_le S j hjS
        exact (lt_irrefl _) (hlt.trans_le this)
      · exact hjP.2.2 m hgt ⟨hmS_prop.1, hmS_prop.2⟩
    · rfl
  have hg_m : g m p = s m p := by
    dsimp [g]
    simp only [hmP, ite_true]
  have ht_eq : t p = s m p := by
    dsimp [t]
    rw [Fintype.sum_eq_single m (fun j hj => hg_other j hj), hg_m]
  rw [ht_eq]
  exact hmS_prop.1 (hsnoc m p hmS_prop.2)

end Hilbert16.TerminalModels
