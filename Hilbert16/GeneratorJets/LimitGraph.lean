import Hilbert16.Blueprint.Matching.JetLifts.BoundedGeneratorJetLift
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.GeneratorJets.Assembly
import Hilbert16.GeneratorJets.Compiler
import Hilbert16.GeneratorJets.CoreDefs
import Hilbert16.GeneratorJets.GraphCombinators
import Hilbert16.GeneratorJets.SplitStatements
/-!
# Limit-analytic graph data for bounded terminal generator jets

The assembly needs a regular graph over the stage-2 limit whose equation is
analytic at the limit itself. Direct block evaluations lose analyticity at
boundary corners, so the block equations below are cleared quotients; the
branch, root and value rows match the compiler graph. The base is restricted
to points whose lifts lie in every block quotient neighbourhood, and the
subsequence drops the finitely many earlier points.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology
open ReindexCorner

variable {a n m extra : ℕ} {S : Blueprint.OpenSystem a n m}
  (E : Blueprint.TerminalSystem S) (G : S.Generated extra)
  {sequence : ℕ → Blueprint.Space (a + n + extra)}
  (C : Blueprint.BoundedTerminalJetCorner E G sequence)

open ReindexCorner.AnalyticStage
open ReindexCorner.AnalyticStage.GraphStage

/-- Existence of limit-analytic graph data over the stage-2 limit. -/
def limitGraphStatement : Prop :=
  Nonempty (AssemblyGraphData E G C)

/-- Cleared block equation at one block slot: block value times denominator
minus numerator, using the domain-tracked quotient choice (consistent with
the ambient below). On lifts over the base this vanishes by the block
quotient identity; numerator and denominator are analytic on the
choice's domain. -/
noncomputable def clearedBlockEq (s : BlockIdx E G C)
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) : ℝ :=
  z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z -
    (blockQuotDom E G C s).1.1 z

/-- Block equations over all block slots. -/
noncomputable def limitBlockEq
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (atotV E G C) :=
  fun b =>
    let s := (Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b
    clearedBlockEq E G C s z

/-- Combined limit equation: branch, root and value rows match the compiler
graph; block rows are cleared. -/
noncomputable def limitEquation
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :
    Blueprint.Space (addC_full2 E G C) :=
  Fin.append (eqBranch E G C z)
    (Fin.append (eqRoot E G C z)
      (Fin.append (limitBlockEq E G C z) (eqVal E G C z)))

/-- Quotient identity neighbourhoods for the block slots. -/
noncomputable def blockW : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  ⋂ s : BlockIdx E G C, (blockQuotDom E G C s).1.2.2

private theorem blockW_open : IsOpen (blockW E G C) := by
  classical
  apply isOpen_iInter_of_finite
  intro s
  exact (blockQuotDom_spec E G C s).2.2.2.2.1

private theorem blockW_mem_limFull :
    LimitStage.limFull E G C ∈ blockW E G C := by
  simp only [blockW, Set.mem_iInter]
  intro s
  exact (blockQuotDom_spec E G C s).2.2.2.2.2.1

/-- Stage-2 lifts eventually lie in every block neighbourhood. -/
private theorem blockW_eventually :
    ∀ᶠ q in atTop, liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C q))) ∈ blockW E G C :=
  (liftM_full2_converges_public E G C).eventually
    ((blockW_open E G C).mem_nhds (blockW_mem_limFull E G C))

/-- Analyticity domains for the block slots. -/
noncomputable def blockU : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  ⋂ s : BlockIdx E G C, (blockQuotDom E G C s).2

private theorem blockU_open : IsOpen (blockU E G C) := by
  classical
  apply isOpen_iInter_of_finite
  intro s
  exact (blockQuotDom_spec E G C s).2.2.2.1

private theorem blockU_mem_limFull :
    LimitStage.limFull E G C ∈ blockU E G C := by
  simp only [blockU, Set.mem_iInter]
  intro s
  exact (blockQuotDom_spec E G C s).2.2.1

/-- Stage-2 lifts eventually lie in every block domain. -/
private theorem blockU_eventually :
    ∀ᶠ q in atTop, liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C q))) ∈ blockU E G C :=
  (liftM_full2_converges_public E G C).eventually
    ((blockU_open E G C).mem_nhds (blockU_mem_limFull E G C))

/-- Stage-2 lifts eventually lie in every block neighbourhood and domain. -/
private theorem blockWU_eventually :
    ∀ᶠ q in atTop, liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C q))) ∈
      blockW E G C ∩ blockU E G C :=
  (blockW_eventually E G C).and (blockU_eventually E G C)

/-- Graph ambient for the limit equation: the compiler ambient together with
every block domain and identity neighbourhood. -/
noncomputable def limitAmbient : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  GraphStage.graphAmbient E G C ∩ blockU E G C ∩ blockW E G C

private theorem limitAmbient_open : IsOpen (limitAmbient E G C) := by
  simp only [limitAmbient]
  exact ((graphAmbient_open_public E G C).inter
    (blockU_open E G C)).inter (blockW_open E G C)

private theorem limitAmbient_sub_graphAmbient :
    limitAmbient E G C ⊆ GraphStage.graphAmbient E G C := by
  intro x hx
  simp only [limitAmbient, Set.mem_inter_iff] at hx
  exact hx.1.1

private theorem graphAmbient_sub_branch :
    GraphStage.graphAmbient E G C ⊆ ambientBranch E G C := by
  intro x hx
  simp only [GraphStage.graphAmbient, Set.mem_inter_iff] at hx
  exact hx.1

private theorem graphAmbient_sub_valBall :
    GraphStage.graphAmbient E G C ⊆ ambientValBall E G C := by
  intro x hx
  simp only [GraphStage.graphAmbient, Set.mem_inter_iff] at hx
  exact hx.2.2.1

private theorem limitAmbient_sub_blockU (s : BlockIdx E G C) :
    limitAmbient E G C ⊆ (blockQuotDom E G C s).2 := by
  intro x hx
  simp only [limitAmbient, Set.mem_inter_iff] at hx
  simp only [blockU, Set.mem_iInter] at hx
  exact (hx.1.2) s

/-- Denominators are continuous on the limit ambient. -/
private theorem limitDen_continuousOn (s : BlockIdx E G C) :
    ContinuousOn ((blockQuotDom E G C s).1.2.1) (limitAmbient E G C) :=
  (((blockQuotDom_spec E G C s).2.1).mono
    (limitAmbient_sub_blockU E G C s)).continuousOn

/-- Nonvanishing-denominator sets inside the limit ambient. -/
noncomputable def denNonzero (s : BlockIdx E G C) : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  { z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) |
    z ∈ limitAmbient E G C ∧ (blockQuotDom E G C s).1.2.1 z ≠ 0 }

private theorem denNonzero_open (s : BlockIdx E G C) :
    IsOpen (denNonzero E G C s) := by
  have hopen0 : IsOpen { y : ℝ | y ≠ 0 } := by
    have heq : { y : ℝ | y ≠ 0 } = Set.Iio (0 : ℝ) ∪ Set.Ioi 0 := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        ne_eq]
      constructor
      · intro h
        exact lt_or_gt_of_ne h
      · intro h
        rcases h with h | h
        · exact ne_of_lt h
        · exact ne_of_gt h
    rw [heq]
    exact isOpen_Iio.union isOpen_Ioi
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hmem : z ∈ limitAmbient E G C ∧
      (blockQuotDom E G C s).1.2.1 z ≠ 0 := hz
  obtain ⟨hzAmb, hne⟩ := hmem
  have hcont : ContinuousAt ((blockQuotDom E G C s).1.2.1) z := by
    have hco := limitDen_continuousOn E G C s z hzAmb
    have hnhds : limitAmbient E G C ∈ nhds z :=
      (limitAmbient_open E G C).mem_nhds hzAmb
    have heq : nhdsWithin z (limitAmbient E G C) = nhds z :=
      nhdsWithin_eq_nhds.mpr hnhds
    have hcw : Tendsto ((blockQuotDom E G C s).1.2.1)
        (nhdsWithin z (limitAmbient E G C))
        (nhds ((blockQuotDom E G C s).1.2.1 z)) := hco
    rw [heq] at hcw
    exact hcw
  have hpre : ((blockQuotDom E G C s).1.2.1) ⁻¹' { y : ℝ | y ≠ 0 } ∈ nhds z :=
    hcont.preimage_mem_nhds (hopen0.mem_nhds hne)
  have hamb : limitAmbient E G C ∈ nhds z :=
    (limitAmbient_open E G C).mem_nhds hzAmb
  apply Filter.mem_of_superset (Filter.inter_mem hpre hamb)
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  exact ⟨hw2, hw1⟩

/-- Nonvanishing ambient: the limit ambient with every denominator nonzero. -/
noncomputable def limitAmbientNZ : Set
    (Blueprint.Space ((a + n + extra) + addC_full2 E G C)) :=
  limitAmbient E G C ∩ ⋂ s : BlockIdx E G C, denNonzero E G C s

private theorem limitAmbientNZ_open : IsOpen (limitAmbientNZ E G C) := by
  classical
  exact (limitAmbient_open E G C).inter
    (isOpen_iInter_of_finite fun s => denNonzero_open E G C s)

/-- Dropped prefix length: all later lifts lie in every block neighbourhood
and domain. -/
noncomputable def limitN : ℕ :=
  Classical.choose (Filter.eventually_atTop.mp (blockWU_eventually E G C))

private theorem limitN_spec (r : ℕ) (hr : limitN E G C ≤ r) :
    liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C r))) ∈
      blockW E G C ∩ blockU E G C :=
  Classical.choose_spec (Filter.eventually_atTop.mp (blockWU_eventually E G C)) r hr

/-- Restricted base: base points whose lifts lie in every block neighbourhood
and domain. -/
noncomputable def limitBase : Set (Blueprint.Space (a + n + extra)) :=
  (⋂ s : BlockIdx E G C,
    (((fun x : Blueprint.Space (a + n + extra) => liftM_full2 E G C x) ⁻¹'
      (blockQuotDom E G C s).1.2.2) ∩
     (((fun x : Blueprint.Space (a + n + extra) => liftM_full2 E G C x) ⁻¹'
      (blockQuotDom E G C s).2) ∩
      GraphStage.graphBase E G C))) ∩
    GraphStage.graphBase E G C

/-- Stage-2 lifts are continuous on the graph base. -/
private theorem liftM_full2_continuousOn :
    ContinuousOn (liftM_full2 E G C) (GraphStage.graphBase E G C) := by
  rw [continuousOn_pi]
  intro i
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (addC_full2 E G C),
      finSumFinEquiv t = i :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl j =>
      have hi : i = Fin.castAdd (addC_full2 E G C) j := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hi]
      have hfun : (fun x : Blueprint.Space (a + n + extra) =>
          liftM_full2 E G C x (Fin.castAdd (addC_full2 E G C) j)) =
          (fun x : Blueprint.Space (a + n + extra) => x j) := by
        funext x
        simp only [liftM_full2, Fin.append_left]
      rw [hfun]
      exact (continuous_apply j).continuousOn
  | inr k =>
      have hi : i = Fin.natAdd (a + n + extra) k := by
        rw [← ht]
        exact finSumFinEquiv_apply_right _
      rw [hi]
      have hfun : (fun x : Blueprint.Space (a + n + extra) =>
          liftM_full2 E G C x (Fin.natAdd (a + n + extra) k)) =
          (fun x : Blueprint.Space (a + n + extra) =>
            GraphStage.graphBranch E G C x k) := by
        funext x
        simp only [liftM_full2, GraphStage.graphBranch, Fin.append_right]
      rw [hfun]
      have hcomp : ContinuousOn
          ((fun y : Blueprint.Space (addC_full2 E G C) => y k) ∘
            (GraphStage.graphBranch E G C))
          (GraphStage.graphBase E G C) :=
        (continuous_apply k).continuousOn.comp
          (graphBranch_analyticOnNhd_public E G C).continuousOn
          (fun x _ => Set.mem_univ _)
      simpa [Function.comp_def] using hcomp

/-- Preimage intersected with an open continuous-on domain is open. -/
private theorem preimage_inter_open' {D D' : ℕ}
    (f : Blueprint.Space D → Blueprint.Space D')
    (s : Set (Blueprint.Space D)) (U : Set (Blueprint.Space D'))
    (hs : IsOpen s) (hf : ContinuousOn f s) (hU : IsOpen U) :
    IsOpen (f ⁻¹' U ∩ s) := by
  have hcont : ∀ x ∈ f ⁻¹' U ∩ s, ContinuousAt f x := by
    intro x hx
    have hx' : x ∈ f ⁻¹' U ∧ x ∈ s := hx
    obtain ⟨hxU, hxs⟩ := hx'
    have hcw : Tendsto f (nhdsWithin x s) (nhds (f x)) := hf x hxs
    have hnhds : s ∈ nhds x := hs.mem_nhds hxs
    have heq : nhdsWithin x s = nhds x := nhdsWithin_eq_nhds.mpr hnhds
    rw [heq] at hcw
    exact hcw
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : x ∈ f ⁻¹' U ∧ x ∈ s := hx
  obtain ⟨hxU, hxs⟩ := hx'
  have hmemU : f x ∈ U := hxU
  exact Filter.inter_mem ((hcont x hx).preimage_mem_nhds (hU.mem_nhds hmemU))
    (hs.mem_nhds hxs)

/-- The restricted base is open. -/
private theorem limitBase_open : IsOpen (limitBase E G C) := by
  classical
  simp only [limitBase]
  apply IsOpen.inter _ (graphBase_open_public E G C)
  apply isOpen_iInter_of_finite
  intro s
  have hinner : IsOpen
      (((fun x : Blueprint.Space (a + n + extra) => liftM_full2 E G C x) ⁻¹'
        (blockQuotDom E G C s).2) ∩
        GraphStage.graphBase E G C) :=
    preimage_inter_open' _ _ _
      (graphBase_open_public E G C) (liftM_full2_continuousOn E G C)
      (blockQuotDom_spec E G C s).2.2.2.1
  have hcont : ContinuousOn (fun x : Blueprint.Space (a + n + extra) =>
      liftM_full2 E G C x)
      (((fun x : Blueprint.Space (a + n + extra) => liftM_full2 E G C x) ⁻¹'
        (blockQuotDom E G C s).2) ∩
        GraphStage.graphBase E G C) :=
    (liftM_full2_continuousOn E G C).mono (Set.inter_subset_right)
  exact preimage_inter_open' _ _ _ hinner hcont
    (blockQuotDom_spec E G C s).2.2.2.2.1

/-- Membership in the restricted base. -/
private theorem limitBase_mem {x : Blueprint.Space (a + n + extra)} :
    x ∈ limitBase E G C ↔ x ∈ GraphStage.graphBase E G C ∧
      (∀ s : BlockIdx E G C, liftM_full2 E G C x ∈
        (blockQuotDom E G C s).1.2.2) ∧
      ∀ s : BlockIdx E G C, liftM_full2 E G C x ∈
        (blockQuotDom E G C s).2 := by
  constructor
  · intro h
    simp only [limitBase, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage] at h
    exact ⟨h.2, fun s => (h.1 s).1, fun s => (h.1 s).2.1⟩
  · intro h
    simp only [limitBase, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨?_, h.1⟩
    intro s
    exact ⟨h.2.1 s, h.2.2 s, h.1⟩

/-- Restricted lifts lie in the nonvanishing ambient. -/
private theorem lift_mem_limitAmbientNZ (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ limitBase E G C) :
    liftM_full2 E G C x ∈ limitAmbientNZ E G C := by
  have hmem := (limitBase_mem E G C).mp hx
  have hM : ReindexCorner.JetReduction.BaseM E G C x :=
    graphBase_mem_public E G C x hmem.1
  have hG : liftM_full2 E G C x ∈ GraphStage.graphAmbient E G C :=
    liftM_mem_graphAmbient_public E G C x hM
  have hU : liftM_full2 E G C x ∈ blockU E G C := by
    simp only [blockU, Set.mem_iInter]
    intro s
    exact hmem.2.2 s
  have hW : liftM_full2 E G C x ∈ blockW E G C := by
    simp only [blockW, Set.mem_iInter]
    intro s
    exact hmem.2.1 s
  have hamb : liftM_full2 E G C x ∈ limitAmbient E G C := by
    simp only [limitAmbient, Set.mem_inter_iff]
    exact ⟨⟨hG, hU⟩, hW⟩
  have hD : ∀ s : BlockIdx E G C,
      liftM_full2 E G C x ∈ denNonzero E G C s := by
    intro s
    show liftM_full2 E G C x ∈ limitAmbient E G C ∧
      (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x) ≠ 0
    have hne : (blockQuotDom E G C s).1.2.1 (liftM_full2 E G C x) ≠ 0 :=
      ((blockQuotDom_spec E G C s).2.2.2.2.2.2.1 x hM (hmem.2.1 s)).2
    exact ⟨hamb, hne⟩
  simp only [limitAmbientNZ, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨hamb, hD⟩

/-- Tail subsequence dropping the finitely many early points. -/
noncomputable def limitSubsequence : ℕ → ℕ :=
  fun q => C.subsequence (LimitStage.limPhi E G C (q + limitN E G C))

private theorem limitSubsequence_mono : StrictMono (limitSubsequence E G C) := by
  intro a b hab
  exact C.strictMono (limPhi_mono_public E G C (by omega))

/-- Tail points lie in the restricted base. -/
private theorem limitAdmissible (q : ℕ) :
    sequence (limitSubsequence E G C q) ∈ limitBase E G C := by
  have hM : ReindexCorner.JetReduction.BaseM E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)))) :=
    seqBaseM_public E G C (LimitStage.limPhi E G C (q + limitN E G C))
  have hbase : sequence
      (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C))) ∈
      GraphStage.graphBase E G C :=
    hM
  have hWU : liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)))) ∈
      blockW E G C ∩ blockU E G C := by
    have hmem := limitN_spec E G C (q + limitN E G C) (by omega)
    exact hmem
  have hspl : liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)))) ∈
      blockW E G C ∧
      liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)))) ∈
      blockU E G C := by
    simpa only [Set.mem_inter_iff] using hWU
  have hW : ∀ s : BlockIdx E G C, liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)))) ∈
      (blockQuotDom E G C s).1.2.2 := by
    intro s
    have hmem : liftM_full2 E G C _ ∈ blockW E G C := hspl.1
    simp only [blockW, Set.mem_iInter] at hmem
    exact hmem s
  have hU : ∀ s : BlockIdx E G C, liftM_full2 E G C
      (sequence (C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)))) ∈
      (blockQuotDom E G C s).2 := by
    intro s
    have hmem : liftM_full2 E G C _ ∈ blockU E G C := hspl.2
    simp only [blockU, Set.mem_iInter] at hmem
    exact hmem s
  have heq : limitSubsequence E G C q =
      C.subsequence (LimitStage.limPhi E G C (q + limitN E G C)) := rfl
  rw [heq]
  exact (limitBase_mem E G C).mpr ⟨hbase, hW, hU⟩

/-- Lifts agree with the full lift through the reused branch. -/
private theorem limitBranch_lift (x : Blueprint.Space (a + n + extra)) :
    Fin.append x (GraphStage.graphBranch E G C x) = liftM_full2 E G C x :=
  rfl

/-- Tail lifts converge to the full limit. -/
private theorem limitConverges :
    Tendsto (fun q => Fin.append (sequence (limitSubsequence E G C q))
      (GraphStage.graphBranch E G C (sequence (limitSubsequence E G C q))))
      atTop (nhds (LimitStage.limFull E G C)) := by
  have htail : Tendsto (fun q : ℕ => q + limitN E G C) atTop atTop := by
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hs
    exact Filter.mem_atTop_sets.mpr ⟨a, fun q hq => ha (q + limitN E G C) (by omega)⟩
  have hcomp := (liftM_full2_converges_public E G C).comp htail
  simp only [limitBranch_lift, limitSubsequence]
  exact hcomp

/-- The limit equation vanishes at restricted lifts. -/
private theorem limitEquation_tied (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ limitBase E G C) :
    limitEquation E G C (Fin.append x (GraphStage.graphBranch E G C x)) = 0 := by
  have hmem := (limitBase_mem E G C).mp hx
  have hM : ReindexCorner.JetReduction.BaseM E G C x :=
    graphBase_mem_public E G C x hmem.1
  have hlift : Fin.append x (GraphStage.graphBranch E G C x) =
      liftM_full2 E G C x :=
    limitBranch_lift E G C x
  rw [hlift]
  funext i
  refine Fin.addCases (fun b => ?_) (fun r => ?_) i
  · have heq : limitEquation E G C (liftM_full2 E G C x)
        (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b) =
        eqBranch E G C (liftM_full2 E G C x) b := by
      simp only [limitEquation, Fin.append_left]
    rw [heq]
    simpa using congrFun (eqBranch_tied_public E G C x hM) b
  · refine Fin.addCases (fun k => ?_) (fun s => ?_) r
    · have heq : limitEquation E G C (liftM_full2 E G C x)
          (Fin.natAdd (branchAdded E G C)
            (Fin.castAdd (atotV E G C + vtot E G C) k)) =
          eqRoot E G C (liftM_full2 E G C x) k := by
        simp only [limitEquation, Fin.append_right, Fin.append_left]
      rw [heq]
      simpa using congrFun (eqRoot_tied_public E G C x hM) k
    · refine Fin.addCases (fun b => ?_) (fun t => ?_) s
      · have heq : limitEquation E G C (liftM_full2 E G C x)
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) =
            limitBlockEq E G C (liftM_full2 E G C x) b := by
          simp only [limitEquation, Fin.append_right, Fin.append_right,
            Fin.append_left]
        rw [heq]
        obtain ⟨s, hb⟩ := (Fintype.equivFin
          (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
        have hs : (Fintype.equivFin
            (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
          rw [← hb, Equiv.symm_apply_apply]
        have hred : limitBlockEq E G C (liftM_full2 E G C x) b =
            clearedBlockEq E G C s (liftM_full2 E G C x) := by
          simp only [limitBlockEq, hs]
        rw [hred]
        have hW : liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2 :=
          hmem.2.1 s
        obtain ⟨hEq, hne⟩ :=
          (blockQuotDom_spec E G C s).2.2.2.2.2.2.1 x hM hW
        have hblock : (liftM_full2 E G C x) (posBlock E G C s) =
            (valArgV E G C s.1 s.2).eval (RpowElim.liftM_rpow E G C x) := by
          rw [liftM_posBlock_public, analyticValsV_block_public]
        simp only [clearedBlockEq]
        rw [hblock, hEq, div_mul_cancel₀ _ hne]
        exact sub_self _
      · have heq : limitEquation E G C (liftM_full2 E G C x)
            (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t))) =
            eqVal E G C (liftM_full2 E G C x) t := by
          simp only [limitEquation, Fin.append_right, Fin.append_right,
            Fin.append_right]
        rw [heq]
        simpa using congrFun (eqVal_tied_public E G C x hM) t

/-- The limit equation is analytic at the stage-2 limit. -/
private theorem limitEquation_analyticAt :
    AnalyticAt ℝ (limitEquation E G C) (LimitStage.limFull E G C) := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun b => ?_) (fun r => ?_) i
  · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        eqBranch E G C z b) (LimitStage.limFull E G C) :=
      analyticAt_pi_iff.mp (eqBranch_analyticAt_limFull_public E G C) b
    have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        limitEquation E G C z (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqBranch E G C z b) := by
      funext z
      simp only [limitEquation, Fin.append_left]
    rw [heq]
    exact h
  · refine Fin.addCases (fun k => ?_) (fun s => ?_) r
    · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          eqRoot E G C z k) (LimitStage.limFull E G C) :=
          analyticAt_pi_iff.mp (eqRoot_analyticAt_limFull_public E G C) k
      have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          limitEquation E G C z (Fin.natAdd (branchAdded E G C)
            (Fin.castAdd (atotV E G C + vtot E G C) k))) =
          (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            eqRoot E G C z k) := by
        funext z
        simp only [limitEquation, Fin.append_right, Fin.append_left]
      rw [heq]
      exact h
    · refine Fin.addCases (fun b => ?_) (fun t => ?_) s
      · obtain ⟨s, hb⟩ := (Fintype.equivFin
          (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
        have hs : (Fintype.equivFin
            (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
          rw [← hb, Equiv.symm_apply_apply]
        have hfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            limitBlockEq E G C z b) =
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z -
                (blockQuotDom E G C s).1.1 z) := by
          funext z
          simp only [limitBlockEq, hs, clearedBlockEq]
        have hproj : AnalyticAt ℝ
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              z (posBlock E G C s))
            (LimitStage.limFull E G C) :=
          (ContinuousLinearMap.proj (posBlock E G C s) :
            Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticAt _
        have hden : AnalyticAt ℝ (blockQuotDom E G C s).1.2.1
            (LimitStage.limFull E G C) :=
          (blockQuotDom_spec E G C s).2.1 _ (blockQuotDom_spec E G C s).2.2.1
        have hnum : AnalyticAt ℝ (blockQuotDom E G C s).1.1
            (LimitStage.limFull E G C) :=
          (blockQuotDom_spec E G C s).1 _ (blockQuotDom_spec E G C s).2.2.1
        have hmul : AnalyticAt ℝ
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z)
            (LimitStage.limFull E G C) :=
          hproj.mul hden
        have hsub : AnalyticAt ℝ
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z -
                (blockQuotDom E G C s).1.1 z)
            (LimitStage.limFull E G C) :=
          hmul.sub hnum
        have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            limitEquation E G C z (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              limitBlockEq E G C z b) := by
          funext z
          simp only [limitEquation, Fin.append_right, Fin.append_right,
            Fin.append_left]
        rw [heq, hfun]
        exact hsub
      · have h : AnalyticAt ℝ (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            eqVal E G C z t) (LimitStage.limFull E G C) :=
          analyticAt_pi_iff.mp (eqVal_analyticAt_limFull_public E G C) t
        have heq : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
            limitEquation E G C z (Fin.natAdd (branchAdded E G C)
              (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))) =
            (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
              eqVal E G C z t) := by
          funext z
          simp only [limitEquation, Fin.append_right, Fin.append_right,
            Fin.append_right]
        rw [heq]
        exact h

/-- The limit equation is analytic on the limit ambient: branch, root and
value rows restrict the compiler amenable parts, block rows restrict the
quotient domains. -/
private theorem limitEquation_analyticOnNhd :
    AnalyticOnNhd ℝ (limitEquation E G C) (limitAmbient E G C) := by
  have sBr : limitAmbient E G C ⊆ ambientBranch E G C :=
    (limitAmbient_sub_graphAmbient E G C).trans
      (graphAmbient_sub_branch E G C)
  have sVl : limitAmbient E G C ⊆ ambientValBall E G C :=
    (limitAmbient_sub_graphAmbient E G C).trans
      (graphAmbient_sub_valBall E G C)
  have hBr : AnalyticOnNhd ℝ (eqBranch E G C) (limitAmbient E G C) :=
    (eqBranch_analyticOnNhd_public E G C).mono sBr
  have hRt : AnalyticOnNhd ℝ (eqRoot E G C) (limitAmbient E G C) :=
    (eqRoot_analyticOnNhd_public E G C).mono (Set.subset_univ _)
  have hBl : AnalyticOnNhd ℝ (limitBlockEq E G C) (limitAmbient E G C) := by
    apply AnalyticOnNhd.pi
    intro b
    obtain ⟨s, hb⟩ := (Fintype.equivFin
      (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
    have hs : (Fintype.equivFin
        (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
      rw [← hb, Equiv.symm_apply_apply]
    have hfun : (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
        limitBlockEq E G C z b) =
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z -
            (blockQuotDom E G C s).1.1 z) := by
      funext z
      simp only [limitBlockEq, hs, clearedBlockEq]
    rw [hfun]
    have hsub : limitAmbient E G C ⊆ (blockQuotDom E G C s).2 :=
      limitAmbient_sub_blockU E G C s
    have hnum : AnalyticOnNhd ℝ (blockQuotDom E G C s).1.1
        (limitAmbient E G C) :=
      ((blockQuotDom_spec E G C s).1).mono hsub
    have hden : AnalyticOnNhd ℝ (blockQuotDom E G C s).1.2.1
        (limitAmbient E G C) :=
      ((blockQuotDom_spec E G C s).2.1).mono hsub
    have hproj : AnalyticOnNhd ℝ
        (fun z : Blueprint.Space ((a + n + extra) + addC_full2 E G C) =>
          z (posBlock E G C s)) (limitAmbient E G C) :=
      (ContinuousLinearMap.proj (posBlock E G C s) :
        Blueprint.Space ((a + n + extra) + addC_full2 E G C) →L[ℝ] ℝ).analyticOnNhd _
    exact (hproj.mul hden).sub hnum
  have hVl : AnalyticOnNhd ℝ (eqVal E G C) (limitAmbient E G C) :=
    (eqVal_analyticOnNhd_public E G C).mono sVl
  have hall := analyticOnNhd_append hBr
    (analyticOnNhd_append hRt (analyticOnNhd_append hBl hVl))
  exact hall

/-- Analytic-node depth of a block slot. -/
noncomputable def blockDepth (s : BlockIdx E G C) : ℕ :=
  valDepth E G C s.1

/-- Maximal block depth (finite index for the nilpotent coupling). -/
noncomputable def blockDepthMax : ℕ :=
  Finset.univ.sup (blockDepth E G C)

/-- Branch part of a limit zero. -/
private theorem limitZero_branch (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : limitEquation E G C (Fin.append x y) = 0) :
    eqBranch E G C (Fin.append x y) = 0 := by
  funext b
  have h := congrFun hzero
    (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)
  simp only [limitEquation, Fin.append_left, Pi.zero_apply] at h
  exact h

/-- Root part of a limit zero. -/
private theorem limitZero_root (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : limitEquation E G C (Fin.append x y) = 0) :
    eqRoot E G C (Fin.append x y) = 0 := by
  funext k
  have h := congrFun hzero (Fin.natAdd (branchAdded E G C)
    (Fin.castAdd (atotV E G C + vtot E G C) k))
  simp only [limitEquation, Pi.zero_apply] at h
  rw [Fin.append_right, Fin.append_left] at h
  exact h

/-- Block part of a limit zero. -/
private theorem limitZero_block (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : limitEquation E G C (Fin.append x y) = 0) :
    limitBlockEq E G C (Fin.append x y) = 0 := by
  funext b
  have h := congrFun hzero (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))
  simp only [limitEquation, Pi.zero_apply] at h
  rw [Fin.append_right, Fin.append_right, Fin.append_left] at h
  exact h

/-- Value part of a limit zero. -/
private theorem limitZero_val (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : limitEquation E G C (Fin.append x y) = 0) :
    eqVal E G C (Fin.append x y) = 0 := by
  funext b
  have h := congrFun hzero (Fin.natAdd (branchAdded E G C)
    (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) b)))
  simp only [limitEquation, Pi.zero_apply] at h
  rw [Fin.append_right, Fin.append_right, Fin.append_right] at h
  exact h

/-- Cleared equation at one block slot vanishes at a limit zero. -/
private theorem limitZero_cleared (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hzero : limitEquation E G C (Fin.append x y) = 0)
    (s : BlockIdx E G C) :
    clearedBlockEq E G C s (Fin.append x y) = 0 := by
  have hBl := limitZero_block E G C x y hzero
  have h := congrFun hBl
    ((Fintype.equivFin (Σ v : ValIdx E G C, Fin (arityV E G C v))) s)
  simp only [limitBlockEq, Equiv.symm_apply_apply, Pi.zero_apply] at h
  exact h

/-- Value equation at one value slot vanishes at a limit zero. -/
private theorem limitValAt_zero (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hV0 : eqVal E G C (Fin.append x y) = 0) (v : ValIdx E G C) :
    eqValAt E G C v (Fin.append x y) = 0 := by
  have hval : eqVal E G C (Fin.append x y)
      ((Fintype.equivFin (ValIdx E G C)) v) =
      eqValAt E G C v (Fin.append x y) := by
    have heq : (Fintype.equivFin (ValIdx E G C)).symm
        ((Fintype.equivFin (ValIdx E G C)) v) = v :=
      Equiv.symm_apply_apply _ _
    simp only [eqVal, heq]
  rw [← hval]
  exact congrFun hV0 _

/-- Lifts expose branch tuples at branch positions. -/
private theorem liftM_take_branch (x : Blueprint.Space (a + n + extra))
    (b : Fin (branchAdded E G C)) :
    liftM_full2 E G C x (Fin.natAdd (a + n + extra)
      (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
      branchTuple E G C x b := by
  simp only [liftM_full2, Fin.append_right, Fin.append_left]

/-- Lifts expose root values at root positions. -/
private theorem liftM_take_root (x : Blueprint.Space (a + n + extra))
    (k : Fin (RpowElim.rd E G C)) :
    liftM_full2 E G C x (Fin.natAdd (a + n + extra)
      (Fin.natAdd (branchAdded E G C)
        (Fin.castAdd (atotV E G C + vtot E G C) k))) =
      RpowElim.rootVals E G C x k := by
  simp only [liftM_full2, Fin.append_right, Fin.append_right, Fin.append_left]

/-- Lifts expose analytic-argument values at value positions. -/
private theorem liftM_take_val (x : Blueprint.Space (a + n + extra))
    (v : ValIdx E G C) :
    liftM_full2 E G C x (posVal E G C v) =
      valVals E G C x (valSlot E G C v) := by
  have hpos : posVal E G C v =
      Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C)
          (Fin.natAdd (atotV E G C) (valSlot E G C v)))) := rfl
  rw [hpos, liftM_full2, Fin.append_right, Fin.append_right,
    Fin.append_right, Fin.append_right]

/-- A limit zero and the stage-2 lift agree on the embedded range, once
branch and root tails are pinned. -/
private theorem limitLift_emb_agree (x : Blueprint.Space (a + n + extra))
    (y : Blueprint.Space (addC_full2 E G C))
    (hBranch : (fun b : Fin (branchAdded E G C) =>
      y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
      branchTuple E G C x)
    (hRoot : (fun k : Fin (RpowElim.rd E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k))) =
      RpowElim.rootVals E G C x)
    (j : Fin ((a + n + extra) + addC_full2 E G C))
    (hj : j ∈ embRangeFin E G C) :
    (Fin.append x y) j = liftM_full2 E G C x j := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨t, ht⟩ : ∃ t : Fin (a + n + extra) ⊕ Fin (RpowElim.addC_rpow E G C),
      finSumFinEquiv t = s :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  cases t with
  | inl i =>
      have hs : s = Fin.castAdd (RpowElim.addC_rpow E G C) i := by
        rw [← ht]
        exact finSumFinEquiv_apply_left _
      rw [hs, embRpowFull2_inl, Fin.append_left, liftM_full2, Fin.append_left]
  | inr e =>
      obtain ⟨u, hu⟩ : ∃ u : Fin (branchAdded E G C) ⊕ Fin (RpowElim.rd E G C),
          finSumFinEquiv u = e :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      cases u with
      | inl b =>
          have he : e = Fin.castAdd (RpowElim.rd E G C) b := by
            rw [← hu]
            exact finSumFinEquiv_apply_left _
          have hs : s = Fin.natAdd (a + n + extra) e := by
            rw [← ht]
            exact finSumFinEquiv_apply_right _
          rw [hs, embRpowFull2_inr, he, embRpowExtra2_inl]
          have hz : (Fin.append x y) (Fin.natAdd (a + n + extra)
              (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
              branchTuple E G C x b := by
            rw [Fin.append_right]
            exact congrFun hBranch b
          rw [hz, liftM_take_branch]
      | inr k =>
          have he : e = Fin.natAdd (branchAdded E G C) k := by
            rw [← hu]
            exact finSumFinEquiv_apply_right _
          have hs : s = Fin.natAdd (a + n + extra) e := by
            rw [← ht]
            exact finSumFinEquiv_apply_right _
          rw [hs, embRpowFull2_inr, he, embRpowExtra2_inr]
          have hz : (Fin.append x y) (Fin.natAdd (a + n + extra)
              (Fin.natAdd (branchAdded E G C)
                (Fin.castAdd (atotV E G C + vtot E G C) k))) =
              RpowElim.rootVals E G C x k := by
            rw [Fin.append_right]
            exact congrFun hRoot k
          rw [hz, liftM_take_root]

/-- One cleared block equation pins the block coordinate, when numerators
and denominators agree with the lift on embedded and deeper coordinates. -/
private theorem limitBlock_step (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (z : Blueprint.Space ((a + n + extra) + addC_full2 E G C))
    (s : BlockIdx E G C)
    (hW : liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2)
    (hz0 : clearedBlockEq E G C s z = 0)
    (hne : (blockQuotDom E G C s).1.2.1 z ≠ 0)
    (hagree : ∀ j ∈ embRangeFin E G C ∪ deepValFin E G C (blockDepth E G C s),
      z j = liftM_full2 E G C x j) :
    z (posBlock E G C s) = liftM_full2 E G C x (posBlock E G C s) := by
  obtain ⟨hEq, _⟩ := (blockQuotDom_spec E G C s).2.2.2.2.2.2.1 x hM hW
  obtain ⟨hnum, hden⟩ := (blockQuotDom_spec E G C s).2.2.2.2.2.2.2 z
    (liftM_full2 E G C x) (fun j hj => hagree j hj)
  have hmul : z (posBlock E G C s) * (blockQuotDom E G C s).1.2.1 z =
      (blockQuotDom E G C s).1.1 z := by
    have h0 := hz0
    simp only [clearedBlockEq] at h0
    exact sub_eq_zero.mp h0
  have hdiv : z (posBlock E G C s) =
      (blockQuotDom E G C s).1.1 z / (blockQuotDom E G C s).1.2.1 z :=
    (eq_div_iff_mul_eq hne).mpr hmul
  rw [hdiv, hnum, hden, ← hEq, liftM_posBlock_public,
    analyticValsV_block_public]

/-- Blocks agree down to depth `blockDepthMax + 1 - k` (descending fuel).
At each new level, cleared equations resolve through quotient agreement:
embedded coordinates match by branch/root tails, deeper values by the
induction hypothesis via per-value operation agreement. -/
private theorem limitBlocks_downto (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (y : Blueprint.Space (addC_full2 E G C))
    (hBranch : (fun b : Fin (branchAdded E G C) =>
      y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
      branchTuple E G C x)
    (hRoot : (fun k : Fin (RpowElim.rd E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k))) =
      RpowElim.rootVals E G C x)
    (hV0 : eqVal E G C (Fin.append x y) = 0)
    (hNZ : ∀ s : BlockIdx E G C,
      (blockQuotDom E G C s).1.2.1 (Fin.append x y) ≠ 0)
    (hW : ∀ s : BlockIdx E G C,
      liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2)
    (hzero : limitEquation E G C (Fin.append x y) = 0)
    (k : ℕ) : ∀ s : BlockIdx E G C,
      blockDepthMax E G C + 1 - k ≤ blockDepth E G C s →
      (Fin.append x y) (posBlock E G C s) =
        liftM_full2 E G C x (posBlock E G C s) := by
  induction k with
  | zero =>
      intro s hs
      have hle : blockDepth E G C s ≤ blockDepthMax E G C :=
        Finset.le_sup (Finset.mem_univ s)
      omega
  | succ k ih =>
      intro s hs
      by_cases hle : blockDepthMax E G C + 1 - k ≤ blockDepth E G C s
      · exact ih s hle
      · have hkM : k ≤ blockDepthMax E G C := by omega
        have hdeq : blockDepth E G C s = blockDepthMax E G C - k := by omega
        have hV0L := eqVal_tied_public E G C x hM
        have hval : ∀ v' : ValIdx E G C,
            blockDepthMax E G C - k < valDepth E G C v' →
            (Fin.append x y) (posVal E G C v') =
              liftM_full2 E G C x (posVal E G C v') := by
          intro v' hv'
          have hblocksAt : ∀ l : Fin (arityV E G C v'),
              (Fin.append x y) (posBlock E G C ⟨v', l⟩) =
                analyticValsV E G C x (occBlockV E G C v' l) := by
            intro l
            have hds : blockDepthMax E G C + 1 - k ≤
                blockDepth E G C (⟨v', l⟩ : BlockIdx E G C) := by
              show blockDepthMax E G C + 1 - k ≤ valDepth E G C v'
              omega
            have hstep := ih ⟨v', l⟩ hds
            rw [hstep, liftM_posBlock_public]
          have hz0 : eqValAt E G C v' (Fin.append x y) = 0 :=
            limitValAt_zero E G C x y hV0 v'
          have hl0 : eqValAt E G C v' (liftM_full2 E G C x) = 0 := by
            have hval2 : eqVal E G C (liftM_full2 E G C x)
                ((Fintype.equivFin (ValIdx E G C)) v') =
                eqValAt E G C v' (liftM_full2 E G C x) := by
              have heq : (Fintype.equivFin (ValIdx E G C)).symm
                  ((Fintype.equivFin (ValIdx E G C)) v') = v' :=
                Equiv.symm_apply_apply _ _
              simp only [eqVal, heq]
            rw [← hval2]
            exact congrFun hV0L _
          have hpos := uniq_valAt E G C x y v' hz0 hblocksAt
          rw [hpos, ← liftM_take_val]
        have hagree : ∀ j ∈ embRangeFin E G C ∪
            deepValFin E G C (blockDepth E G C s),
            (Fin.append x y) j = liftM_full2 E G C x j := by
          intro j hj
          rcases Finset.mem_union.mp hj with hmem | hmem
          · exact limitLift_emb_agree E G C x y hBranch hRoot j hmem
          · obtain ⟨v', hv'mem, rfl⟩ := Finset.mem_image.mp hmem
            have hlt : blockDepth E G C s < valDepth E G C v' :=
              (Finset.mem_filter.mp hv'mem).2
            exact hval v' (by omega)
        have hz0s := limitZero_cleared E G C x y hzero s
        exact limitBlock_step E G C x hM _ s (hW s) hz0s (hNZ s) hagree

/-- Block take of a limit zero equals the analytic-argument values. -/
private theorem limitBlocksTake (x : Blueprint.Space (a + n + extra))
    (hM : JetReduction.BaseM E G C x)
    (y : Blueprint.Space (addC_full2 E G C))
    (hBranch : (fun b : Fin (branchAdded E G C) =>
      y (Fin.castAdd (RpowElim.rd E G C + (atotV E G C + vtot E G C)) b)) =
      branchTuple E G C x)
    (hRoot : (fun k : Fin (RpowElim.rd E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.castAdd (atotV E G C + vtot E G C) k))) =
      RpowElim.rootVals E G C x)
    (hV0 : eqVal E G C (Fin.append x y) = 0)
    (hNZ : ∀ s : BlockIdx E G C,
      (blockQuotDom E G C s).1.2.1 (Fin.append x y) ≠ 0)
    (hW : ∀ s : BlockIdx E G C,
      liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2)
    (hzero : limitEquation E G C (Fin.append x y) = 0) :
    (fun b : Fin (atotV E G C) => y (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
      analyticValsV E G C x := by
  funext b
  obtain ⟨s, hb⟩ := (Fintype.equivFin
    (Σ v : ValIdx E G C, Fin (arityV E G C v))).surjective b
  have heq : (Fintype.equivFin
      (Σ v : ValIdx E G C, Fin (arityV E G C v))).symm b = s := by
    rw [← hb, Equiv.symm_apply_apply]
  have hocc : occBlockV E G C s.1 s.2 = b := by
    rw [occBlockV_apply]
    have heta : (⟨s.1, s.2⟩ :
        Σ v : ValIdx E G C, Fin (arityV E G C v)) = s := rfl
    rw [heta]
    exact hb
  have hagree := limitBlocks_downto E G C x hM y hBranch hRoot hV0 hNZ hW hzero
    (blockDepthMax E G C + 1) s (by omega)
  have hPB : (Fin.append x y) (posBlock E G C s) =
      y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) := by
    have hpos0 : posBlock E G C s =
        Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C)
            (occBlockV E G C s.1 s.2)))) := rfl
    have hpos : posBlock E G C s =
        Fin.natAdd (a + n + extra) (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) := by
      rw [hpos0, hocc]
    rw [hpos, Fin.append_right]
  show y (Fin.natAdd (branchAdded E G C)
      (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b))) =
      analyticValsV E G C x b
  rw [← hPB, hagree, liftM_posBlock_public, hocc]

/-- The limit Jacobian is bijective on the restricted base. -/
private theorem limitGraph_regular (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ limitBase E G C) :
    Function.Bijective (fderiv ℝ
      (fun y : Blueprint.Space (addC_full2 E G C) =>
        limitEquation E G C (Fin.append x y))
      (GraphStage.graphBranch E G C x)) := by
  have hmem := (limitBase_mem E G C).mp hx
  have hM : JetReduction.BaseM E G C x :=
    graphBase_mem_public E G C x hmem.1
  have hU : ∀ s : BlockIdx E G C,
      liftM_full2 E G C x ∈ (blockQuotDom E G C s).2 :=
    fun s => hmem.2.2 s
  have hW : ∀ s : BlockIdx E G C,
      liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2 :=
    fun s => hmem.2.1 s
  exact limitFullDeriv_bijective_public E G C x hM hU hW

/-- Zeros of the limit equation are unique on the restricted base.
The nonvanishing ambient pins every block value; the remaining chain needs
a depth-ordered agreement argument for nested analytic arguments. -/
private theorem limitGraph_unique (x : Blueprint.Space (a + n + extra))
    (hx : x ∈ limitBase E G C) (y : Blueprint.Space (addC_full2 E G C))
    (hmem : Fin.append x y ∈ limitAmbientNZ E G C)
    (hzero : limitEquation E G C (Fin.append x y) = 0) :
    y = GraphStage.graphBranch E G C x := by
  have hmemBase := (limitBase_mem E G C).mp hx
  have hM : JetReduction.BaseM E G C x :=
    graphBase_mem_public E G C x hmemBase.1
  have hy : Fin.append x y ∈ GraphStage.graphAmbient E G C :=
    limitAmbient_sub_graphAmbient E G C
      (Set.mem_of_mem_inter_left hmem)
  have hB0 := limitZero_branch E G C x y hzero
  have hR0 := limitZero_root E G C x y hzero
  have hV0 := limitZero_val E G C x y hzero
  have hBranch := uniq_takeB E G C x hM y hy hB0
  have hRoot := uniq_takeR E G C x y hy hR0 hBranch
  have hNZ : ∀ s : BlockIdx E G C,
      (blockQuotDom E G C s).1.2.1 (Fin.append x y) ≠ 0 := by
    intro s
    have hI := Set.mem_of_mem_inter_right hmem
    exact (Set.mem_iInter.mp hI s).2
  have hW : ∀ s : BlockIdx E G C,
      liftM_full2 E G C x ∈ (blockQuotDom E G C s).1.2.2 :=
    fun s => hmemBase.2.1 s
  have hBlocks := limitBlocksTake E G C x hM y hBranch hRoot hV0 hNZ hW hzero
  have hVals := uniq_takeV E G C x y hV0 hBlocks
  have hRw : (fun r : Fin (RpowElim.rd E G C + (atotV E G C + vtot E G C)) =>
      y (Fin.natAdd (branchAdded E G C) r)) =
      Fin.append (RpowElim.rootVals E G C x)
        (Fin.append (analyticValsV E G C x) (valVals E G C x)) := by
    have h2 := split2 E G C (fun r => y (Fin.natAdd (branchAdded E G C) r))
    have hR' : (fun k : Fin (RpowElim.rd E G C) =>
        y (Fin.natAdd (branchAdded E G C)
          (Fin.castAdd (atotV E G C + vtot E G C) k))) =
        RpowElim.rootVals E G C x := hRoot
    have hBlV : (fun s : Fin (atotV E G C + vtot E G C) =>
        y (Fin.natAdd (branchAdded E G C)
          (Fin.natAdd (RpowElim.rd E G C) s))) =
        Fin.append (analyticValsV E G C x) (valVals E G C x) := by
      have h3 := split3 E G C (fun s => y (Fin.natAdd (branchAdded E G C)
        (Fin.natAdd (RpowElim.rd E G C) s)))
      have hBl' : (fun b : Fin (atotV E G C) =>
          y (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.castAdd (vtot E G C) b)))) =
          analyticValsV E G C x := hBlocks
      have hV' : (fun t : Fin (vtot E G C) =>
          y (Fin.natAdd (branchAdded E G C)
            (Fin.natAdd (RpowElim.rd E G C) (Fin.natAdd (atotV E G C) t)))) =
          valVals E G C x := hVals
      rw [hBl', hV'] at h3
      exact h3
    rw [hR', hBlV] at h2
    exact h2
  have h1 := split1 E G C y
  rw [hBranch, hRw] at h1
  have hG : GraphStage.graphBranch E G C x =
      Fin.append (branchTuple E G C x)
        (Fin.append (RpowElim.rootVals E G C x)
          (Fin.append (analyticValsV E G C x) (valVals E G C x))) := rfl
  rw [hG]
  exact h1

/-- Limit-analytic graph data over the stage-2 limit. -/
noncomputable def limitGraphData : AssemblyGraphData E G C where
  graph :=
    { base := limitBase E G C
      base_open := limitBase_open E G C
      branch := GraphStage.graphBranch E G C
      branch_analytic := by
        have hsub : limitBase E G C ⊆
            { x | ReindexCorner.JetReduction.BaseM E G C x } := by
          intro x hx
          exact graphBase_mem_public E G C x ((limitBase_mem E G C).mp hx).1
        exact (graphBranch_analyticOnNhd_public E G C).mono hsub
      equation := limitEquation E G C
      ambient := limitAmbientNZ E G C
      ambient_open := limitAmbientNZ_open E G C
      equation_analytic :=
        (limitEquation_analyticOnNhd E G C).mono Set.inter_subset_left
      tied := by
        intro x hx
        exact ⟨lift_mem_limitAmbientNZ E G C x hx,
          limitEquation_tied E G C x hx⟩
      regular := limitGraph_regular E G C
      unique := by
        intro x hx y hmem hzero
        exact limitGraph_unique E G C x hx y hmem hzero }
  subsequence := limitSubsequence E G C
  strictMono := limitSubsequence_mono E G C
  graph_admissible := limitAdmissible E G C
  converges := limitConverges E G C
  base_subset := fun x hx => ((limitBase_mem E G C).mp hx).1
  branch_eq := fun x => rfl
  equation_analytic := limitEquation_analyticAt E G C

theorem limitGraphStatement_proof : limitGraphStatement E G C :=
  ⟨limitGraphData E G C⟩

/-- Coordinate support of a terminal expression: every ambient coordinate its
evaluation can depend on. Primitive nodes contribute their call slots;
affine nodes are over-approximated (remapped separately). -/
def coordSupport {D calls : ℕ} {P : Fin calls → Blueprint.PrimitiveCall D} :
    Blueprint.TerminalExpression P → Finset (Fin D)
  | .constant _ => ∅
  | .coordinate j => {j}
  | .primitive k _ => Finset.univ.image (P k).slot
  | .affineExponential _ _ => Finset.univ
  | .rationalPower j _ => {j}
  | .add f g | .mul f g => coordSupport f ∪ coordSupport g
  | .inv f => coordSupport f
  | .analytic _ _ args => Finset.univ.biUnion fun j => coordSupport (args j)

/-- The assembly statement from limit-analytic graph data. -/
theorem assemblyStatement_proof : assemblyStatement E G C := by
  obtain ⟨L⟩ := limitGraphStatement_proof E G C
  exact assemblyStatement_of_graphData E G C L

end Hilbert16.GeneratorJets

namespace Hilbert16.Blueprint.Packages

theorem bounded_terminal_generator_jets_proof {a n m extra : ℕ}
    {S : Hilbert16.Blueprint.OpenSystem a n m}
    (E : Hilbert16.Blueprint.TerminalSystem S)
    (G : Hilbert16.Blueprint.OpenSystem.Generated S extra)
    (sequence : ℕ → Hilbert16.Blueprint.Space (a + n + extra))
    (C : Hilbert16.Blueprint.BoundedTerminalJetCorner E G sequence) :
    Nonempty (Hilbert16.Blueprint.BoundedGeneratorJetLift G sequence) := by
  obtain ⟨D⟩ :=
    Hilbert16.GeneratorJets.ReindexCorner.AnalyticStage.compilerStatement_proof E G C
  exact (Hilbert16.GeneratorJets.assemblyStatement_proof E G C) D

#print axioms bounded_terminal_generator_jets_proof

end Hilbert16.Blueprint.Packages
