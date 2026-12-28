import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LitSystem
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortData
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortIdx
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Terminal letter systems of short logarithmic letters

A literal chart presentation, together with a step box and an exponential
radius fitted to the large room, gives every short logarithmic letter a
finite terminal letter system.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec) (Lmax : ℝ)
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

theorem shortEq_regular (hN : 0 < N) (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hz : z ∈ shortDom L0 hu i j D B R hR N) (jr : Fin (1 + (((L0.aux i + L0.aux j) + 4) + 1))) :
    (shortEq L0 hu i j D B R hR N jr).RegularAt z := by
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [shortEq, Fin.append_left]
    trivial
  · simp only [shortEq, Fin.append_right]
    refine Fin.addCases (fun r1 => ?_) (fun r2 => ?_) r
    · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
      · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
        · simp only [gRow, Fin.addCases_left]
          exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).equation_regular _ hz.1 c)
        · simp only [gRow, Fin.addCases_left, Fin.addCases_right]
          exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).equation_regular _ hz.2.1 c)
      · simp only [gRow, Fin.addCases_left, Fin.addCases_right]
        exact ⟨trivial, ⟨trivial, trivial⟩⟩
    · simp only [gRow, Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, outputE_regular L0 hu i j D B R hR N hN z hz.2.2⟩⟩

theorem shortEq_identity (hN : 0 < N) (xp : Space (shortPDim L0 hu (k := k) (r := r)))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ)
    (hz : shortPt L0 hu i j xp e bi bj lg o ∈ shortDom L0 hu i j D B R hR N)
    (jr : Fin (1 + (((L0.aux i + L0.aux j) + 4) + 1))) :
    (shortEq L0 hu i j D B R hR N jr).eval (shortPt L0 hu i j xp e bi bj lg o) =
      Fin.append (fun _ : Fin 1 => o - 0)
        ((shortStage2 L0 hu i j D B R hR N hN).equation
          (Fin.append (Fin.append xp e) (shortExtra L0 i j bi bj lg o))) jr := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [fI_read] at hci
  rw [fJ_read] at hcj
  rw [shortStage2_equation]
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [shortEq, Fin.append_left, TerminalExpression.eval, shortPt_out, sub_zero]
  · simp only [shortEq, Fin.append_right]
    refine Fin.addCases (fun r1 => ?_) (fun r2 => ?_) r
    · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
      · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
        · simp only [gRow, Fin.addCases_left, Fin.append_left]
          rw [liftFree_eval, fI_read]
          exact (congrFun (((L0.chart i).equations _ hci).symm.trans
            ((L0.chart i).equation_identity _ hci)) c).symm
        · simp only [gRow, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
            Fin.append_right]
          rw [liftFree_eval, fJ_read]
          exact (congrFun (((L0.chart j).equations _ hcj).symm.trans
            ((L0.chart j).equation_identity _ hcj)) c).symm
      · simp only [gRow, tieRow, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
          Fin.append_right, TerminalExpression.eval, shortSupp_sum, shortPt_tie, slotSys_read,
          zero_add]
        ring
    · simp only [gRow, outRow, Fin.addCases_right, Fin.append_right, TerminalExpression.eval,
        shortPt_out]
      rw [eval_out_irrel L0 hu i j (outputE_avoid L0 hu i j D B R hR N hN) xp e bi bj lg o 0]
      ring

theorem shortDom_graph (hN : 0 < N) (xp : Space (shortPDim L0 hu (k := k) (r := r)))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ)
    (hz : shortPt L0 hu i j xp e bi bj lg o ∈ shortDom L0 hu i j D B R hR N) :
    Fin.append (Fin.append xp e) (shortExtra L0 i j bi bj lg o) ∈
      (shortStage2 L0 hu i j D B R hR N hN).ambient := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [fI_read] at hci
  rw [fJ_read] at hcj
  have hA := (L0.chart i).domain_graph _ hci
  have hB := (L0.chart j).domain_graph _ hcj
  have hU : shortPt L0 hu i j xp e bi bj lg 0 ∈
      Vtower (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D B R hR N N :=
    mem_of_towerM_pos L0 hu i j D B R hR N _ (fun ι => by
      rw [eval_out_irrel L0 hu i j (towerM_avoid L0 hu i j D B R hR N hN ι) xp e bi bj lg 0 o]
      exact towerM_pos L0 hu i j D B R hR N _ hz.2.2 ι)
  show stageOld _ _ 1 (Fin.append (Fin.append xp e) (Fin.append (Fin.append (Fin.append bi bj) lg)
    (fun _ : Fin 1 => o))) ∈ (shortStage1 L0 hu i j).ambient ∩ shortU2 L0 hu i j D B R hR N
  rw [stageOld_append]
  refine ⟨?_, ?_⟩
  · show stageOld _ _ 4 (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈
      (chartsProd L0 hu i j).ambient ∩ univ
    rw [stageOld_append]
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · show RegularGraph.pullIn (piL L0 hu) (RegularGraph.prodIn1 _ _ _
        (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart i).graph.ambient
      rw [RegularGraph.prodIn1_append]
      erw [RegularGraph.pullIn_append]
      exact hA
    · show RegularGraph.pullIn (piR L0 hu) (RegularGraph.prodIn2 _ _ _
        (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart j).graph.ambient
      rw [RegularGraph.prodIn2_append]
      erw [RegularGraph.pullIn_append]
      exact hB
  · show shortSysL L0 hu i j (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈
      Vtower (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D B R hR N N
    rw [shortSysL_append]
    exact hU

theorem shortGraph_points (hfit : ShortStepFit D M1 Lmax B R N)
    (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (hx : Fin.append xp e ∈ shortBase (shortAtlas L0 hu) i j D M1 Lmax) :
    Fin.append xp (Fin.append e
      ((shortStage2 L0 hu i j D B R hR N hfit.N_pos).branch (Fin.append xp e))) ∈
      shortDom L0 hu i j D B R hR N := by
  have hl : leftPt (C := shortAtlas L0 hu) (Fin.append xp e) ∈ L0.posDomain i := hx.1.1.1
  have hr : rightPt (C := shortAtlas L0 hu) (Fin.append xp e) ∈ L0.posDomain j := hx.1.1.2
  show shortPt L0 hu i j xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
    (lgv L0 hu i j (Fin.append xp e)) (stageInv none (shortOut L0 hu i j D B R hR N 0
      (Fin.append (Fin.append xp e) ((shortStage1 L0 hu i j).branch (Fin.append xp e))))) ∈ _
  refine ⟨?_, ?_, ?_⟩
  · show (fun c => shortPt L0 hu i j xp e _ _ _ _ (fI L0 hu i j c)) ∈ _
    rw [fI_read]
    exact (L0.chart i).graph_points _ (by rw [piL_eq]; exact hl.1)
  · show (fun c => shortPt L0 hu i j xp e _ _ _ _ (fJ L0 hu i j c)) ∈ _
    rw [fJ_read]
    exact (L0.chart j).graph_points _ (by rw [piR_eq]; exact hr.1)
  · exact shortVtower_actual (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D M1 Lmax B R hR N xp e _ hfit hx N le_rfl

/-- The finite expression data of a short logarithmic letter. -/
def shortData (hfit : ShortStepFit D M1 Lmax B R N) :
    LetterExprData (shortPresentation (shortAtlas L0 hu) i j D M1 Lmax) where
  auxiliary := ((L0.aux i + L0.aux j) + 4) + 1
  graph := shortGraph L0 hu i j D M1 Lmax B R hR N hfit.N_pos
    (shortBase_sub L0 hu i j D M1 Lmax B R hR N hfit)
  base := rfl
  argumentSlot := ⟨Fin.elim0, fun x => Fin.elim0 x⟩
  outputSlot := Fin.natAdd ((L0.aux i + L0.aux j) + 4) (0 : Fin 1)
  argument_identity := fun _ _ => funext fun j => Fin.elim0 j
  output_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    exact shortOutput_actual L0 hu i j D M1 Lmax B R hR N hfit _ _ hx
  callCount := 0
  call := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))
  domain := shortDom L0 hu i j D B R hR N
  domain_open := shortDom_open L0 hu i j D B R hR N hfit.N_pos
  equation := shortEq L0 hu i j D B R hR N
  equation_regular := fun z hz jr => shortEq_regular L0 hu i j D B R hR N hfit.N_pos z hz jr
  equation_identity := by
    intro parameter endpoint extra hz jr
    obtain ⟨bi, bj, lg, o, rfl⟩ : ∃ bi bj lg o, extra = shortExtra L0 i j bi bj lg o :=
      ⟨_, _, _, _, extra_eta L0 i j extra⟩
    refine (shortEq_identity L0 hu i j D B R hR N hfit.N_pos parameter endpoint bi bj lg o hz
      jr).trans ?_
    have e1 : (fun _ : Fin 1 =>
        shortExtra L0 i j bi bj lg o (Fin.natAdd ((L0.aux i + L0.aux j) + 4) 0) - (0 : ℝ)) =
        fun _ => o - 0 := by
      funext t
      simp [shortExtra]
    rw [← e1]
    rfl
  marginCount := Fintype.card (ShortMI L0 i j D N)
  margin := fun m => shortM L0 hu i j D B R hR N ((Fintype.equivFin _).symm m)
  margin_regular := fun z hz m => shortM_regular L0 hu i j D B R hR N hfit.N_pos z hz _
  margin_positive := fun z hz m => shortM_pos L0 hu i j D B R hR N z hz _
  complete := by
    intro zs b hzs hlim hm
    refine shortDom_complete L0 hu i j D B R hR N hfit.N_pos zs b hzs hlim fun ι => ?_
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  domain_graph := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, o, rfl⟩ : ∃ bi bj lg o, extra = shortExtra L0 i j bi bj lg o :=
      ⟨_, _, _, _, extra_eta L0 i j extra⟩
    exact shortDom_graph L0 hu i j D B R hR N hfit.N_pos parameter endpoint bi bj lg o hz
  kernel_admissible := fun _ _ _ _ => mem_univ _
  graph_points := fun parameter endpoint hx =>
    shortGraph_points L0 hu i j D M1 Lmax B R hR N hfit parameter endpoint hx

/-- The terminal letter system of a short logarithmic letter. -/
def shortSystem (hfit : ShortStepFit D M1 Lmax B R N) :
    TerminalLetterSystem (shortPresentation (shortAtlas L0 hu) i j D M1 Lmax) :=
  (shortData L0 hu i j D M1 Lmax B R hR N hfit).toSystem

#print axioms shortSystem

end Hilbert16.TerminalAnnuli
