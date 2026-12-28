import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
/-! # An affine endpoint-difference expression system -/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open Hilbert16.Graphs

/-- A linear graph with all of its equations retained explicitly. -/
def linearEndpointGraph {n q : ℕ} (A : Space n →L[ℝ] Space q) : RegularGraph n q where
  base := univ
  base_open := isOpen_univ
  branch := A
  branch_analytic := A.analyticOnNhd univ
  equation := fun z => lastBlockCLM n q z - A (firstBlockCLM n q z)
  ambient := univ
  ambient_open := isOpen_univ
  equation_analytic := (lastBlockCLM n q).analyticOnNhd univ |>.sub
    (A.analyticOnNhd univ |>.comp ((firstBlockCLM n q).analyticOnNhd univ) (by intro z hz; exact Set.mem_univ _))
  tied := by intro x hx; exact ⟨trivial, by simp [firstBlockCLM, lastBlockCLM]⟩
  regular := by
    intro x hx
    have heq : (fun y => lastBlockCLM n q (Fin.append x y) -
        A (firstBlockCLM n q (Fin.append x y))) = fun y => y - A x := by
      funext y; simp [firstBlockCLM, lastBlockCLM]
    rw [heq, (hasFDerivAt_sub_const (𝕜 := ℝ) (x := A x) (A x)).fderiv]
    exact Function.bijective_id
  unique := by
    intro x hx y hy hzero
    apply sub_eq_zero.mp
    simpa [firstBlockCLM, lastBlockCLM] using hzero

def endpointCoordinate (n : ℕ) (j : Fin n) : Space n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j

/-- The ordinary mismatch is the difference of the two transverse endpoint
coordinates, as for a constant transformed state. -/
def endpointDifference : Space 4 →L[ℝ] Space 1 :=
  ContinuousLinearMap.pi fun _ : Fin 1 => endpointCoordinate 4 3 - endpointCoordinate 4 1

def zeroDisplacementPresentation : TerminalPresentation (0 + 4) 0 where
  kernel := zeroDisplacementKernel
  arguments := linearEndpointGraph 0
  argument_admissible := by intros; trivial
  outputCoordinate := fun x => x 3 - x 1
  output_analytic := (endpointCoordinate 4 3).analyticOnNhd univ |>.sub
    ((endpointCoordinate 4 1).analyticOnNhd univ)
  physicalMismatch := fun x => x 3 - x 1
  mismatch_analytic := (endpointCoordinate 4 3).analyticOnNhd univ |>.sub
    ((endpointCoordinate 4 1).analyticOnNhd univ)
  tied_identity := by intros; simp [zeroDisplacementKernel]

def endpointDifferenceEquation : Space (0 + (4 + 1)) →L[ℝ] Space (1 + 1) :=
  ContinuousLinearMap.pi fun j : Fin 2 => if j = 0 then endpointCoordinate 5 4
    else endpointCoordinate 5 4 - endpointCoordinate 5 3 + endpointCoordinate 5 1

def endpointDifferenceSystem : OpenSystem 0 (4 + 1) (1 + 1) where
  domain := univ
  domain_open := isOpen_univ
  equation := endpointDifferenceEquation
  equation_analytic := endpointDifferenceEquation.analyticOnNhd univ
  marginCount := 0
  margin := Fin.elim0
  margin_analytic := by intro j; exact Fin.elim0 j
  margin_positive := by intro p hp j; exact Fin.elim0 j
  positive_margin_complete := by intros; trivial

def endpointDifferenceTerminal : TerminalSystem endpointDifferenceSystem where
  callCount := 0
  call := Fin.elim0
  equation := fun j => if j = 0 then .coordinate 4 else
    .add (.coordinate 4) (.add (.mul (.constant (-1)) (.coordinate 3)) (.coordinate 1))
  margin := Fin.elim0
  equation_identity := by
    intro x hx; funext j; fin_cases j <;>
      simp [endpointDifferenceSystem, endpointDifferenceEquation, endpointCoordinate, TerminalExpression.eval] <;> ring
  margin_identity := by intro x hx j; exact Fin.elim0 j
  equation_regular := by
    intro x hx j; fin_cases j <;> simp [TerminalExpression.RegularAt]
  margin_regular := by intro x hx j; exact Fin.elim0 j

/-- A concrete expression system has a genuine output graph coordinate and
nonconstant endpoint equation, with an ordinary complete kernel and explicit
finite polynomial equations. No primitive packet or package input is used. -/
def endpointDifferenceLetterSystem : TerminalLetterSystem zeroDisplacementPresentation where
  auxiliary := 1
  graph := linearEndpointGraph endpointDifference
  base := rfl
  argumentSlot := ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩
  outputSlot := 0
  argument_identity := by intro x hx; funext j; exact Fin.elim0 j
  output_identity := by intro x hx; rfl
  system := endpointDifferenceSystem
  terminal := endpointDifferenceTerminal
  domain_graph := by intros; trivial
  kernel_admissible := by intros; trivial
  graph_points := by intros; trivial
  equations := by
    intro parameter endpoint extra hx
    funext j
    fin_cases j <;>
      simp [endpointDifferenceSystem, endpointDifferenceEquation, linearEndpointGraph,
        endpointDifference, endpointCoordinate, zeroDisplacementPresentation, zeroDisplacementKernel,
        firstBlockCLM, lastBlockCLM, Fin.append, Fin.addCases] <;> ring

/-- The zero-argument ordinary box is bounded and has an entire extension. -/
def zeroDisplacementExtension : OrdinaryKernelExtension zeroDisplacementKernel where
  bounded := by
    have h : (univ : Set (Space 0)) = Metric.ball 0 1 := by
      ext x
      have hx : x = (0 : Space 0) := Subsingleton.elim _ _
      simp [hx]
    change Bornology.IsBounded (univ : Set (Space 0))
    rw [h]
    exact Metric.isBounded_ball
  domain := univ
  domain_open := isOpen_univ
  closure_inside := by intro x hx; exact Set.mem_univ _
  extension := fun _ => 0
  analytic := analyticOnNhd_const
  identity := by intro x hx; rfl

/-- A complete ordinary endpoint letter realizes the affine test system. -/
def endpointDifferenceLetter : TerminalLetter where
  parameterCount := 0
  argumentCount := 0
  parameter := fun _ => 0
  presentation := zeroDisplacementPresentation
  certificate := .ordinary zeroDisplacementExtension
  expressionSystem := endpointDifferenceLetterSystem

/-- A concrete letter and its finite expression system, with no primitive
library or admitted mathematical package in the construction. -/
def endpointDifferenceEncodedLetter :
    (L : TerminalLetter) × TerminalLetterSystem L.presentation :=
  ⟨endpointDifferenceLetter, endpointDifferenceLetterSystem⟩

#print axioms endpointDifferenceEncodedLetter
#print axioms endpointDifferenceLetterSystem

end Hilbert16.Blueprint
