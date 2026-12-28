import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
/-! # Finite terminal derivatives on the single actual endpoint graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAExtendedEndpointTerminalJet {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (word : List (Fin a)) (e : TerminalExpression P) : TerminalExpression P :=
  terminalBranchJet (additiveAExtendedEndpointPartials C P A) word e

theorem additiveAExtendedEndpointTerminalJet_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (word : List (Fin a)) (e : TerminalExpression P)
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient)
    (he : e.RegularAt z) : (additiveAExtendedEndpointTerminalJet C P A word e).RegularAt z :=
  terminalBranchJet_regular _ word e z
    (fun i j => additiveAExtendedEndpointBranchJet_regular C P A hA [i] j hz) he

/-- Every expression on the single actual graph can be differentiated
in the old independent arguments with all implicit and explicit chain
terms retained, for any actual primitive-call family on that graph.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAExtendedEndpointTerminalJet_eval {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (word : List (Fin a)) (e : TerminalExpression P)
    (he : ∀ x ∈ (additiveAExtendedEndpointGraph C A hA).base,
      e.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) :
    ∀ x ∈ (additiveAExtendedEndpointGraph C A hA).base,
      (additiveAExtendedEndpointTerminalJet C P A word e).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
          independentJet word (fun y => e.eval (Fin.append y ((additiveAExtendedEndpointGraph C A hA).branch y))) x := by
  let G := additiveAExtendedEndpointGraph C A hA
  apply terminalBranchJet_eval G.branch _ word e G.base G.base_open G.branch_analytic ?_ ?_ he
  · exact fun x hx i j => additiveAExtendedEndpointBranchJet_regular C P A hA [i] j (G.tied x hx).1
  · exact fun x hx i j => additiveAExtendedEndpointPartials_derivative C P A hA i j hx

def additiveAExtendedEndpointParameterExpressions {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (right : Bool) (j : Fin (S.ordinaryDimension + S.slow.count + 3)) : TerminalExpression P :=
  terminalFlattenExpression P (additiveAEndpointParameterExpressions C A right j)

theorem additiveAExtendedEndpointParameterExpressions_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (right : Bool) (j : Fin (S.ordinaryDimension + S.slow.count + 3))
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    (additiveAExtendedEndpointParameterExpressions C P A right j).RegularAt z :=
  (terminalFlattenExpression_regular _ _ _).mpr (additiveAEndpointParameterExpressions_regular C A right
    (additiveAExtendedEndpointGraph_ratio_ambient C A hA hz) j)

theorem additiveAExtendedEndpointParameterExpressions_eval {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (right : Bool) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAExtendedEndpointParameterExpressions C P A right j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) =
        additiveAEndpointActionParameters C A right x := by
  ext j
  rw [additiveAExtendedEndpointParameterExpressions, terminalFlattenExpression_eval,
    additiveAExtendedEndpointGraph_flatten]
  exact congrFun (additiveAEndpointParameterExpressions_eval C A hA right hx) j

def additiveAExtendedEndpointParameterJet {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (right : Bool) (word : List (Fin a)) (j : Fin (S.ordinaryDimension + S.slow.count + 3)) :
    TerminalExpression P :=
  additiveAExtendedEndpointTerminalJet C P A word (additiveAExtendedEndpointParameterExpressions C P A right j)

theorem additiveAExtendedEndpointParameterJet_regular {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (right : Bool) (word : List (Fin a)) (j : Fin (S.ordinaryDimension + S.slow.count + 3))
    {z : Space (a + (3 + 2))} (hz : z ∈ (additiveAExtendedEndpointGraph C A hA).ambient) :
    (additiveAExtendedEndpointParameterJet C P A right word j).RegularAt z :=
  additiveAExtendedEndpointTerminalJet_regular C P A hA word _ hz
    (additiveAExtendedEndpointParameterExpressions_regular C P A hA right j hz)

theorem additiveAExtendedEndpointParameterJet_eval {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))
    (A : ℝ) (hA : 1 < A) (right : Bool) (word : List (Fin a)) (j : Fin (S.ordinaryDimension + S.slow.count + 3))
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAExtendedEndpointParameterJet C P A right word j).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        independentJet word (fun y => additiveAEndpointActionParameters C A right y j) x := by
  have h := additiveAExtendedEndpointTerminalJet_eval C P A hA word
    (additiveAExtendedEndpointParameterExpressions C P A right j)
    (fun y hy => additiveAExtendedEndpointParameterExpressions_regular C P A hA right j
      ((additiveAExtendedEndpointGraph C A hA).tied y hy).1) x hx
  refine h.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
  exact Filter.Eventually.mono ((additiveAMiddleCutDomain_open C A).mem_nhds hx) fun y hy =>
    congrFun (additiveAExtendedEndpointParameterExpressions_eval C P A hA right hy) j

end Hilbert16.RawPackets
