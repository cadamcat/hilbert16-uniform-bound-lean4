import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
/-! # Full old independent jets on open endpoint argument domains -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))

/-- Analytic operations need only be admitted on the actual open old
argument domain. Every derivative retains all graph and input-state
chain terms; no operation is required on the entire old base.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAExtendedEndpointTerminalJet_evalOn (A : ℝ) (hA : 1 < A)
    (word : List (Fin a)) (e : TerminalExpression P) (U : Set (Space a)) (hU : IsOpen U)
    (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (he : ∀ x ∈ U, e.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) :
    ∀ x ∈ U, (additiveAExtendedEndpointTerminalJet C P A word e).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
        independentJet word (fun y => e.eval (Fin.append y ((additiveAExtendedEndpointGraph C A hA).branch y))) x := by
  let G := additiveAExtendedEndpointGraph C A hA
  apply terminalBranchJet_eval G.branch _ word e U hU (G.branch_analytic.mono hsub) ?_ ?_ he
  · exact fun x hx i j => additiveAExtendedEndpointBranchJet_regular C P A hA [i] j (G.tied x (hsub hx)).1
  · exact fun x hx i j => additiveAExtendedEndpointPartials_derivative C P A hA i j (hsub hx)

theorem additiveAExtendedEndpointTerminalJet_evalOn_eq (A : ℝ) (hA : 1 < A)
    (word : List (Fin a)) (e : TerminalExpression P) (U : Set (Space a)) (hU : IsOpen U)
    (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (he : ∀ x ∈ U, e.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))
    (f : Space a → ℝ)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) = f x) :
    ∀ x ∈ U, (additiveAExtendedEndpointTerminalJet C P A word e).eval
      (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) = independentJet word f x := by
  intro x hx
  refine (additiveAExtendedEndpointTerminalJet_evalOn C P A hA word e U hU hsub he x hx).trans ?_
  exact Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x
    (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hvalue y hy)

theorem additiveAExtendedEndpointFiniteJet_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) (word : List (Fin a))
    (j : Fin (S.ordinaryDimension + S.slow.count + 3 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hv : ∀ x ∈ U, v.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) :
    ∀ x ∈ U, (additiveAExtendedEndpointTerminalJet C P A word
      (additiveAExtendedEndpointFiniteExpressions C P A right v j)).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
          independentJet word (fun y => additiveAEndpointFiniteStateArguments C A right
            (y, v.eval (Fin.append y ((additiveAExtendedEndpointGraph C A hA).branch y))) j) x := by
  apply additiveAExtendedEndpointTerminalJet_evalOn_eq C P A hA word _ U hU hsub
  · exact fun x hx => additiveAExtendedEndpointFiniteExpressions_regular C P A hA right v
      ((additiveAExtendedEndpointGraph C A hA).tied x (hsub hx)).1 (hv x hx) j
  · exact fun x hx => congrFun (additiveAExtendedEndpointFiniteExpressions_eval C P A hA right v (hsub hx)) j

theorem additiveAExtendedEndpointFastJet_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    (v : TerminalExpression P) (word : List (Fin a))
    (j : Fin ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hv : ∀ x ∈ U, v.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) :
    ∀ x ∈ U, (additiveAExtendedEndpointTerminalJet C P A word
      (additiveAExtendedEndpointFastExpressions C P A right v j)).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
          independentJet word (fun y => additiveAEndpointFastStateArguments C A right
            (y, v.eval (Fin.append y ((additiveAExtendedEndpointGraph C A hA).branch y))) j) x := by
  apply additiveAExtendedEndpointTerminalJet_evalOn_eq C P A hA word _ U hU hsub
  · exact fun x hx => additiveAExtendedEndpointFastExpressions_branch_regular C P A hA right v (hsub hx) (hv x hx) j
  · exact fun x hx => congrFun (additiveAExtendedEndpointFastExpressions_eval C P A hA right v (hsub hx)) j

theorem additiveAExtendedEndpointResidualJet_eval (A : ℝ) (hA : 1 < A) (right : Bool) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (v : TerminalExpression P) (word : List (Fin a))
    (j : Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hv : ∀ x ∈ U, v.RegularAt (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)))
    (hop : ∀ x ∈ U, additiveAEndpointFastStateArguments C A right
      (x, v.eval (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))) ∈ Metric.ball op.center op.radius) :
    ∀ x ∈ U, (additiveAExtendedEndpointTerminalJet C P A word
      (additiveAExtendedEndpointResidualExpressions C P A right D op v j)).eval
        (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
          independentJet word (fun y => additiveAEndpointResidualStateArguments C A right D op
            (y, v.eval (Fin.append y ((additiveAExtendedEndpointGraph C A hA).branch y))) j) x := by
  apply additiveAExtendedEndpointTerminalJet_evalOn_eq C P A hA word _ U hU hsub
  · exact fun x hx => additiveAExtendedEndpointResidualExpressions_branch_regular C P A hA right D op v
      (hsub hx) (hv x hx) (hop x hx) j
  · exact fun x hx => congrFun (additiveAExtendedEndpointResidualExpressions_eval C P A hA right D op v (hsub hx)) j

end Hilbert16.RawPackets
