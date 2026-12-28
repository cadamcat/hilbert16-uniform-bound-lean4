import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentBlockCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ArgumentGraphValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LeftOperationExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.LogClockValues
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SubdivisionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
/-! # Actual original segments satisfy the full independent graph guards -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- Admission of the actual four pieces puts the original point in
the graph base, while the graph itself retains independent argument guards.
Source: 10-terminal.tex:916–945; 11-counting.tex:734–778. -/
theorem twoCallGraph_base_of_actual {k : ℕ} {T : ℝ} (hT : 0 < T)
    (leftOp rightOp : BoundedAnalyticOperation (segmentCount S))
    (pc : AdmittedPrimitive (bDim S)) (pr : AdmittedPrimitive (segmentCount S)) (reference : ℝ)
    (hleft : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    {x : Space a} (hx : x ∈ cutDomain C k T)
    (hlball : segmentPoint C x 0 0 T ∈ Metric.ball leftOp.center leftOp.radius)
    (hc : reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T) ∈ pc.kernel.domain)
    (hpc : pc.kernel.transfer (reanchoredPoint (S := S) C x T (additiveBActionLength C x / k - T)) =
      additiveBActionState C x (additiveBActionLength C x / k))
    (hr : segmentPoint C x reference (additiveBActionLength C x / k)
      (additiveBActionLength C x - T - additiveBActionLength C x / k) ∈ pr.kernel.domain)
    (hpr : pr.kernel.transfer (segmentPoint C x reference (additiveBActionLength C x / k)
      (additiveBActionLength C x - T - additiveBActionLength C x / k)) =
        additiveBActionState C x (additiveBActionLength C x - T) - reference)
    (hrball : segmentPoint C x 0 (additiveBActionLength C x - T) T ∈
      Metric.ball rightOp.center rightOp.radius) :
    x ∈ (twoCallGraph C k T hT leftOp pc pr reference rightOp).base := by
  have hla := leftOperationArguments_value C Fin.elim0 (Function.Embedding.refl _)
    hT hx (cutLogLift C k T x) rfl
  have hlreg := leftOperationExpression_regular C Fin.elim0 (Function.Embedding.refl _)
    k T leftOp (cutLogLift C k T x) (hla.symm ▸ hlball)
  have hgc : x ∈ (centralArgumentGraph C k T hT leftOp).base := ⟨hx, hlreg⟩
  have hca := centralArgumentGraph_actual_arguments C hT leftOp pc hleft hgc
  have hga : x ∈ (centralAdmittedGraph C k T hT leftOp pc).base := by
    refine ⟨hgc, ?_⟩
    change (argumentBlockCall a 7 pc).arguments
      (Fin.append x ((centralArgumentGraph C k T hT leftOp).branch x)) ∈ pc.kernel.domain
    rwa [hca]
  have hrg : x ∈ (rightArgumentGraph C k T hT leftOp pc reference).base := hga
  let z := Fin.append x ((rightArgumentGraph C k T hT leftOp pc reference).branch x)
  have hra := rightArgumentGraph_actual_arguments C hT leftOp pc reference pr hleft hgc hpc
  have hrz : (argumentBlockCall a (7 + bDim S) pr).arguments z ∈ pr.kernel.domain := hra.symm ▸ hr
  have hprz : pr.kernel.transfer ((argumentBlockCall a (7 + bDim S) pr).arguments z) =
      additiveBActionState C x (additiveBActionLength C x - T) - reference := by
    rw [hra]
    exact hpr
  have hlast := lastStripArguments_value C hT leftOp pc pr reference hx hprz
  have hargs : ∀ j, (lastStripArguments C k T pc pr reference j).RegularAt z :=
    subdivisionArgumentExpressions_regular C (twoCallFamily (a := a) (S := S) pc pr)
      ((terminalExtensionOldEmbedding a 7 (bDim S)).trans
        (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S))) k T 0 3
      (.add (.primitive 1 []) (.constant reference)) z ⟨hrz, trivial⟩
  exact ⟨hrg, hrz, hargs, hlast.symm ▸ hrball⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
