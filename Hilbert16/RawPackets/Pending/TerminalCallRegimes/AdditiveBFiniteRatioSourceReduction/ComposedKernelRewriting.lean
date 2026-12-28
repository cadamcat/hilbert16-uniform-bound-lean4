import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ActualMiddleExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedTransferRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionBase
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleExpressionGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.RightTransferExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Exact old independent jets of the full additive transfer

The finite expression is differentiated on its open old argument domain.
Both independent action clocks and all original profile coordinates remain
in the literal graph equations. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (T reference : ℝ)
  (leftOp rightOp : BoundedAnalyticOperation (segmentCount S))
  {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ₀ : ℝ}
  {R : SegmentFieldRoom S reference χ η δ₀ M} (Q : SegmentKernel R)

def composedKernelRewriting (words : Finset (List (Fin a)))
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom) (hT : 0 ≤ T)
    (hleftId : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
      leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
    (hrightId : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
      segmentPoint C y 0 u T ∈ Metric.ball rightOp.center rightOp.radius →
      rightOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T)) :
    KernelJetRewriting K words :=
  terminalExplicitKernelJetRewriting K words
    (composedTransferBase C δ M hδ hM T reference leftOp rightOp Q)
    (composedTransferBase_open C δ M hδ hM T reference leftOp rightOp Q)
    (fun _ hx => hx.1.1.1.1.1)
    (middleArgumentExpressions C δ M hδ hM T reference leftOp)
    (fun _ hx => hx.1.1.1.2)
    (fun _ : Fin 1 => embeddedSegmentCall (a := a) Q)
    (by
      intro x hx j
      change (embeddedSegmentCall (a := a) Q).arguments
        (terminalGraphLift (middleArgumentExpressions C δ M hδ hM T reference leftOp) x) ∈ Q.room.domain
      rw [terminalGraphLift, embeddedSegmentCall_arguments]
      exact hx.1.2)
    (composedTransferExpression C δ M hδ hM T reference Q rightOp)
    (fun _ hx => hx.2)
    (fun _ hx => composedTransfer_identity C δ M hδ hM T reference leftOp rightOp Q
      workingRoom hT hleftId hrightId hx)

def embeddedSegmentRoom_restrict {z : ℕ → Space (a + segmentCount S)}
    (room : LargeTerminalCallRoom (embeddedSegmentCall (a := a) Q) z)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LargeTerminalCallRoom (embeddedSegmentCall (a := a) Q) (fun n => z (σ n)) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hσ.tendsto_atTop
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hm⟩ := room.margin i
    exact ⟨ε, hε, hσ.tendsto_atTop.eventually hm⟩
  regime := by
    have h := room.regime
    change Tendsto (fun n => (layerEquiv _ _ _
      ((embeddedSegmentCall (a := a) Q).arguments (z n))).1) atTop atTop at h
    change Tendsto (fun n => (layerEquiv _ _ _
      ((embeddedSegmentCall (a := a) Q).arguments (z (σ n)))).1) atTop atTop
    exact h.comp hσ.tendsto_atTop

end Hilbert16.RawPackets.AdditiveBActionNormalization
