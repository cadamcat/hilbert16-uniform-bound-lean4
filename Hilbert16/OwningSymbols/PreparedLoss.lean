import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
/-!
# Prepared bounds with linear losses

The bounds transport of a prepared evaluation map, with one fixed factor and offset
for all numerical loss levels of the same output bounds. Tail bounds use that output
certificate. Source: 04-calculus.tex:101–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Along every controlled family of a request refining the preparation, with the base
packet's differentiated bounds, growth on the preparation and the side weight paid, the
prepared packet has transported bounds with one fixed factor and offset before all
numerical loss levels, on the same output bounds and source data.
Source: 04-calculus.tex:101–127,245–313,407–429. -/
def LinearLossTransport {C Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q) :
    Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (M.prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (K : ℝ) (B : DifferentiatedPacketBounds A_base E_base),
    PacketLabelGrowth A_base E_base (M.prepare R) K → M.sideNeed R K ≤ R.minimumSideWeight →
    ∃ B' : DifferentiatedPacketBounds
        (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines R).trans hPO)) rfl)
        (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hPO (E_base i)),
      PreparedBoundsOutput B B'

end Hilbert16.OwningSymbols
