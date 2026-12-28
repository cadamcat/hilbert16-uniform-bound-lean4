import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
/-! # Quantitative retention of prepared source bounds -/

namespace Hilbert16.PreparedSourceFactors

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b}

/-- A quantitative certificate on the same bounds as the numerical output
certificate. Every source, including a selected join, retains both positive
factors. The stored common precision and the collapsed join precision have
their own inequalities; bounds on individual terms do not imply the former.
Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–452. -/
structure SourceFactorOutput {R R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation Q (A'.test i)}
    (B : DifferentiatedPacketBounds A E) (B' : DifferentiatedPacketBounds A' E')
    (theta : ℝ) : Prop extends PreparedBoundsOutput B B' where
  factor_nonnegative : 0 ≤ theta
  sources_retained : ∀ s' : PacketSourceIndex B'.toUniformPacketBounds,
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      s.member = s'.member ∧ s.sign = s'.sign ∧ s.band = s'.band ∧
      s.term.mechanism.joinIndex = s'.term.mechanism.joinIndex ∧
      s'.active ⊆ s.active ∧
      (∀ z ∈ s'.active, s'.term.cost z = s.term.cost z) ∧
      theta * s.term.precision ≤ s'.term.precision ∧
      theta * s.term.costLower ≤ s'.term.costLower
  common_precision : theta * B.sourcePrecision ≤ B'.sourcePrecision
  join_precision : theta * B.joinPrecision ≤ B'.joinPrecision

/-- A fixed finite demand determines the retention factor before the family,
evaluations and input bounds. Output bounds and their certificate are selected
together. This is a property to establish for a concrete evaluation, rather
than a consequence of qualitative prepared bounds transport.
Source: 03-separation.tex:93–103; 04-calculus.tex:305–310,407–452. -/
def PreparedFactorTransport
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines)
    (sideNeed : PacketRequest m n k b → ℝ → ℝ)
    (theta : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base),
    PacketLabelGrowth A_base E_base (prepare R) K →
    sideNeed R K ≤ R.minimumSideWeight →
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation prepare refines evaluate hPO (E_base i)),
      SourceFactorOutput B B' (theta R)

end Hilbert16.PreparedSourceFactors
