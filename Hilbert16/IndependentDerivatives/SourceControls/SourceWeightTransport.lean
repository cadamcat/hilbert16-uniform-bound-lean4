import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.SourceFactorTransport
import Hilbert16.PreparedSourceFactors.Data
/-! # Source factors and retained join weight on one prepared output

Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–452.
-/

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PreparedSourceFactors

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected bounds retain both source factors, the original source data,
both exact transition clauses and the input join weight. All clauses concern
one output chosen before projecting a weaker source transport. -/
def SourceWeightBoundsTransport {C Q : PacketCore Tag F n b}
    (hcut : Q.Cutoff = C.Cutoff)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (evaluate : PreparedOverlayEvaluate C Q prepare refines)
    (sideNeed : PacketRequest m n k b → ℝ → ℝ)
    (theta : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (K : ℝ) (B : DifferentiatedPacketBounds A E),
    PacketLabelGrowth A E (prepare R) K → sideNeed R K ≤ R.minimumSideWeight →
    ∃ B' : DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right ((refines R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation prepare refines evaluate hPO (E i)),
      (SourceFactorOutput B B' (theta R) ∧
      DerivativeUniformSourceFactors B Q hcut B'.toUniformPacketBounds (theta R) ∧
      B'.joinPrecision = B.joinPrecision ∧ B.joinReserve ≤ B'.joinReserve ∧
      (∀ t (ht : t ∈ R.transitions), (B'.transition t ht).truncation =
        sourcePrefixTruncation Q.tree t.sign t.band t.prefixValues t.budget) ∧
      (∀ l sign j t (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0),
        (B'.background_transition l sign j t ht matchAt).truncation.cutoff =
          (B.background_transition l sign j t
            (((refines R).trans hPO).2.2.2.2.2.2.1 t ht) matchAt).truncation.cutoff)) ∧
      B'.joinWeight = B.joinWeight

end Hilbert16.IndependentDerivatives
