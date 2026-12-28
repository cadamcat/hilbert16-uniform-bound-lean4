import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The bounded branch after the leading-size alternative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- In a continuing coarse request the leading size is visible at
the original floor. This visibility then holds on every selected
physical clock used in the bounded rescaling. -/
def BoundedVisibleLeadingPlacement (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i p mode, 1 < p →
    active X i mode p →
    (∀ δ, mode = .coarse δ → ∀ nz, Visible δ (X.leadingSize i nz)) →
    ∀ Z j l s w θ, centerCall X i p mode Z j l s w θ → Visible θ (Z.samples j) →
      boundedRatio Z j l w → Nonempty (BoundedPrefix X i p mode)

/-- In the coarse mode an arbitrarily small leading size exits on a
selected clock. Otherwise the bounded rescaling has a visible leading
size and the calibrated prefix reduces the directional order. -/
theorem bounded_of_leading_placement (origin : RootCertificate P A)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (placement : BoundedVisibleLeadingPlacement origin)
    (compose : BoundedComposition origin.prepared) : Bounded origin := by
  intro given X i p mode high act Z j l s w θ call visible ratio lower
  classical
  by_cases leading : ∀ δ, mode = .coarse δ → ∀ nz, Visible δ (X.leadingSize i nz)
  · obtain ⟨B⟩ := placement given X i p mode high act leading Z j l s w θ call visible ratio
    exact B.answer given.1 high act.1 lower compose
  · push_neg at leading
    obtain ⟨δ,eq,nz,no⟩ := leading
    subst mode
    rcases leading_visible_or_coarse given.1 given.2.1 insert room X i δ with visibleLead | coarse
    · exact (no (visibleLead nz)).elim
    · exact coarse

#print axioms bounded_of_leading_placement

end Hilbert16.CleanRoom.InductionCases
