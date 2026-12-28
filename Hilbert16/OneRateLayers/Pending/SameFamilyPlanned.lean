import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom
/-!
# Planned responses of a raw jet from flag seeds

A flag seed fixes the lifts, backgrounds, logarithms and cutoffs of every member of a controlled
family; the raw labels of a raw jet are local functions of the independent inputs with those lifts,
so beyond the coverage threshold of the plan the jet evaluates them itself. Narrowing the family to
its covered part, the chart re-evaluation carries the raw bounds of the plan, hence differentiated
bounds with the plan's truncations, and the family label growth gives the growth of every growth
extension of the request.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- A raw jet whose plans cover far rooms and carry raw bounds on chart re-evaluations along families
with chart rooms, with bounded chart backgrounds and family label growth, has planned responses from
flag seeds. -/
theorem plannedResponses_of_chart (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) (g : PacketRequest m n k b → ℝ)
    (hcov : ChartFamilyCoverage J hm plan)
    (hchart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain)
    (hbg : ∀ R, ∃ M : ℝ, ∀ l, ∀ w ∈ (plan R).working.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (plan R).working.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (hraw : ∀ (R : PacketRequest m n k b) {ι : Type} (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
        (∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i)) →
        PacketFamilyCoverage T seed →
        ∃ B : RawPacketBounds T E', ∀ t ht, (B.transition t ht).truncation = (plan R).truncation t ht)
    (hgrowth : FamilyLabelGrowth J hm g)
    (hcut : ∀ c r, (J.cutoff c).domain r = {x | complexOrdinaryPart x ∈ E.domain})
    (hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s)
    (hrawtag : ∀ sign α (r : (J.raw sign α).Representative) (t : FlagLift F) x,
      x ∈ (J.raw sign α).domain r →
        ∃ s, (J.raw sign α).tag s = t ∧ x ∈ (J.raw sign α).domain s)
    (hbtpos : ∀ R l sign j t ht matchAt,
      0 < ((plan R).backgroundTruncation l sign j t ht matchAt).cutoff) :
    PlannedResponsesOn (J.toCore hm) plan (fun _ _ T => ∀ i, ChartTestRooms E (T.test i)) g :=
  plannedResponses_of_chart_from J hm plan g 0 (fun _ => Nat.zero_le _) 0
    (fun _ => (PacketRequest.minimumSideWeight_positive _).le) hcov hchart hbg hraw (hgrowth.growthFrom 0) hcut hrep hval hrawtag hbtpos

end Hilbert16.OneRateLayers
