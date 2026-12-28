import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThroughTheta
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The inside part of the analytic core from sequences

The estimates inside the contours have constants of each response. Their ceiling of the retained angles and their
ceiling of the other angles are chosen with the words, before the later request: the inside placement compares the
response with a terminal family whose angles below the band are fixed before the ceiling, so that the family is less
vertical there than every response. Every configuration of the core with its angles below these ceilings gives its
response, on which the bounds, the limits and the free decay follow from their sequence forms. The gaps of the response on the owning fringes are an input: inside
band `j` the points of the fringe of band `j - 1` below the selected collars are reached only through them.
Source: `03-separation.tex:1335–1427`; `04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The inside part of the analytic core from the sequence forms on the response of every configuration whose retained
angles are below a ceiling and whose other angles are below an angle, chosen with the words and the order bound, and
whose side weight is at least a lower bound chosen with the words, for a positive scalar.
Source: `03-separation.tex:1335–1427`; `04-calculus.tex:540–605`. -/
theorem insideCore_of_sequences {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    (sequences : CertifiedThroughTheta D → C.tree.array.IsPositive → ZeroPrefixBranches C →
      ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
        ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (lead : ℝ),
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∃ lower : ℝ, ∀ bound : ℕ,
          ∃ (ceiling : Fin m → ℝ) (angle : ℝ), (∀ j, 0 < ceiling j) ∧ 0 < angle ∧
          ∀ c : CoreConfiguration D continuation room words, c.bound = bound →
            lower ≤ (D.plan c.Q).working.minimumSideWeight →
            (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ ceiling j) →
            (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ angle) →
            ZeroPrefixGaps c.request' c.O →
            InsideBoundSequences c.request' c.O lead ∧ InsideLimitSequences c.request' c.O lead ∧
              InsideFreeSequences c.request' c.O lead) :
    InsideCore D continuation := by
  intro through positive branches request germ
  obtain ⟨room, roomOpen, roomGerm, serve⟩ := sequences through positive branches request germ
  refine ⟨room, roomOpen, roomGerm, fun asked => ?_⟩
  obtain ⟨J, lead, serveAsked⟩ := serve asked
  refine ⟨J, lead, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lower, serveWords⟩ := serveAsked words keeps inside jet taylor
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, angle, ceilingPos, anglePos, serveBound⟩ := serveWords bound
  refine ⟨ceiling, ceilingPos, fun request' before retained joinGaps => ⟨angle, anglePos, ?_⟩⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets gaps
  let c : CoreConfiguration D continuation room words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := covers, angular := angular,
      carried := carried, cap := cap, rooms := rooms, taylor := taylor, rateGap := rateGap, O := O,
      keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  obtain ⟨bounds, limits, free⟩ := serveBound c rfl side retained angles gaps
  exact ⟨zeroPrefixJetBoundsInside_of_sequences bounds, zeroPrefixJetLimitsInside_of_sequences limits,
    zeroPrefixFreeDecayInside_of_sequences free⟩

#print axioms insideCore_of_sequences

end Hilbert16.CleanRoom
