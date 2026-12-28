import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedAims
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedProbes
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRebase
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedTargets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
/-! # Forward production on the prepared window histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 4500000 in
/-- Uniform forward production on the prepared scalar's actual selected
histories. Targets, probes, aims and later replies all use that same
path supply and the common rate constant two.
Source: `03-separation.tex:91–112,1131–1166,1211–1299,1335–1392`;
`04-calculus.tex:42–77,223–241,288–304,704–794`. -/
def PreparedScalarAnswers.windowForwardProduction
    (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let plan := fun R => (P.cuts (first R)).plan (paid R)
    let H := P.windowHistoryStates first paid joins service regime within below
    UniformForwardAnchorProduction C plan H.availability := by
  let H := P.windowHistoryStates first paid joins service regime within below
  let cert (R : PacketRequest m n k b) (S : SelectedHistoryFamily H.availability 2 R) : Prop :=
    ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation
  let targets := P.exists_profiledWindowTargets first paid joins service regime within below
  refine {
    targets := fun _ => regime.targets_nonempty _
    growthBound := growth
    growthBound_sameShape := shape
    rateConstant := 2
    rateConstant_positive := by norm_num
    produce := ?_
    next_growth := fun h R later words L ext =>
      H.availability_growth (H.availability.next h R later words) L
        (ext.refines.trans (H.availability.requested h R later words))
    subspace_produce := targets
    certified := cert
    certified_background := by
      rintro _ _ ⟨a, rfl, _⟩
      exact P.background a
    certified_background_later := by
      rintro _ _ ⟨a, rfl, _⟩ Q later _ fit
      exact P.later_background a later fit
    certified_growth := ?_
    forward_families := ?_ }
  · intro R T
    obtain ⟨I, _, _, bounds, geo, forward, rate, grows, history, reads⟩ :=
      targets 0 Fin.elim0 R T (fun _ j => Fin.elim0 j)
    exact ⟨I, bounds, geo, forward, rate, grows, history, reads⟩
  · intro R S passed L ext
    obtain ⟨_, _, held⟩ := passed
    exact held.labels L ext.refines
  · have later := P.windowHistories_rebase first paid joins service regime within below window backgrounds
    have common : CertifiedRebaseClause H.availability 2 growth cert := RebaseWithRoomInclusions.clause later
    exact ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause H.availability _ growth cert common,
      fun K _ nbhd => P.windowHistories_probes first paid joins service regime within below nbhd,
      P.windowHistories_aimed first paid joins service regime within below, common⟩

#print axioms PreparedScalarAnswers.windowForwardProduction

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
