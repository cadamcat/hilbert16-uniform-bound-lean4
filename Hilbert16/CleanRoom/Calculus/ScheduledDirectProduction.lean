import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedAims
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedProbes
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedTargets
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledDirectAims
import Hilbert16.CleanRoom.Calculus.ScheduledDirectPlan
import Hilbert16.CleanRoom.Calculus.ScheduledDirectRebase
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.RequestRooms.AngularRooms
/-! # Forward production from the common scalar windows

The anchor profiles, fixed probes and aimed families are read at the
actual reference requests. The same supply contains the entire
family after each permitted common shift.
Source: `03-separation.tex:91–147,191–205,1131–1166,1211–1299,1335–1392`,
`04-calculus.tex:34–77,199–241,704–817,927–939,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : ScheduledScalarData V.carrier C growth}
  (B : DirectWindowPlan P near) (advance : DirectWindowState.Continues P near)

abbrev Rebases : Prop :=
  RebaseWithRoomInclusions (B.supply advance) 2 growth (B.certified advance) True

theorem rebase (move : B.Rebases advance) :
    CertifiedRebaseClause (B.supply advance) 2 growth (B.certified advance) := by
  exact RebaseWithRoomInclusions.clause move

set_option maxHeartbeats 3200000 in
def production (move : B.Rebases advance) : UniformForwardAnchorProduction C B.firstPlan (B.supply advance) := by
  have targets := P.windowReading.exists_profiledWindowTargets_withReference B.first B.paid
    (B.supply advance) (B.aims advance) B.joins B.service B.regime B.within B.below
  refine {
    targets := fun _ => B.regime.targets_nonempty _
    growthBound := growth
    growthBound_sameShape := B.shape
    rateConstant := 2
    rateConstant_positive := by norm_num
    produce := ?_
    next_growth := fun h R later kept L ext =>
      (B.states advance).availability_growth ((B.supply advance).next h R later kept) L
        (ext.refines.trans ((B.supply advance).requested h R later kept))
    subspace_produce := ?_
    certified := B.certified advance
    certified_background := ?_
    certified_background_later := ?_
    certified_growth := ?_
    forward_families := ?_ }
  · intro R T
    obtain ⟨I, _, _, bounds, geo, forward, rate, grows, _, history, reads⟩ :=
      targets 0 Fin.elim0 R T (fun _ j => Fin.elim0 j)
    exact ⟨I, bounds, geo, forward, rate, grows, history, reads⟩
  · intro d M R T inside
    obtain ⟨I, profile, plane, bounds, geo, forward, rate, grows, _, history, reads⟩ := targets d M R T inside
    exact ⟨I, profile, plane, bounds, geo, forward, rate, grows, history, reads⟩
  · rintro _ _ ⟨a, rfl, _⟩
    exact P.background a
  · rintro _ _ ⟨a, rfl, _⟩
    exact B.selected.backgroundLater a
  · intro R S passed L ext
    obtain ⟨_, _, held⟩ := passed
    exact held.labels L ext.refines
  · have common := B.rebase advance move
    exact ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _ common,
      fun _ _ nbhd => P.windowReading.windowHistories_probes B.first B.paid (B.supply advance)
        (B.aims advance) B.joins B.service B.regime B.within B.below nbhd,
      P.windowReading.windowHistories_aimed B.first B.paid (B.supply advance)
        (B.aims advance) B.joins B.service B.regime B.within B.below, common⟩

def datum (move : B.Rebases advance)
    (order : ℕ) (coherence : PacketCoherence C order B.firstPlan) : PacketData C :=
  packetDatumOnReservedCarriedHistories V.carrier B.regime B.firstPlan (fun R => P.ordinary (B.first R))
    order coherence (B.supply advance) (B.production advance move) growth rfl
    B.reserve B.reserve_nonnegative B.firstReplies

#print axioms rebase
#print axioms production
#print axioms datum

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.DirectWindowPlan
