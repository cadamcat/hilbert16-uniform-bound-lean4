import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.AtomicPayloadSupply
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadAnchorLaws
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.PreparedCohortRecipes
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.AtomicCohortRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPayloadNumericalReplies
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedResponsePath
/-! # Uniform data for prepared atomic polynomial payloads

Source: `03-separation.tex:91–112,1211–1287`, `04-calculus.tex:46–77,223–241,245–313`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

variable (P : AtomicFrameCohort X)

variable (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
  (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
    PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
  (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom X.packet.core)
  (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple X.packet.core s) (index : Fin s → ι)
  (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
  (fit : FramePolyPayloadLaterFit prepare A p Z
    (fun e => L.growthBound (index e)) L.contextGrowthBound)

local notation "Src" => atomicFramePayloadSource P

local notation "Payload" => framePolyCutPayloadData X.packet.data hstates Src prepare refines W L prepareWords A index hindex p Z fit
local notation "Core" => framePolyPayloadCore A p Z

include hstates hindex fit prepareWords in
/-- Numerical replies on the original prepared polynomial, together
with its continuation and anchor laws on the same core. -/
theorem atomicFramePolyPayload_uniformDatumLaw
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions X.packet.data)
    (starts : CertifiedFamilyStartRestrictions X.packet.data.uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains X.packet.data.uniform_forward_anchors)
    (recipes : ChartRoomAssembly.PreparedCohortRecipes P L index) :
    UniformDatumLaw Core := by
  letI : Finite P.Index := P.finite
  let payload := Payload
  have rates : ∀ R, PlanRateGap (X.packet.data.plan R).toQuantitativePacketPlan := by
    intro R e included
    change e ∈ (X.packet.data.plan R).comparisons at included
    rw [X.comparisons] at included
    exact (List.not_mem_nil included).elim
  let replies := framePolyCutPayload_numericalReplies X.packet.data hstates Src prepare refines W L prepareWords
    A index hindex p Z fit X.extension rates (atomicFrameCohort_testwiseRooms P).family_iff
  let datum := packetDataOfNumericalReplies payload replies
  let path := (atomicFramePolyPayload_pathSupply P hstates prepare refines W L prepareWords
    A index hindex p Z fit sources restrictions recipes).val
  have continued : Nonempty (RoomComplexPathSupply Core datum) :=
    RoomComplexPathSupply.of_same_controls (D := payload) (E := datum) rfl rfl HEq.rfl rfl path
  have payloadRates : ∀ R, PlanRateGap (payload.plan R).toQuantitativePacketPlan := by
    intro R e included
    let base := framePolyBase prepare
      (frameContextSourceRequest X.packet.core (frameJointRequest A p
        (fun i => L.growthBound (index i)) L.contextGrowthBound
        (framePolyControlPlan A p X.packet.data R).working)) R
    change e ∈ (X.packet.data.plan base).comparisons at included
    exact rates base e included
  exact ⟨datum,continued,
    framePolyCutPayload_startRestrictions X.packet.data hstates Src prepare refines W L prepareWords A index hindex p Z fit starts,
    framePolyCutPayload_rebaseDomains_onData X.packet.data hstates Src prepare refines W L prepareWords A index hindex p Z fit rebases,
    framePolyCutPayload_labelGrowth X.packet.data hstates Src prepare refines W L prepareWords A index hindex p Z fit,
    fullForwardData_of_numericalReplies payload payloadRates replies⟩

#print axioms atomicFramePolyPayload_uniformDatumLaw

end Hilbert16.FramePolynomial
