import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.CohortOccurrenceAssembly
import Hilbert16.ChartRoomContinuation.CohortRecipeNativeOperands
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Cohort continuation on concrete native recipes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

section Atomic

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
  (P : AtomicFrameCohort X)
  (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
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

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point
local notation "D" => X.packet.data
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit

local notation "Core" => framePolyPayloadCore A p Z

/-- The selected original cohort packets supply their operand germs at
all requested occurrences of a polynomial in those packets.
Source: `04-calculus.tex:95–109,223–241,245–313,795–817`. -/
theorem cohortOccurrenceOperandGerms_of_native
    (sources : AtomicFrameCohortConcretePlanSources P)
    (native : ∀ e, A.core e = X.packet.core ∨ P.Contains (A.core e)) :
    CohortOccurrenceOperandGerms P hstates prepare refines W L prepareWords A index hindex p Z fit := by
  intro R Q κ B B' old base _ _ points K _ _ i sign j α _ _ _ β _ e
  exact cohortNativeOperand_sampleGermCopies sources (native e) sign ⟨j.castSucc, β⟩
    ((old i).lift sign j) ((base i).lift sign j) ((B.test i).input (points i))

/-- A fitted polynomial whose operands are the actual cohort context or
its original packets has the registered chart continuation at its raw
occurrences. Source: `03-separation.tex:91–112,142–147,1211–1287`;
`04-calculus.tex:95–109,223–241,245–313,795–817`. -/
theorem atomicFramePayload_chartLifts_of_nativeOperands
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions D)
    (native : ∀ e, A.core e = X.packet.core ∨ P.Contains (A.core e)) :
    ChartRoomLifts Datum X.extension Admission
      (FramePolyPayloadReady D hstates (atomicFramePayloadSource P) prepare refines W L prepareWords A index hindex p Z fit) :=
  atomicFramePayload_chartLifts_of_occurrenceOperands P hstates prepare refines W L prepareWords A index hindex
    p Z fit sources restrictions
    (cohortOccurrenceOperandGerms_of_native P hstates prepare refines W L prepareWords A index hindex p Z fit sources native)

end Atomic

#print axioms cohortOccurrenceOperandGerms_of_native
#print axioms atomicFramePayload_chartLifts_of_nativeOperands

end Hilbert16.FramePolynomial.ChartRoomAssembly
