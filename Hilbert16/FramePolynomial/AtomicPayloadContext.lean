import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.AtomicCohortRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Test and evaluation rooms of an atomic framed polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

def atomicFramePayloadSource (P : AtomicFrameCohort X) :
    Option P.Index → SeededFrameAtom X.packet.core :=
  fun o => chartFrameSource X.extension X.packet.regular
    (Option.elim o (FrameAtom.context X.packet.core) P.member)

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

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point
local notation "D" => X.packet.data
local notation "Src" => atomicFramePayloadSource P

local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "base" => framePolyContextRequest D A p prepare src
local notation "payloadBase" => framePolyPayloadContextRequest A p Z prepare src
local notation "Payload" => framePolyCutPayloadData D hstates Src prepare refines W L prepareWords A index hindex p Z fit

/-- The framed polynomial keeps its native response and the
cohort's chart rooms. Source: `03-separation.tex:91–112`,
`04-calculus.tex:46–77,128–133,245–313`. -/
def atomicFramePolyPayload_contextualData : PacketData (framePolyPayloadCore A p Z) :=
  Payload

/-- The retyped family on the common base has the same chart rooms.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,245–313`. -/
theorem atomicFramePolyPayload_rooms (R : Req) (κ : Type)
    (tests : ControlledPacketTests H.signature H.point ((Payload).plan R).working κ) :
    (Payload).familyRooms R κ tests ↔ ∀ i, ChartTestRooms X.extension (tests.test i) :=
  (atomicFrameCohort_testwiseRooms P).family_iff (base R) κ
    (frameTestsRetype (S := (framePolyControlPlan A p D R).working)
      (Q := ((D).plan (base R)).working) tests)

local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit

theorem atomicFramePolyPayload_working_eq (R : Req) :
    ((Datum).plan R).working =
      (framePolyPayloadControlPlan A p Z R).working.frameOverlay
        ((D).plan (payloadBase R)).working := rfl

/-- An admitted evaluation has its original context and all the original
cohort seeds at the same tests and band tags. Each further polynomial
calculation can use those same frame evaluations.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122,245–313. -/
def atomicFramePolyPayload_evaluations : DatumEvaluationRooms (framePolyPayloadCore A p Z) Datum where
  accepts R _ tests ev :=
    let family := frameTestsRetype (S := (framePolyPayloadControlPlan A p Z R).working)
      (Q := ((D).plan (payloadBase R)).working) tests
    ∃ context : ∀ i, PacketEvaluation X.packet.core (family.test i),
      (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (context i)) ∧
      (∀ i, (context i).lift = (ev i).lift) ∧
      ∀ j : P.Index, ∃ seed : ∀ i, PacketEvaluation (P.member j).core (family.test i),
        (∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (seed i)) ∧
        ∀ i, (seed i).lift = (context i).lift

end Hilbert16.FramePolynomial
