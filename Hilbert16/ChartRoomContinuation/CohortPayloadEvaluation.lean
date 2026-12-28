import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortSelectedEvaluations
import Hilbert16.ChartRoomContinuation.SelectedPayloadHistories
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadFromSeededFamily
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.Plan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Payload evaluation on a selected chart family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates
open private frameTestRetype_overlay from Hilbert16.ChartRoomContinuation.SelectedPayloadHistories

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
local notation "Src" => atomicFramePayloadSource P
local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit


private theorem castEvaluation_lift {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} (test : T = U) (E : PacketEvaluation C T) :
    (test ▸ E : PacketEvaluation C U).lift = E.lift := by
  cases test
  rfl

/-- The selected context and its original cohort evaluate the polynomial on
the selected tests of its contextual plan. The same seeds certify admission.
Source: `03-separation.tex:91–112`, `04-calculus.tex:90–158,245–313`. -/
theorem atomicFramePayload_evaluation_of_selectedContext
    (restrictions : PlannedResponseStartRestrictions D)
    (R : Req) {κ : Type} (B : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ)
    (context : ∀ i, PacketEvaluation X.packet.core
      (frameTestRetype (S := (framePolyPayloadControlPlan A p Z R).working)
        (Q := ((D).plan (framePolyPayloadContextRequest A p Z prepare src R)).working) (B.test i)))
    (rooms : ∀ i, ChartTestRooms X.extension (B.test i))
    (background : ∀ i, ChartFrameBackgroundEvaluation X.extension X.packet.regular (context i)) :
    ∃ evaluation : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B.test i),
      (Admission).accepts R κ B evaluation ∧ ∀ i, (evaluation i).lift = (context i).lift := by
  let K := (framePolyPayloadControlPlan A p Z R).working
  let Q := framePolyPayloadContextRequest A p Z prepare src R
  let O := ((D).plan Q).working
  let family := frameTestsRetype (S := K) (Q := O) B
  have fits : (prepare (src K)).Refines O :=
    (framePolyBase_refines prepare (src K) R).trans ((D).plan Q).refines
  have chart (i : κ) : ChartTestRooms X.extension (family.test i) := rooms i
  have members := P.evaluations_of_selectedContexts restrictions Q family context chart background
  have seeds (x : Option P.Index) : ∃ ev : ∀ i, PacketEvaluation (Src x).core (family.test i),
      (∀ i, (Src x).Good O (family.test i) (ev i)) ∧ ∀ i, (ev i).lift = (context i).lift := by
    cases x with
    | none => exact ⟨context, fun i => ⟨background i, chart i⟩, fun _ => rfl⟩
    | some j =>
      obtain ⟨ev, bg, lift⟩ := members j
      exact ⟨ev, fun i => ⟨bg i, chart i⟩, lift⟩
  obtain ⟨href, ev, _, lift, _⟩ :=
    framePolyPayload_of_seededFamily D Src prepare refines W L A index hindex p Z K O fits
      ⟨Q, rfl⟩ family context seeds
  let test (i : κ) := frameTestRetype_overlay (B.test i) href
  let evaluation (i : κ) : PacketEvaluation (framePolyPayloadCore A p Z) (B.test i) :=
    test i ▸ ev i
  have keep (i : κ) : (evaluation i).lift = (context i).lift :=
    (castEvaluation_lift (test i) (ev i)).trans (lift i)
  exact ⟨evaluation, ⟨context, background, fun i => (keep i).symm, members⟩, keep⟩

#print axioms atomicFramePayload_evaluation_of_selectedContext

end Atomic

end Hilbert16.FramePolynomial.ChartRoomAssembly
