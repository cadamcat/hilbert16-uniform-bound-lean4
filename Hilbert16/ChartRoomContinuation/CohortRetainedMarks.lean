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
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartRetainedFlagMarks
import Hilbert16.ChartRoomContinuation.CohortPayloadEvaluation
import Hilbert16.ChartRoomContinuation.CohortPayloadSampleFamily
import Hilbert16.ChartRoomContinuation.CohortRoomRawEvaluation
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.SameFamilyPlannedFrom.CoverageCut
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.FrameBackgroundEvaluation
/-! # Payload samples at the band marks of the original cohort -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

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


private theorem atomicContext_rawRetag (P : AtomicFrameCohort X) :
    ∀ sign α (r : (X.packet.core.raw sign α).Representative) (mark : FlagLift H.signature) x,
      x ∈ (X.packet.core.raw sign α).domain r →
        ∃ s, (X.packet.core.raw sign α).tag s = mark ∧ x ∈ (X.packet.core.raw sign α).domain s := by
  have core := P.joint_core
  rw [core]
  change ∀ sign α (r : (P.base.core.raw sign α).Representative) (mark : FlagLift H.signature) x,
      x ∈ (P.base.core.raw sign α).domain r →
        ∃ s, (P.base.core.raw sign α).tag s = mark ∧ x ∈ (P.base.core.raw sign α).domain s
  obtain ⟨d, K, model, input, word, array, J, hm, eq, retag⟩ := P.baseSource.rawSource
  rw [← eq]
  exact retag

/-- On the selected tests carrying defined original free marks, the full
context evaluation, cohort seeds and sample atoms can all keep those band
marks. The actual prepared recipe then supplies the polynomial raws.
Source: `03-separation.tex:91–112`, `04-calculus.tex:90–158,223–241,245–313,663–817`. -/
theorem atomicFramePayload_sampleAtoms_of_retained_free_marks
    (restrictions : PlannedResponseStartRestrictions D)
    {Q R : Req} {κ : Type}
    {B : ControlledPacketTests H.signature H.point ((Datum).plan Q).working κ}
    {B' : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ}
    (old : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B.test i))
    {atoms : List (PacketAtom (framePolyPayloadCore A p Z))} {points : κ → ℂ}
    {K : ComplexPathLiftControl} (out : SelectedRooms («D» := Datum) X.extension B B' points K)
    (someRoom : ∀ i, ∃ sign j, points i ∈ ((B.test i).geometry.room sign j).domain)
    (incident : ∀ i atom, atom ∈ atoms → points i ∈ atom.domain (old i))
    (range : ∀ i sign j, ((B'.test i).geometry.room sign j).domain ⊆
      chartFramePreimage (B'.test i) X.extension.domain)
    (previous : ∀ i, PacketEvaluation X.packet.core
      (frameTestRetype (S := (framePolyPayloadControlPlan A p Z Q).working)
        (Q := ((D).plan (framePolyPayloadContextRequest A p Z prepare src Q)).working) (B.test i)))
    (original : ∀ i, (previous i).lift = (old i).lift)
    (marks : ∀ i, RetainedChartFreeMarks X.packet (previous i)
      (frameTestRetype (S := (framePolyPayloadControlPlan A p Z R).working)
        (Q := ((D).plan (framePolyPayloadContextRequest A p Z prepare src R)).working) (B'.test i))) :
    ∃ evaluation : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B'.test i),
      SampleAtoms («D» := Datum) old evaluation atoms points ∧ (Admission).accepts R κ B' evaluation := by
  let J := framePolyPayloadContextRequest A p Z prepare src R
  let family := frameTestsRetype (S := (framePolyPayloadControlPlan A p Z R).working)
    (Q := ((D).plan J).working) B'
  have chart (i : κ) : ChartTestRooms X.extension (family.test i) := out.rooms.1 i
  obtain ⟨threshold, numeric, coverage⟩ := X.packet.family_coverage J family chart
  have selected (i : κ) : ∃ evaluation : PacketEvaluation X.packet.core (family.test i),
      ChartFrameBackgroundEvaluation X.extension X.packet.regular evaluation ∧
        evaluation.lift = (old i).lift := by
    obtain ⟨flag, keep⟩ := chartFrame_flagEvaluation_of_retained_marks X.packet (previous i)
      (marks i) (chart i) (range i)
    obtain ⟨cut, _, ready, _⟩ := PlannedFrom.coverage_cut (family.test i) threshold numeric
    have eventual : ∀ᶠ u in atTop, threshold.Ready (family.test i).path u :=
      (eventually_gt_atTop cut).mono (fun u hu => ready u hu)
    obtain ⟨raw⟩ := chartFrame_rawEvaluation_on_rooms_of_retag (atomicContext_rawRetag P)
      X.packet.regular X.packet.backgroundAtlas_frame flag (fun _ => some (family.test i).path)
      threshold (coverage i) eventual (range i)
    obtain ⟨evaluation, lift, background⟩ := frameBackgroundEvaluation_exists X.extension X.packet.regular
      X.packet.backgroundAtlas_frame (family.test i) (range i) (flag.extend raw)
    exact ⟨evaluation, background, lift.trans (keep.trans (original i))⟩
  choose context background keep using selected
  obtain ⟨evaluation, admitted, lift⟩ := atomicFramePayload_evaluation_of_selectedContext
    P hstates prepare refines W L prepareWords A index hindex p Z fit restrictions R B'
    context out.rooms.1 background
  exact atomicFramePayload_sampleAtoms_of_retained_marks P hstates prepare refines W L prepareWords A index hindex p Z fit
    old evaluation admitted out (fun i => (keep i).symm.trans (lift i).symm) someRoom incident

#print axioms atomicFramePayload_sampleAtoms_of_retained_free_marks

end Atomic

end Hilbert16.FramePolynomial.ChartRoomAssembly
