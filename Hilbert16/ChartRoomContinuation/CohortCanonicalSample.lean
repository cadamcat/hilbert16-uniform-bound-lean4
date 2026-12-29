import Hilbert16.ChartRoomContinuation.CohortWorkingRooms
import Hilbert16.ChartRoomContinuation.CohortRetainedMarks
/-! # Cohort samples with local copies at the selected chart marks -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

open private atomicContext_rawRetag from Hilbert16.ChartRoomContinuation.CohortRetainedMarks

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
local notation "src" => (fun R => frameContextSourceRequest X.packet.core
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "Datum" => atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
local notation "Admission" => atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit

/-- A local copy of each requested raw germ at the selected mark suffices
for sample incidence and chart admission. Source: `04-calculus.tex:90–122,223–241,663–694`. -/
theorem atomicFramePayload_sampleAtoms_of_selected_germs
    {Q R : Req} {κ : Type}
    {B : ControlledPacketTests H.signature H.point ((Datum).plan Q).working κ}
    {B' : ControlledPacketTests H.signature H.point ((Datum).plan R).working κ}
    (old : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B.test i))
    (base : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B'.test i))
    (admitted : (Admission).accepts R κ B' base)
    {atoms : List (PacketAtom (framePolyPayloadCore A p Z))} {points : κ → ℂ}
    {K : ComplexPathLiftControl} (out : SelectedRooms («D» := Datum) X.extension B B' points K)
    (germs : ∀ i, RawSampleGerms (old i) (base i) atoms (points i))
    (someRoom : ∀ i, ∃ sign j, points i ∈ ((B.test i).geometry.room sign j).domain)
    (incident : ∀ i atom, atom ∈ atoms → points i ∈ atom.domain (old i)) :
    ∃ evaluation : ∀ i, PacketEvaluation (framePolyPayloadCore A p Z) (B'.test i),
      SampleAtoms («D» := Datum) old evaluation atoms points ∧ (Admission).accepts R κ B' evaluation := by
  classical
  have frame := (framePolyPayloadAtom A p Z).backgroundAtlas_frame.trans X.packet.backgroundAtlas_frame
  have logarithm := (framePolyPayloadAtom A p Z).logarithm_frame.trans X.packet.logarithm_frame
  have tested (i : κ) : points i ∈ (B'.test i).ordinary.domain ∩ (B'.test i).path.domain := by
    obtain ⟨sign, j, hz⟩ := someRoom i
    have kept := out.bands i sign j hz
    exact ⟨((B'.test i).room_ordinary_range kept).1, (B'.test i).geometry.path_domain sign j kept⟩
  have sample (i : κ) := chartSample_evaluation_of_rawGerms frame logarithm (old i) (base i) atoms
    (tested i) (out.input i).symm (congrFun (out.freeLog i) (points i)).symm (out.bands i) (germs i)
  choose ev lift result using sample
  obtain ⟨context, background, original, members⟩ := admitted
  exact ⟨ev, ⟨fun i a ha => (result i a ha (incident i a ha)).1,
    fun i a ha => (result i a ha (incident i a ha)).2⟩,
    ⟨context, background, fun i => (original i).trans (lift i).symm, members⟩⟩

end Hilbert16.FramePolynomial.ChartRoomAssembly
