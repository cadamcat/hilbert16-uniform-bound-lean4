import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.CohortPayloadEvaluation
import Hilbert16.ChartRoomContinuation.ChartSampleAtoms
import Hilbert16.ChartRoomContinuation.PayloadSameMarkGerms
/-! # Payload samples at the band marks of the original cohort -/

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

end Atomic

end Hilbert16.FramePolynomial.ChartRoomAssembly
