import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.JointChartResponseTransport
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
/-! # Exact start restrictions on installed joint responses

Replacing a request's ordinary room changes only its admissibility proofs.
The supplied response keeps its path, ordinary input, determinations and
exact left cuts when installed on the joint core.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Restore the smaller ordinary-room request without changing any part
of an exact angular-start restriction. All geometric cuts are retained.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/
theorem packetTestStartRestriction_reroomUp
    {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ}
    {T : PacketTest F n b (reroom W O w)} {U : PacketTest F n b W}
    (hl : O.larger ⊆ W.ordinary.larger)
    (hdom : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
      z ∈ U.ordinary.domain ∧ U.ordinary.value z ∈ O.larger)
    (hsw : max W.minimumSideWeight w ≤ U.geometry.sideWeight)
    {start anchor : ℝ}
    (restriction : PacketTestStartRestriction (reroomTestDown T hl) U start anchor) :
    PacketTestStartRestriction T (reroomTestUp U hdom hsw) start anchor := by
  exact {
    path := restriction.path
    ordinary := restriction.ordinary
    anchor := restriction.anchor
    input := restriction.input
    start := restriction.start
    determination := restriction.determination
    sideDefining := restriction.sideDefining
    sideWeight := restriction.sideWeight
    sidePower := restriction.sidePower
    epsilon := restriction.epsilon
    constant := restriction.constant
    error := restriction.error
    jetOrder := restriction.jetOrder
    polylogPower := restriction.polylogPower
    bufferPower := restriction.bufferPower
    rooms := restriction.rooms
    domains := restriction.domains
    collars := restriction.collars
    fringes := restriction.fringes }

/-- The literal installed response has the supplied response's exact
member-dependent starts and anchors, with no second restriction or choice.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem jointResponseOfSupplied_startRestriction
    {β : Type} [Fintype β] {core : PacketCore Tag F n b}
    {member : β → PacketCore Tag F n b}
    {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
    {A : ControlledPacketTests F b (reroom W O w) ι}
    {seed : ∀ i, PacketFlagEvaluation (jointFrameCore core member) (A.test i)}
    (hl : O.larger ⊆ W.ordinary.larger)
    (response : FlagPacketResponse (reroomFamilyDown A hl)
      (fun i => flagEvalOfJoint (reroomFlagEvalDown hl (seed i))))
    {start anchor : ι → ℝ}
    (restriction : ∀ i, PacketTestStartRestriction
      ((reroomFamilyDown A hl).test i) (response.family.test i) (start i) (anchor i)) :
    ∀ i, PacketTestStartRestriction (A.test i)
      ((jointResponseOfSupplied hl response).family.test i) (start i) (anchor i) := by
  intro i
  exact packetTestStartRestriction_reroomUp hl _ _ (restriction i)

end Hilbert16.RawPackets
