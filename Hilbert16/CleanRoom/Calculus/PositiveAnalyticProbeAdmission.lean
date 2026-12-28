import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeRequest
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Admission bounds for selected analytic cleanup probes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A cleanup reply in the selected class with a bound on the admission
distance of the preparation producing that very reply.
Source: `03-separation.tex:91–147` and `04-calculus.tex:42–77,795–855`. -/
abbrev CleanupProbeReplyWithReserve {C : PacketCore Tag F n b} (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (R representative : PacketRequest m n k b) (ceiling : Fin m → ℝ) (lead : ℝ)
    (admission : PacketRequest m n k b → ℝ) (bound : ℝ) : Prop :=
  ∀ frame : PacketRequest m n k b, representative.SameBeforeCeiling frame →
    ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
      (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling j) (frame.maximumJoinEpsilon j) / 4) →
      ∀ (reserve : ℝ) (nonnegative : 0 ≤ reserve),
        let probe := cleanupProbeAtFrameCeiling R' nonnegative frame.maximumJoinEpsilon frame.maximumJoinEpsilon_positive
        ∃ prepared : PacketRequest m n k b,
          let W := (D.plan prepared).working
          probe.Refines W ∧ frame.SameBeforeCeiling W ∧
          (∀ j, W.maximumJoinEpsilon j ≤ frame.maximumJoinEpsilon j) ∧
          (∀ j ∈ R'.retainedJoins, W.maximumJoinEpsilon j = 4 * R'.maximumJoinEpsilon j) ∧
          admission prepared ≤ bound ∧
          RepliesAfterUsing .bounded D continuation mark prepared probe (sourceCleanupCut C probe) lead

end Hilbert16.CleanRoom.PositiveAnalytic
