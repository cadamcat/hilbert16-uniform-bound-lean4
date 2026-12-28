import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.OldJoinErrors
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.CoupledPieceSmooth
import Hilbert16.Separation.Pending.ReadyFilterAtTop
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.TerminalRequest
import Hilbert16.Separation.UniformFamilies
/-!
# The join errors of the terminal recoupling

At every join `j < p` the adjacent pieces of the terminal recoupling on the
later state differ by `O(exp (−c · joinCost j))`: the parent coupling's join
error holds on the later state (same path, same lifts, backgrounds agreeing to
Taylor order two).
Source: 03-separation.tex:270–294, 1118–1150.
-/

noncomputable section

namespace Hilbert16.Separation

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The selected predecessor and successor read their common collars
on the retained piece domains, with the same finite comparison threshold.
Source: 03-separation.tex:91–147,270–294,1065–1136. -/
theorem terminal_old_join_errors {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (room : OrdinaryRoom n b) (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family H₀ ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation
          ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).evaluation ())
          (coupledFormula sign j p ell)
          ((((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (terminalRequest G a room)
              (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients ell j⟩))
        (j : Fin m) (hj : j < p) (z : ℂ),
        z ∈ (((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).geometry.room sign j).collar →
        H.Ready ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).path z.re →
        ‖(piece j hj.le).jet [] z -
          (piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          K * Real.exp (-c * ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).path.joinCost j z.re) :=
  Hilbert16.PackageProofs.TerminalIsolation.terminal_old_join_errors G a room hsmaller hlarger

end Hilbert16.Separation
