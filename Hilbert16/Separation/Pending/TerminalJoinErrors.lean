import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.TerminalOldJoinErrors
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.TerminalRequest
import Hilbert16.Separation.UniformFamilies
/-!
# Join errors of the terminal recoupling on the later state

On the later state of the terminal request, adjacent pieces of the recoupling
at level `p` differ on every collar by `O(exp (−c · joinCost))`: the old join
errors of the parent coupling, transported to the later state (same path,
same lifts, backgrounds agreeing to Taylor order two).
Source: 03-separation.tex:270–294, 1118–1150.
-/

noncomputable section

namespace Hilbert16.Separation

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Assembly: the join bounds `terminal_old_join_errors`, combined by
`pieceJoinErrors_of_bounds`. -/
theorem exists_terminal_piece_join_errors {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (room : OrdinaryRoom n b)
    (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family H₀ ∧
      ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation
          ((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).evaluation ())
          (coupledFormula sign j p ell)
          ((((V.state (V.next G.history (terminalRequest G a room) (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (terminalRequest G a room)
              (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients ell j⟩)),
        ∃ J : PieceJoinErrors piece H, J.joinConstant ≤ K ∧ β ≤ J.joinPrecision := by
  obtain ⟨H₀, hgate, K, c, hK, hc, hold⟩ :=
    terminal_old_join_errors G a room hsmaller hlarger
  refine ⟨H₀, hgate, K, c, hK, hc, ?_⟩
  intro H habove sign piece
  refine ⟨{
    joinConstant := K
    joinConstant_positive := hK
    joinPrecision := c
    joinPrecision_positive := hc
    join_error := ?_
  }, le_rfl, le_rfl⟩
  intro j hj z hz hready
  exact hold H habove sign piece j hj z hz hready.2

end Hilbert16.Separation
