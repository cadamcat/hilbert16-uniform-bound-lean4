import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.TerminalNextPrefix
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.Pending.TerminalRequestNext
import Hilbert16.Separation.Pending.TerminalRoom
import Hilbert16.Separation.TerminalRequest
/-!
# The terminal prefix on a later state

The last finite transition requests a later state on the same path with a
smaller ordinary room inside the coefficient room, the terminal child's collar
uses and a terminal transition budget larger than `a`, and recouples the prefix
there with fresh seams at its old joins.
Source: 03-separation.tex:106–112,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The terminal recoupling: a smaller ordinary room inside the coefficient rooms
(`exists_terminal_room`), the terminal request with it, its extension of the parent request,
the requested data on its later state (`terminalRequest_next_properties`), and the recoupled
prefix there (`exists_terminal_next_prefix`; its seam cutoffs need
`horizontal_phase`). The terminal coefficients are then bounded on the room.
Source: 03-separation.tex:93–94,496–498,1094–1099,1118–1150,1226–1238. -/
theorem exists_terminal_coupled_prefix {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V p ell),
      next.history = V.next G.history R' hr words ∧
      (∀ sign, next.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ next.request.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      (∀ sign, (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩ :
        PacketDomainUse m) ∈
          next.request.domainUses) ∧
      (∀ sign, ∃ budget, a < budget ∧
        (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
          next.request.transitions ∧
        ∃ K : Set (ComplexSpace n), IsCompact K ∧ next.request.ordinary.larger ⊆ K ∧
          ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
            c < max 0 budget + 1 →
              K ⊆ (C.coefficient sign (Function.update ell p c)).domain) := by
  obtain ⟨room, hsmaller, hlarger, hdomain, hzero, hK⟩ := exists_terminal_room G a earlier
  obtain ⟨next, hnext⟩ := exists_terminal_next_prefix G a last room hsmaller hlarger
  refine ⟨terminalRequest G a room, terminalRequest_extension G a room hsmaller hlarger,
    terminalRequest_heldDemandsKept G a room, next,
    hnext, ?_⟩
  have hreq : next.request = (V.state (V.next G.history (terminalRequest G a room)
      (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).request := by
    show (V.state next.history).request = _
    rw [hnext]
  rw [hreq]
  exact terminalRequest_next_properties G a room hsmaller hlarger hdomain hzero hK

end Hilbert16.Separation
