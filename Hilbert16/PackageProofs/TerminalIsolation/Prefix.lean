import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Recoupling
import Hilbert16.PackageProofs.TerminalIsolation.Request
import Hilbert16.PackageProofs.TerminalIsolation.RequestData
import Hilbert16.Retest.FormalArray
/-!
# The terminal prefix with its actual coefficient room

Choose one common room for the earlier zero coefficients and recouple on
the corresponding continuation. The same later request retains both collar
uses and the finite transition budget with its compact coefficient room.
Source: 03-separation.tex:93–112,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Produce the native prefix and the coefficient and transition data on its
own requested room, from the earlier ordinary zero germs. -/
theorem exists_terminal_coupled_prefix {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (earlier : ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0) :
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
  obtain ⟨room, hs, hl, hdata, _⟩ := exists_terminal_request_data G a earlier
  obtain ⟨next, hnext⟩ := exists_terminal_recoupling G a room hs hl
  refine ⟨terminalRequest G a room, terminalRequest_extension G a room hs hl,
    terminalRequest_heldDemandsKept G a room, next,
    hnext, ?_⟩
  have hreq : next.request = (V.state (V.next G.history (terminalRequest G a room)
      (terminalRequest_extension G a room hs hl) (terminalRequest_heldDemandsKept G a room))).request := by
    show (V.state next.history).request = _
    rw [hnext]
  rw [hreq]
  exact hdata

end Hilbert16.PackageProofs.TerminalIsolation
