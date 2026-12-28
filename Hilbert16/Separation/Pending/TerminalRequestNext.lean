import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.TerminalRequest
/-!
# The requested data on the later state of the terminal request

The later state's request refines the terminal request, so its ordinary room
is smaller, and it keeps the terminal collar uses and transitions.
Source: 03-separation.tex:91–112, 1118–1150.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminalRequest_next_properties {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (room : OrdinaryRoom n b)
    (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger)
    (hdomain : ∀ sign, room.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (hzero : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ room.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    (hK : ∀ sign, ∃ K : Set (ComplexSpace n), IsCompact K ∧ room.larger ⊆ K ∧
      ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c < max 0 (childBudget a) + 1 →
          K ⊆ (C.coefficient sign (Function.update ell p c)).domain) :
    let R'' := (V.state (V.next G.history (terminalRequest G a room)
      (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room))).request
    (∀ sign, R''.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ R''.ordinary.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      (∀ sign, (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩ :
        PacketDomainUse m) ∈ R''.domainUses) ∧
      (∀ sign, ∃ budget, a < budget ∧
        (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈ R''.transitions ∧
        ∃ K : Set (ComplexSpace n), IsCompact K ∧ R''.ordinary.larger ⊆ K ∧
          ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
            c < max 0 budget + 1 →
              K ⊆ (C.coefficient sign (Function.update ell p c)).domain) := by
  intro R''
  have href : (terminalRequest G a room).Refines R'' :=
    V.requested G.history (terminalRequest G a room)
      (terminalRequest_extension G a room hsmaller hlarger) (terminalRequest_heldDemandsKept G a room)
  rcases href with ⟨_, _, _, h_uses, _, _, h_trans, _, _, _, _, _, h_larger, _⟩
  refine ⟨fun sign => h_larger.trans (hdomain sign),
    fun c hc sign t ht => hzero c hc sign t (h_larger ht),
    fun sign => ?_,
    fun sign => ?_⟩
  · apply h_uses
    apply List.mem_append_right
    cases sign
    case false => exact List.mem_cons_of_mem _ List.mem_cons_self
    case true => exact List.mem_cons_self
  · refine ⟨childBudget a, ?_, ?_, ?_⟩
    · unfold childBudget
      linarith [le_max_left a 0]
    · apply h_trans
      apply List.mem_append_right
      cases sign
      case false => exact List.mem_cons_of_mem _ List.mem_cons_self
      case true => exact List.mem_cons_self
    · rcases hK sign with ⟨K, hK_compact, hK_sub, hK_dom⟩
      exact ⟨K, hK_compact, h_larger.trans hK_sub, hK_dom⟩

end Hilbert16.Separation
