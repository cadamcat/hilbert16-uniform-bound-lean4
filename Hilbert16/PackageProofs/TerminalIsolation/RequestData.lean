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
import Hilbert16.PackageProofs.TerminalIsolation.CoefficientRoom
import Hilbert16.PackageProofs.TerminalIsolation.PieceEvaluation
import Hilbert16.PackageProofs.TerminalIsolation.Request
import Hilbert16.PackageProofs.TerminalIsolation.StateFacts
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
/-!
# Coefficient and formula data on the later terminal state

A zero earlier subtree provides a common complex room. The actual continuation
of the finite terminal request retains this room, its collar uses and finite
transition, together with evaluations of the unchanged inner band formulas.
Source: 03-separation.tex:91–112,1094–1099,1118–1150,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Restrict the produced room and finite transition data to the actual
forward state supplied by the continuation. -/
theorem terminalRequest_next_properties {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (room : OrdinaryRoom n b)
    (hsmaller : room.smaller ⊆ G.request.ordinary.smaller)
    (hlarger : room.larger ⊆ G.request.ordinary.larger)
    (hdomain : ∀ sign, room.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (hzero : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ room.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    (hK : ∀ sign, ∃ K : Set (ComplexSpace n), IsCompact K ∧ room.larger ⊆ K ∧
      ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c < max 0 (terminalBudget a) + 1 →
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
  · refine ⟨terminalBudget a, ?_, ?_, ?_⟩
    · unfold terminalBudget
      linarith [le_max_left a 0]
    · apply h_trans
      apply List.mem_append_right
      cases sign
      case false => exact List.mem_cons_of_mem _ List.mem_cons_self
      case true => exact List.mem_cons_self
    · rcases hK sign with ⟨K, hK_compact, hK_sub, hK_dom⟩
      exact ⟨K, hK_compact, h_larger.trans hK_sub, hK_dom⟩

/-- The zero earlier coefficients supply a concrete finite request, its actual
later state, every coefficient room and all coupled piece evaluations. -/
theorem exists_terminal_request_data {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (earlier : ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0) :
    ∃ (room : OrdinaryRoom n b) (hs : room.smaller ⊆ G.request.ordinary.smaller)
      (hl : room.larger ⊆ G.request.ordinary.larger),
      let S := V.state (V.next G.history (terminalRequest G a room)
        (terminalRequest_extension G a room hs hl) (terminalRequest_heldDemandsKept G a room))
      ((∀ sign, S.request.ordinary.larger ⊆
          (C.coefficient sign (Function.update ell p a)).domain) ∧
        (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ S.request.ordinary.larger →
          (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
        (∀ sign, (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩ :
          PacketDomainUse m) ∈ S.request.domainUses) ∧
        (∀ sign, ∃ budget, a < budget ∧
          (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈ S.request.transitions ∧
          ∃ K : Set (ComplexSpace n), IsCompact K ∧ S.request.ordinary.larger ⊆ K ∧
            ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
              c < max 0 budget + 1 →
                K ⊆ (C.coefficient sign (Function.update ell p c)).domain)) ∧
      ∀ sign (j : Fin m), j ≤ p → Nonempty
        (FormulaEvaluation (S.evaluation ()) (coupledFormula sign j p ell)
          (((S.family.test ()).geometry.room sign j).domain ∩
            (S.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) := by
  obtain ⟨room, hs, hl, hdomain, hzero, hK⟩ :=
    exists_coefficient_room G a (terminalBudget a) (terminalBudget_gt a) earlier
  refine ⟨room, hs, hl, terminalRequest_next_properties G a room hs hl hdomain hzero hK, ?_⟩
  have hraw := (terminalState_facts G a room hs hl).1
  intro sign j hj
  exact exists_coupled_piece_evaluation _ sign j p ell (hraw sign j hj)

end Hilbert16.PackageProofs.TerminalIsolation
