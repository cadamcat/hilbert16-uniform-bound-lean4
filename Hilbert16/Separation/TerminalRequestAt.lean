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
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.TerminalRequestExtension
import Hilbert16.Separation.TerminalRequest
/-!
# The terminal request at the request level

`terminalRequest G a room` reads only `G.request`; along a uniform prefix family all members share one
request, hence one terminal request. The later-state properties hold on every state whose request
refines it (the proof of `terminalRequest_next_properties` uses only `V.requested`).
Source: 03-separation.tex:93–94,106–112,1094–1099,1118–1150,1226–1238.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

open scoped Classical in
/-- The terminal request at the request level: `terminalRequest` with the parent request `R`.
Source: 03-separation.tex:93–94,106–112,1094–1099,1118–1150,1226–1238. -/
def terminalRequestAt (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a : ℝ) (room : OrdinaryRoom n b) : PacketRequest m n k b where
  labels := R.labels
  retainedJoins := R.retainedJoins
  domainUses := R.domainUses ++
    [⟨true, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩,
      ⟨false, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩]
  minimumSideWeight := max R.minimumSideWeight
    (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j, |ell j|))
  minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive
  maximumJoinEpsilon := R.maximumJoinEpsilon
  maximumJoinEpsilon_positive := R.maximumJoinEpsilon_positive
  derivatives := R.derivatives
  derivatives_sublist := R.derivatives_sublist
  transitions := R.transitions ++
    [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget a⟩]
  normalizations := R.normalizations
  jetOrder := R.jetOrder
  taylorOrder := max R.taylorOrder 2
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := max R.collarWindowConstant 2
  collarWindowConstant_positive := lt_max_of_lt_right two_pos
  ordinary := room
  ordinaryDomainRequirements := R.ordinaryDomainRequirements

theorem terminalRequest_eq_terminalRequestAt {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (room : OrdinaryRoom n b) :
    terminalRequest G a room = terminalRequestAt C G.request p ell a room := rfl

/-- The later-state properties of the terminal request on any request refining it (the proof of
`terminalRequest_next_properties` with the refinement as a hypothesis).
Source: 03-separation.tex:93–94,1094–1099,1118–1150,1226–1238. -/
theorem terminalRequestAt_refines_properties {p : Fin m} {ell : Space m}
    (R : PacketRequest m n k b) (a : ℝ) (room : OrdinaryRoom n b)
    (hdomain : ∀ sign, room.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (hzero : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ room.larger →
      (C.coefficient sign (Function.update ell p c)).value t = 0)
    (hK : ∀ sign, ∃ K : Set (ComplexSpace n), IsCompact K ∧ room.larger ⊆ K ∧
      ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c < max 0 (childBudget a) + 1 →
          K ⊆ (C.coefficient sign (Function.update ell p c)).domain)
    (R'' : PacketRequest m n k b) (href : (terminalRequestAt C R p ell a room).Refines R'') :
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
