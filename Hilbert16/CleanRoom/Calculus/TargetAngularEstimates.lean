import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.CleanRoom.History
/-!
# Angular positive estimates at the forward targets of the original family

The cleaned realizations of a positive expression are bounded in every fixed
ordinary derivative and converge to the corresponding derivatives of the
exponent-zero germ throughout the usable bands; a mixed derivative with earliest
differentiated free index `l` decays against `e^{C f_l}` for every fixed `C`;
adjacent cleaned realizations differ by `O(e^{-c Re Z_{j,j}})`; the cleaned
transitions hold with the requested derivatives. All of this is uniform on the
controlled families of one finite request: common constants and common far
thresholds in the request's rate and gap inequalities, at every point of each
member's full forward domain beginning at the prescribed backstep.
Source: `04-calculus.tex:46–77,197–205,494–605`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The cuts for the requested zero-prefix transitions. The working angular preparation can
read additional terms beyond the requested precision.
Source: `03-separation.tex:132–147`; `04-calculus.tex:494–537`. -/
def CleanupTruncations (C : PacketCore Tag F n b) (request : PacketRequest m n k b) : Type :=
  ∀ t ∈ request.transitions, t.prefixValues = 0 →
    PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget

/-- The working request pays for the children left in each chosen cleaned transition and
its terminal coefficient domains. Source: `04-calculus.tex:46–50,494–537`. -/
def CleanupTermsFit {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (cut : CleanupTruncations C R) (W : PacketRequest m n k b) : Prop :=
  ∀ t ht hzero a, a ∈ (cut t ht hzero).terms → 0 ≤ a →
    let label := PacketLabel.child t.band t.prefixValues a
    ({sign := t.sign, label := label, backgroundNode := none, owner := t.band,
      region := .fringe} : PacketDomainUse m) ∈ W.domainUses ∧
    ∀ terminal : label.1 = Fin.last m,
      closure W.ordinary.larger ⊆ (C.coefficient t.sign (label.terminalExponent terminal)).domain

end Hilbert16.CleanRoom
