import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Item lists of a joint frame context

The context packet of finitely many packets in one chart frame evaluates every member on its
tests. A later request whose room fits it in the context core must then fit it in every member
core too. So the context core lists, item by item, the members' base domains of that item
(`ItemDomainLists.baseTransition`, `baseLabel`, `baseUse` with empty lists: the coefficient domains of
its terminal labels and window children on the member core, and the member core's own lists), and,
for a transition, the members' coefficient domains of the terminal children in its window on the
context tree (the labels that the context plan adds for it).
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77; 11-counting.tex:838–871. -/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- The coefficient domains, in the core `M`, of the terminal labels in the window of a transition
on the tree and background atlases of the core `C` (`PacketRequest.transitionWindowDomains` with the
coefficients of `M`). Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
def transitionWindowDomainsIn (C M : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  if h : {U : Set (ComplexSpace n) | ∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (a : ℝ), a < max 0 t.budget + 1 ∧
      ((t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
          α = PacketLabel.child t.band t.prefixValues a) ∨
        ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
          α = PacketLabel.child j 0 a) ∧
      U = (M.coefficient sign (α.terminalExponent hα)).domain}.Finite then
    h.toFinset.toList
  else []

/-- The joint list of a transition: the context core's, and for every member its base domains of
the transition and its coefficient domains of the window children on the context tree.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
def jointTransitionDomains {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  C.transitionDomains t ++ (Finset.univ : Finset β).toList.flatMap fun i =>
    transitionWindowDomainsIn C (M i) t ++
      (ItemDomainLists.empty : ItemDomainLists m n b).baseTransition (M i) t

/-- The joint list of a label pair: the context core's and every member's base domains of it.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def jointLabelDomains {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  C.labelDomains x ++ (Finset.univ : Finset β).toList.flatMap fun i =>
    (ItemDomainLists.empty : ItemDomainLists m n b).baseLabel (M i) x

/-- The joint list of a domain use: the context core's and every member's base domains of it.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def jointUseDomains {β : Type} [Fintype β] (C : PacketCore Tag F n b)
    (M : β → PacketCore Tag F n b) (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  C.useDomains u ++ (Finset.univ : Finset β).toList.flatMap fun i =>
    (ItemDomainLists.empty : ItemDomainLists m n b).baseUse (M i) u

end Hilbert16.RawPackets
