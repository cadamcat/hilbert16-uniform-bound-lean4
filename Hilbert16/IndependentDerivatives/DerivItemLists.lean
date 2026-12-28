import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Source-closed item lists of the derivative core

The derivative core's plan is the initial source plan (`buildInitialSourcePlan`): it adds, for
each transition of a request, the parent use, the child uses below the budget and the background
child uses at the zero prefix, and for each use its own-band completion. A later request's room
must fit the base domains of these generated items too, so the derivative core lists, with each
transition and each use, the base domains of the items the source plan generates from it.
Source: 03-separation.tex:91–98,1108–1116,1146–1162; 04-calculus.tex:34–77,95–127.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The own-band completion of a use of a non-terminal label (as the source plan's). -/
def derivOwnBandUse (u : PacketDomainUse m) (h : u.label.1.val < m) : PacketDomainUse m :=
  { u with owner := ⟨u.label.1.val, h⟩, region := .band }

/-- The uses that the initial source plan generates from one transition, on the tree `tree` and
the background atlases of `C`: the parent use, the child uses below the budget, and the background
child uses at the zero prefix.
Source: 03-separation.tex:91–98,1108–1116; 04-calculus.tex:101–127. -/
def derivSourceUses (C : PacketCore Tag F n b) (tree : PacketTree m n b)
    (t : TransitionRequest m) : List (PacketDomainUse m) :=
  ({ sign := t.sign, label := ⟨t.band.castSucc, t.prefixValues⟩,
     backgroundNode := none, owner := t.band, region := .band } : PacketDomainUse m) ::
    (((sourcePrefixTruncation tree t.sign t.band t.prefixValues t.budget).terms.toList).map fun a =>
      ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
         backgroundNode := none, owner := t.band, region := .fringe } : PacketDomainUse m)) ++
    ((List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
      (List.finRange m).flatMap fun j =>
        ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.toList).map
          fun a => ({ sign := sign, label := PacketLabel.child j 0 a,
                      backgroundNode := some l, owner := j, region := .fringe } : PacketDomainUse m))

/-- The lists of a use of the derivative core: the base lists of the use, of its label pair and of
its own-band completion.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
def derivUseLists (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (u : PacketDomainUse m) : List (Set (ComplexSpace n)) :=
  X.baseUse C u ++ X.baseLabel C (u.sign, u.label) ++
    (if h : u.label.1.val < m then X.baseUse C (derivOwnBandUse u h) else [])

/-- The lists of a label pair of the derivative core: the base lists of the pair and, below terminal
depth, of the main use at the label's own band, which the initial source plan lists for it.
Source: 03-separation.tex:91–98,132–147,1146–1162; 04-calculus.tex:46–77,95–109. -/
def derivLabelLists (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (x : Bool × PacketLabel m) : List (Set (ComplexSpace n)) :=
  X.baseLabel C x ++
    (if h : x.2.1.val < m then
      X.baseUse C ⟨x.1, x.2, none, ⟨x.2.1.val, h⟩, .band⟩ else [])

/-- The lists of a transition of the derivative core: its base lists and the lists of the uses the
source plan generates from it.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,101–158. -/
def derivTransitionLists (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    (tree : PacketTree m n b) (t : TransitionRequest m) : List (Set (ComplexSpace n)) :=
  X.baseTransition C t ++ (derivSourceUses C tree t).flatMap (derivUseLists C X)

end Hilbert16.IndependentDerivatives
