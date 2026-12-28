import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `FrameStateSeeds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Seeds at the context's states: on the test of every availability state of the context,
evaluations of the recipe's sources satisfying their seed conditions, with the state's lifts; the
recipe's result on the frame overlay of the state's request by every `R'` whose preparation it refines
then has the state's lifts.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127. -/
def FrameStateSeeds {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    (Src : β → SeededFrameAtom C) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) : Prop :=
  ∀ h : D.availability.History,
    ∃ Es : ∀ x, PacketEvaluation (Src (ρ.source x)).core
        ((D.availability.state h).family.test ()),
      (∀ x, (Src (ρ.source x)).Good (D.availability.state h).request
        ((D.availability.state h).family.test ()) (Es x)) ∧
      ∀ x sign j, (Es x).lift sign j = ((D.availability.state h).evaluation ()).lift sign j
