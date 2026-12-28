import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `SeedRecipe.context`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The context's recipe: its source is the context's base packet `x` (whose seed condition the
estimates use), its result the given evaluation of the context weakened to the overlay.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127. -/
def SeedRecipe.context {C : PacketCore Tag F n b} {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) (x : β) :
    SeedRecipe Src prepare refines (FrameAtom.context C) where
  sourceCount := 1
  source := fun _ => x
  target := fun R' _ hPO _ E _ _ =>
    E.weaken (PacketRequest.frameOverlay_refines_right ((refines R').trans hPO))
  target_lifts := fun _ _ _ _ _ _ _ _ _ => rfl
