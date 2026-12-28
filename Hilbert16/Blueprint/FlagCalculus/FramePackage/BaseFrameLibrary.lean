import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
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
# `BaseFrameLibrary`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- **The base packets form a frame library** over `D` at `prepare`, each with its own recipe
(`SeedRecipe.base`): growth constants of each base packet and of the context depending only on
the request, seeds of each base packet and of the context at the context's states, and joint
estimates of every finite tuple of base packets and the context, with one tuple-wide threshold,
one common safe column in every ready interval, and the cross clause for every ordered pair of
members at the second member's sources, its join weight within their reserved join precision.
This is the contract of a library producer.
Source: 03-separation.tex:93–103,149–172,174–204; 04-calculus.tex:95–127,280–313,407–429. -/
def BaseFrameLibrary {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    (Src : β → SeededFrameAtom C) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) : Prop :=
  ∃ L : FrameLibraryData D Src prepare refines (fun x => (Src x).toFrameAtom),
    ∀ x, L.recipe x = SeedRecipe.base Src prepare refines x
