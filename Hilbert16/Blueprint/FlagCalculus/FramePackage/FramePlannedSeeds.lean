import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
# `FramePlannedSeeds`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Seeds at the context's planned families: on every controlled family of a planned context request that
covers its comparisons, from every flag evaluation of the context, a response of the context and, on its
family, evaluations of every base packet satisfying its seed condition with the response's lifts.
The same response retains the original interval once common comparisons hold.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,95–127. -/
def FramePlannedSeeds {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    (Src : β → SeededFrameAtom C) : Prop :=
  ∀ (R : PacketRequest m n k b) (κ : Type) (A : ControlledPacketTests F b (D.plan R).working κ),
    A.Covers (D.plan R).comparisons → D.familyRooms R κ A →
    ∀ E : ∀ i, PacketFlagEvaluation C (A.test i),
    ∃ N : FlagPacketResponse A E, N.CoversSeedWindow ∧ ∀ x : β,
      ∃ Es : ∀ i, PacketEvaluation (Src x).core (N.family.test i),
        (∀ i, (Src x).Good (D.plan R).working (N.family.test i) (Es i)) ∧
        ∀ i sign j, (Es i).lift sign j = (N.evaluation i).lift sign j
