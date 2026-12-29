import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow

/-!
# `ChartFrameRealized`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A core is the core of a packet in the chart frame of `E` and `V` whose plans have no
numerical comparisons (as the plans of a chart dispersal).
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
def ChartFrameRealized {Cr : RealFlagCoordinates F n b} (E : OneRateLayers.FlagChartExtension Cr)
    (V : Set (Space k)) (core : PacketCore (OneRateLayers.FlagLift F) F n b) : Prop :=
  ∃ (a : ℕ) (K : ScalarKernel a) (model : PrimitiveCertificate K) (A : PrimitiveFlagMap model Cr)
    (word : List (Fin a)) (Q : ChartFramePacket A word E V),
    Q.core = core ∧ (∀ R : PacketRequest m n k b, (Q.data.plan R).comparisons = []) ∧
      (∀ t, core.transitionDomains t = []) ∧
      (∀ x, core.labelDomains x = []) ∧
      (∀ u, core.useDomains u = [])
