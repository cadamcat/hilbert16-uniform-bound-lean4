import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
# `SeedRecipe`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A source-seed recipe of a frame packet over base packets `Src`, at the preparation `prepare`:
finitely many base packets (repetitions allowed) and, on the test `T` of every request `O` refining
the preparation of `R'`, an evaluation of the packet on the overlay test `R'.frameOverlay O` from an
evaluation of the context and evaluations of the sources on `T` on the context evaluation's branch
(the same band lifts), again on that branch. The branch hypothesis is an argument of the result:
the polynomial evaluation of several results needs their common band lifts. For a chart packet the source is itself and the
result its weakening; for a packet with a full map from a library packet, the overlay evaluation of
the map at the library packet's own result at the map's preparation; for a polynomial, the
polynomial evaluation of its inputs' results. The result is never itself the input of a map at the
same `R'`.
Source: 03-separation.tex:78–112,149–172; 04-calculus.tex:95–127,245–313. -/
structure SeedRecipe {C : PacketCore Tag F n b} {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)) (Y : FrameAtom C) where
  sourceCount : ℕ
  source : Fin sourceCount → β
  target : ∀ (R' O : PacketRequest m n k b) (hPO : (prepare R').Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T)
    (Es : ∀ x, PacketEvaluation (Src (source x)).core T),
    (∀ x sign j, (Es x).lift sign j = E.lift sign j) →
    PacketEvaluation Y.core
      (T.weaken (PacketRequest.frameOverlay_refines_right ((refines R').trans hPO)))
  target_lifts : ∀ (R' O : PacketRequest m n k b) (hPO : (prepare R').Refines O)
    (T : PacketTest F n b O) (E : PacketEvaluation C T)
    (Es : ∀ x, PacketEvaluation (Src (source x)).core T)
    (hEs : ∀ x sign j, (Es x).lift sign j = E.lift sign j),
      ∀ sign j, (target R' O hPO T E Es hEs).lift sign j = E.lift sign j
