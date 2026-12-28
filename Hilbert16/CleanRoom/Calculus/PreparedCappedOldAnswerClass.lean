import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CappedOldAnswerClass
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # Capped initial selection at the prepared reading cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (law : PreparedListAnswers V L G)

/-- The selected old class caps the new angles and supplies the fixed
working margin. The answer's earlier reserve is read from the selected
answer itself. Source: `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.initialCappedClass [NeZero v] (short : law.ShortWindows)
    (R : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw →
        ∃ (room : Set (ComplexSpace n)) (bound : ℕ) (model : PacketRequest m n k b),
          IsOpen room ∧ Hilbert16.Blueprint.complexify b ∈ room ∧
          ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
          ∀ (reserve : ℝ), 0 ≤ reserve →
          ∀ Q, Rw.SameBeforeCeiling Q →
          (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (ceiling j) (cap j)) →
          ∃ (a : law.Answer) (W : PacketRequest m n k b), law.On a univ ∧
            (∀ e, (law.working a).member e = W) ∧
            LaterRequestExtension Q W ∧ W.retainedJoins = Q.retainedJoins ∧
            model.SameBeforeCeiling ((law.working a).member 0) ∧
            (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
            Q.backstep + reserve < (law.working a).controls.backstep ∧
            (law.working a).controls.jetOrder ≤ bound ∧ (law.working a).controls.taylorOrder ≤ bound ∧
            (law.good a).sweeps.order ≤ bound ∧ room ⊆ (law.working a).controls.ordinary.larger ∧
            closure model.ordinary.larger ⊆ (law.good a).sweeps.near :=
  initialCappedClass_of_selection law.working law.On law.good short.fits (fun a => (short.orders a).1) law.initial R

#print axioms PreparedListAnswers.initialCappedClass

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
