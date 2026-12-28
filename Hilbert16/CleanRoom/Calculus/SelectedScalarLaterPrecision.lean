import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # The common precision of a selected later answer

Choose the answer, its lift room and the bounds for its fixed contour
angles before the family. Source: `03-separation.tex:91–112,1357–1374`;
`04-calculus.tex:44–77,95–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {chart : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}

def ScalarAnswers.PreciseLaterAt (P : ScalarAnswers chart Out growth) (a : P.Answer)
    (R' : PacketRequest m n k b) (eps extra : Fin m → ℝ) : Prop :=
  let R := P.working a
  let Q := withPhase R' (R.backstep + 1)
  ∃ (a' : P.Answer) (source join : ℝ),
    let W := P.working a'
    let angles j := if j ∈ R.retainedJoins then eps j
      else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
    PaysFiniteRequest Q W ∧ LaterRequestExtension R W ∧ W.retainedJoins = R'.retainedJoins ∧
      R'.ordinary.larger ⊆ W.ordinary.larger ∧ OrdinaryRoomFits Out (R.withRoom R'.ordinary) W ∧
      0 < source ∧ 0 < join ∧
      ∀ (A : ControlledPacketTests F b W ℕ),
        A.InAngularRooms → chart.Carries A → (∀ i, (A.test i).geometry.epsilon = angles) →
        ∀ flags : ∀ i, PacketFlagEvaluation Out (A.test i),
          ScalarReplyWithPrecision A (P.cuts a') flags growth source join

end Hilbert16.CleanRoom.JointGrowth
