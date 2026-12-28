import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFixedMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The marked separation estimate at a primitive list member -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial
open Hilbert16.CleanRoom.Route

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

/-- The negative-prefix estimate uses the marked histories of the
actual selected member. Its growth is the growth of the same answers
whose short columns pay the source floor of each finite class.
Source: `03-separation.tex:91–172,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,407–432,494–605,662–673`. -/
theorem MeasuredSweptList.markedRate (law : MeasuredSweptList V near order Y)
    (values : PreparedNegativePrefixValues) (e : Fin v) (positive : (Y e).core.tree.array.IsPositive) :
    ∃ (G : Fin v → PacketRequest m n k b → ℝ) (answers : ListAnswers V Y G)
      (D : PacketData (Y e).core) (S : RoomComplexPathSupply (Y e).core D),
      answers.ShortWindows ∧ answers.MeasuredInitial ∧ answers.MeasuredLater ∧
      FrameDatum (V.toMember (Y e) (law.finite.inside e)) D ∧ D.coherenceOrder = order ∧
      D.uniform_forward_anchors.growthBound = G e ∧ PreparedMarkedRead V D S ∧
      NegativeRateBelowLastAfterWithSourceLosses D S V.mark ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark ∧ CertifiedBoundedThrough D V.mark ∧
      ∀ (hm : 0 < m), GrowthFixedByWords D S (retainedChain hm (Y e).core D positive) →
        ∀ minimum, InsideCoreMarkWith .bounded minimum D S V.mark := by
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  obtain ⟨regime⟩ := law.regime
  obtain ⟨depth, windows⟩ := law.common
  obtain ⟨D, S, frame, level, growth, marked, _, _, _, _, _, _, _, rest⟩ :=
    law.finite.markedRead_of_commonRoom answers shape short law.finite.service law.one regime
      (fun _ Q _ _ _ => ⟨depth, _, windows V.power V.room le_rfl Q⟩) (law.backgroundJets V.order) e positive
  have hm := (Nat.zero_le _).trans_lt C.firstBand.isLt
  exact ⟨G, answers, D, S, short, initial, later, frame, level, growth, marked, values V D S hm marked, rest⟩

#print axioms MeasuredSweptList.markedRate

end Hilbert16.CleanRoom.JointGrowth
