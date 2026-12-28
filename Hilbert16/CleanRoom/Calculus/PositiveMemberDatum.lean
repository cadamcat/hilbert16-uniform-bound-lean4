import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedFrameDatum
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ForwardAnswersRead
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PositiveZeroGerms
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawTrackedLiftFirst
import Hilbert16.CleanRoom.Tools.JointLawUniformLeftSlack
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The angular datum of a listed positive member

The list serves the frame of the member at its own regime. The first paired
coefficient supplies the equality of zero germs used to prepare its angular
replies. Source: `03-separation.tex:1128–1166`; `04-calculus.tex:197–205,223–241,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
  Hilbert16.OneRateLayers.PathSupply Hilbert16.FramePolynomial

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected positive member has a frame datum, marked continuation and certificate through points. -/
theorem ListedLaw.positiveMemberDatum {L : Fin v → FrameAtom C} (listed : ListedLaw C L)
    (e : Fin v) (positive : (L e).core.tree.array.IsPositive) :
    ∃ (V : ServedChart (L e).core) (D : PacketData (L e).core)
      (continuation : RoomComplexPathSupply (L e).core D),
      FrameDatum V D ∧ ZeroPrefixPruned (L e).core ∧ ForwardContinuation D continuation ∧
      PreparedReplyInputsBelow D continuation ∧
      RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True ∧
      CertifiedThrough D V.mark := by
  obtain ⟨V, near, order, law, one, ⟨regime⟩, _⟩ := listed
  obtain ⟨growth, shapes, ⟨answers⟩⟩ := law.answered
  obtain ⟨memberRegime⟩ := (sameFrame_of_atom (L e)).regime_exists regime
  let V' := V.toMember (L e) (law.inside e)
  let service : RoomService V' near := law.service.toMember (L e) (law.inside e)
  have one' : OneCeilingRooms V' near := one
  have backgrounds (i : Fin m) : TerminalMarksFree ((L e).core.backgroundAtlas i) := by
    rw [(L e).backgroundAtlas_frame]
    exact law.background_marks i
  have marks : ReadsAtMarks V'.carrier V'.mark (L e).core :=
    ReadsAtMarks.toMember (law.reads.2 e) (L e) (law.inside e)
  obtain ⟨P, inside, below, orders, bounded, agree, classes⟩ :=
    (answers.toMember (L e) (law.inside e)).ownAnswers_exist_one shapes e rfl
      service.neighbourhood.opened service.neighbourhood.contains service.ceiling service.ceiling_positive
      (service.ceiling_eq one')
  have within : P.FirstRoomsIn service := ⟨inside, below⟩
  let H := P.trackedHistories service memberRegime within
  have later : H.LaterFamilies := OwnAnswers.trackedHistories_later
  have targets : H.TargetFamilies := OwnAnswers.trackedHistories_targets
  have probes : H.ProbesAndAims := OwnAnswers.trackedHistories_probesAndAims
  have coherence := law.coherent e P.plan
  let D := H.datum memberRegime later targets probes order coherence
  have forward : OwnAnswers.ContinuesAtMarks V' D :=
    OwnAnswers.frame_continuesAtMarks service memberRegime within later targets probes order coherence
      classes orders marks (law.marks e) backgrounds
      (OwnAnswers.frame_controlledReplies service memberRegime within later targets probes order coherence
        classes orders marks (law.marks e) backgrounds (uniformLeftSlack F b))
      (OwnAnswers.frame_forwardReplies service memberRegime within later targets probes order coherence
        classes orders marks (law.marks e) backgrounds (uniformLeftSlack F b))
  have datum : FrameDatum V' D :=
    H.frameDatum memberRegime later targets probes order coherence forward
      OwnAnswers.trackedHistories_carriedTargets bounded agree
  have certified : CertifiedThrough D V'.mark :=
    certifiedThrough_trackedDatum P service memberRegime within memberRegime later targets probes order coherence
      (trackedLiftThrough_first P service memberRegime within orders)
  obtain ⟨_, paths, _, inputs, answers⟩ := forward
  exact ⟨V', D, paths, datum, law.zero_pruned e, answers.continuation,
    inputs (zeroGermsAgree_of_positive D positive), later, certified⟩

#print axioms ListedLaw.positiveMemberDatum

end Hilbert16.CleanRoom.JointGrowth
