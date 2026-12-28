import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseJoinCollars
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
/-! # The polynomial state at a continued context request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {R : PacketRequest m n k b}

/-- Path data preserved on the native context of an actual polynomial
state, including all angles and good contours available at newly
selected joins.
Source: 03-separation.tex:91–112,142–147,191–204,1211–1287; 04-calculus.tex:95–127. -/
structure PolynomialStateOnContext {K : PacketCore Tag F n b} {U : PacketRequest m n k b}
    (H : PacketPathState K) (T : PacketTest F n b U) (mark : Bool → Fin m → Tag) : Prop where
  path : SamePacketPath T (H.family.test ())
  anchor : T.workingAnchor ≤ (H.family.test ()).workingAnchor
  start : T.geometry.commonStart ≤ (H.family.test ()).geometry.commonStart
  lifts : (H.evaluation ()).lift = mark
  angles : ∀ j, (H.family.test ()).geometry.epsilon j = T.geometry.epsilon j
  good : ∀ sign j u, (H.family.test ()).geometry.commonStart < u →
    ((H.family.test ()).geometry.room sign j).good u = (T.geometry.room sign j).good u

private theorem concatenatePath {U V W : PacketRequest m n k b}
    {T : PacketTest F n b U} {S : PacketTest F n b V} {A : PacketTest F n b W}
    (first : SamePacketPath T S) (second : SamePacketPath S A) : SamePacketPath T A :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1, first.2.2.1.trans second.2.2.1,
    first.2.2.2.1.trans second.2.2.2.1, first.2.2.2.2.1.trans second.2.2.2.2.1,
    first.2.2.2.2.2.trans second.2.2.2.2.2⟩

/-- Move the readback of a state through a restriction or a change of
working request of its context tests.
Source: 03-separation.tex:106–112,142–147; 04-calculus.tex:34–77,95–109. -/
theorem PolynomialStateOnContext.of_context_readback
    {K : PacketCore Tag F n b} {H : PacketPathState K} {U V : PacketRequest m n k b}
    {S : PacketTest F n b U} {T : PacketTest F n b V} {old new : Bool → Fin m → Tag}
    (state : PolynomialStateOnContext H T new) (path : SamePacketPath S T)
    (anchor : S.workingAnchor ≤ T.workingAnchor) (start : S.geometry.commonStart ≤ T.geometry.commonStart)
    (lift : new = old) (angle : ∀ j, T.geometry.epsilon j = S.geometry.epsilon j)
    (good : ∀ sign j u, T.geometry.commonStart < u →
      (T.geometry.room sign j).good u = (S.geometry.room sign j).good u) :
    PolynomialStateOnContext H S old :=
  ⟨concatenatePath path state.path, anchor.trans state.anchor, start.trans state.start,
    state.lifts.trans lift, fun j => (state.angles j).trans (angle j),
    fun sign j u later => (state.good sign j u later).trans (good sign j u (state.start.trans_lt later))⟩

#print axioms PolynomialStateOnContext.of_context_readback

end Hilbert16.CleanRoom.JointGrowth
