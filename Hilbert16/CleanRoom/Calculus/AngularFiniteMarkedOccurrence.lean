import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeCutoffs
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # The recorded occurrence supplying the finite word calculations

The selected member, datum plans and cutoff answers belong to the same
listed calculation and are taken at its original marks.
Source: 04-calculus.tex:42–77,223–241,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}

/-- The chosen occurrence keeps its literal answer list, and the datum
plans keep the common ordinary room and the original cuts. -/
theorem PreparedListedDatumOn.exists_finiteOccurrence (listed : PreparedListedDatumOn V D) :
    ∃ (M : SelectedPreparedMember V C) (near : ℕ → Set (ComplexSpace n)),
      ReserveDraft.PreparedRoomServices V near ∧ M.answers.ShortWindows ∧
      (∀ l, TerminalMarksFree (K.backgroundAtlas l)) ∧
      (∀ e, TerminalMarksFree (M.atoms e).core.toPacketAtlas) ∧
      (∀ e, ReadsAtMarks V.carrier V.mark (M.atoms e).core) ∧
      (∀ e, (M.atoms e).core.realDomain ⊆ K.realDomain) ∧
      (∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (M.atoms e).core R,
        PacketCoherence (M.atoms e).core D.coherenceOrder plan) ∧
      ∃ (datums : ∀ e, PacketData (M.atoms e).core), HEq (datums M.selected) D ∧
        (∀ e, (datums e).uniform_forward_anchors.growthBound = M.growth e) ∧
        ∀ request, Nonempty (ReserveDraft.PreparedListJointPlan M.answers datums request) := by
  obtain ⟨count, atoms, index, near, order, finite, core, coherence, growth, answers, datums,
    short, selected, shape, datumGrowth, plans⟩ := listed
  let M : SelectedPreparedMember V C := ⟨count, atoms, index, core, growth, shape, answers.toCanonical⟩
  refine ⟨M, near, finite.service, ⟨short.fits, short.orders, short.reply⟩, finite.background_marks,
    finite.marks, finite.reads.2, finite.inside, ?_, datums, selected, datumGrowth, ?_⟩
  · intro e plan
    rw [coherence]
    exact finite.coherent e plan
  · intro R
    obtain ⟨P⟩ := plans R
    exact ⟨⟨P.answer, P.common, P.room, P.on, P.same, P.small, P.large, P.pays, P.datum_working⟩⟩

#print axioms PreparedListedDatumOn.exists_finiteOccurrence

end Hilbert16.CleanRoom.Route
