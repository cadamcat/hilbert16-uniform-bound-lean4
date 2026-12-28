import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.AffineCoherence
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineJoint
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineLaw
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineAnswers
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineControls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineMeasured
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # Scheduled records under an affine ordinary change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.AffineListed Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open private affineDatumReceipt_actual from Hilbert16.CleanRoom.Calculus.PreparedRouteAffineJoint

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {Y : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b} {order : ℕ}
  (L : Space n ≃L[ℝ] Space n)

/-- Transport the finite list, with its prescribed window service and
the announcements for every class of reference families.
Source: `04-calculus.tex:34–77,95–127,223–241,1121–1133`. -/
theorem ScheduledPreparedFiniteListLaw.affine (old : ScheduledPreparedFiniteListLaw V near order Y) :
    ScheduledPreparedFiniteListLaw (affineServedChart (c := c) L V)
      (fun bound => complexAffineOrdinary b c L ⁻¹' near bound) order
      (fun e => affineFrameAtom L (Y e)) where
  service := PreparedRoomServices.affine L old.service
  windows := chartWindowService_affine L old.windows
  background_marks l := terminalMarksFree_affine L (old.background_marks l)
  marks e := terminalMarksFree_affine L (old.marks e)
  reads := ⟨readsAtMarks_affine L V old.reads.1, fun e => readsAtMarks_affine L V (old.reads.2 e)⟩
  coherent e := coherence_affine L (old.coherent e)
  answered := by
    obtain ⟨G, shape, S, short, controls⟩ := old.answered
    exact ⟨_, pulledGrowth_shape L shape, affineScheduledPreparedListAnswers (c := c) L S short,
      affinePreparedAnswerData_short (c := c) L S.toPreparedListAnswerData short,
      affine_announcesControls (c := c) L S short controls⟩
  inside e := preimage_mono (old.inside e)
  zero_pruned e := zeroPrefixPruned_affine L (old.zero_pruned e)

/-- An affine change carries the same member occurrences and their
individual data to the transformed list.
Source: `04-calculus.tex:34–77,95–127,223–241,1121–1133`. -/
theorem ScheduledMeasuredRecord.affine (record : ScheduledMeasuredRecord C X) :
    ScheduledMeasuredRecord (affineCore b c L C) (fun i => affineCore b c L (X i)) := by
  obtain ⟨v, Y, index, same, room, ⟨V, near, order, old, ⟨regime⟩, measured, anchor, atAnchor⟩, _, data⟩ := record
  have law : ScheduledPreparedListedLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) :=
    ⟨affineServedChart (c := c) L V, _, order, old.affine L, ⟨pushRegime b c L regime⟩,
      measured.affine L, anchor, congrArg (affineCore b c L) atAnchor⟩
  refine ⟨v, fun e => affineFrameAtom L (Y e), index, fun e => congrArg (affineCore b c L) (same e),
    fun e => preimage_mono (room e), law, law.recuts, fun e => ?_⟩
  obtain ⟨D, receipts⟩ := data e
  exact ⟨_, affineDatumReceipt_actual (c := c) L D receipts⟩

#print axioms ScheduledPreparedFiniteListLaw.affine
#print axioms ScheduledMeasuredRecord.affine

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
