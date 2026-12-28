import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineCoherence
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # Affine transport of rooms and selected listed laws -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.AffineListed
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (PreparedJointLaw)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {Y : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b} {order : ℕ}
  {later : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {later' : PacketRequest m n k c → PacketRequest m n k c → Prop}
  (L : Space n ≃L[ℝ] Space n)

/-- Each bound keeps its selected angle cap. The affine map pulls
back the ordinary neighbourhood for that bound.
Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
theorem PreparedRoomServices.affine (h : PreparedRoomServices V near) :
    PreparedRoomServices (affineServedChart (c := c) L V)
      (fun bound => complexAffineOrdinary b c L ⁻¹' near bound) := by
  intro bound
  obtain ⟨cap, depth, positive, neighbourhood, slow, serves⟩ := h bound
  refine ⟨cap, affineDepth L depth, positive, realNeighbourhood_affine L neighbourhood,
    slowBackgroundsIn_affine L slow, fun Q jet taylor capped => ?_⟩
  obtain ⟨jets, room⟩ := serves (pushRequest b c L Q) jet taylor capped
  exact ⟨jets, servesRoomsWith_affine L room⟩

/-- Reserved answers, including their short sweeps, for the affine
image of the one selected chart and list.
Source: `04-calculus.tex:42–64,95–127,223–241,1121–1133`. -/
def PreparedAffineListAnswers (V : ServedChart C) (Y : Fin v → FrameAtom C) : Prop :=
  ∃ growth : Fin v → PacketRequest m n k c → ℝ,
    (∀ e P Q, P.SameGrowthShape Q → growth e P = growth e Q) ∧
      ∃ answers : PreparedListAnswers (affineServedChart (c := c) L V)
        (fun e => affineFrameAtom L (Y e)) growth later', answers.ShortWindows

/-- The selected reserved answers complete the affine list law once
the old list has supplied its geometric and identification data.
Source: `04-calculus.tex:95–134,223–241,1121–1133`. -/
theorem PreparedFiniteListLaw.affine_of_answers (old : PreparedFiniteListLaw later V near order Y)
    (answers : PreparedAffineListAnswers (later' := later') L V Y) :
    PreparedFiniteListLaw later' (affineServedChart (c := c) L V)
      (fun bound => complexAffineOrdinary b c L ⁻¹' near bound) order
      (fun e => affineFrameAtom L (Y e)) where
  service := PreparedRoomServices.affine L old.service
  background_marks l := terminalMarksFree_affine L (old.background_marks l)
  marks e := terminalMarksFree_affine L (old.marks e)
  reads := ⟨readsAtMarks_affine L V old.reads.1, fun e => readsAtMarks_affine L V (old.reads.2 e)⟩
  coherent e := coherence_affine L (old.coherent e)
  answered := answers
  inside e := preimage_mono (old.inside e)
  zero_pruned e := zeroPrefixPruned_affine L (old.zero_pruned e)

/-- Use the same retained occurrences after the change of ordinary
coordinates. The reserved answers and joint law concern just this list.
Source: `04-calculus.tex:95–127,223–241,1121–1133`. -/
theorem preparedRecorded_affine_of_selected (index : Fin s → Fin v)
    (same : ∀ i, (Y (index i)).core = X i) (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain)
    (old : PreparedFiniteListLaw later V near order Y)
    (regime : PacketRegimeWitness C) (anchor : Fin v) (atAnchor : (Y anchor).core = C)
    (answers : PreparedAffineListAnswers (later' := later') L V Y)
    (joint : PreparedJointLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e))) :
    PreparedRecorded later' (affineCore b c L C) (fun i => affineCore b c L (X i)) := by
  have law : PreparedListedLaw later' (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) :=
    ⟨affineServedChart (c := c) L V, _, order, old.affine_of_answers L answers,
      ⟨pushRegime b c L regime⟩, anchor, congrArg (affineCore b c L) atAnchor⟩
  exact ⟨v, fun e => affineFrameAtom L (Y e), index, fun i => congrArg (affineCore b c L) (same i),
    fun e => preimage_mono (room e), law, law.recuts, joint⟩

#print axioms PreparedRoomServices.affine
#print axioms PreparedFiniteListLaw.affine_of_answers
#print axioms preparedRecorded_affine_of_selected

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
