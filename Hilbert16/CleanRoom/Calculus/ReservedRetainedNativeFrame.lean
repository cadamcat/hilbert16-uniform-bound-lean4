import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.ReservedNativeFittedFrames
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedRetainedWordGeometry
import Hilbert16.CleanRoom.Calculus.ReservedSelectedMemberPlans
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseSelection
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.RetainedWordListReframe
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedPreparedListReframe
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.RequestRooms.AngularRooms
/-! # The fitted datum on the literal retained answer list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Cleanup Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates Hilbert16.FramePolynomial
  Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}

/-- The chosen fitted datum uses the literal prepared answer list of
the retained word. A charged answer of that list can therefore be
read at the same occurrence after the chart is restricted and fitted.
Source: 03-separation.tex:91–112,1236–1299; 04-calculus.tex:42–77,223–241,356–402. -/
theorem SelectedPreparedMember.exists_nativeFrame_of_retainedPreparedWord
    (P : SelectedPreparedMember V C) (D : PacketData C) (hm : 0 < m)
    (w : List (ComplexDerivativeSlot (n + k)))
    (carrier : D.carrier = V.carrier) (carried : CarriedHistories D D.availability)
    (retained : RetainedContinuation D V.mark)
    (forward : FullForwardData D) (rebases : CertifiedFamilyRebaseDomains D.uniform_forward_anchors)
    (background : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (reads : ∀ i, ReadsAtMarks V.carrier V.mark (P.atoms i).core)
    (marks : ∀ i, TerminalMarksFree (P.atoms i).core.toPacketAtlas)
    (coherent : ∀ i (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (P.atoms i).core R),
      PacketCoherence (P.atoms i).core D.coherenceOrder plan)
    (service : RoomService V near)
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let M := retainedPreparedMember hm D P w
    let cut : PacketRestriction C (M.atoms M.selected).core :=
      M.core.symm ▸ retainedWordRestriction hm C D w
    let free := (M.atoms M.selected).freeDomain_frame
    ∃ frame : PreparedWindowWordFrame (M.atoms M.selected).core (M.growth M.selected),
      frame.chart = V.restrict cut ∧ frame.near = near ∧
      HEq frame.answers ((((M.answers.onRestrictedBase cut free).scalar M.shapes
        (X := (V.restrict cut).carrier) rfl M.selected).below (service.ceiling 0)).withReservedPhaseWord).withReserveFloor ∧
      DatumReceipts frame.datum := by
  classical
  intro M cut free
  have geometry := P.retainedWord_marksAndCoherence D hm D.coherenceOrder background reads marks coherent w
  have atMarks (e : Fin M.size) : ReadsAtMarks D.carrier V.mark (M.atoms e).core :=
    carrier.symm ▸ (geometry e).1
  have bg (e : Fin M.size) (l : Fin m) : TerminalMarksFree ((M.atoms e).core.backgroundAtlas l) := by
    rw [(M.atoms e).backgroundAtlas_frame]
    exact background l
  choose select fit phase within order ceiling using
    fun R => exists_commonPreparedAnswer_inPhaseRoom (Ctx := D) M.answers service R
  obtain ⟨native, plans, receipts, growth, _, _⟩ :=
    preparedMemberDatumPlans_from_selectedNative M.answers M.shapes carrier carried M.selected retained forward rebases
      atMarks (fun e => (geometry e).2.1) bg select fit (fun e => (geometry e).2.2 _)
  let restrictedService : RoomService (V.restrict cut) near :=
    ⟨service.neighbourhood, service.slow, service.rooms⟩
  obtain ⟨frame, chart, room, answers, _, _, _, receipts'⟩ :=
    M.answers.exists_nativeFittedFrame M.shapes carrier carried select phase within order
      M.selected cut free restrictedService ceiling (native M.selected) (receipts M.selected)
      (growth M.selected) window backgrounds (plans M.selected)
  exact ⟨frame, chart, room, answers, receipts'⟩

#print axioms SelectedPreparedMember.exists_nativeFrame_of_retainedPreparedWord

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
