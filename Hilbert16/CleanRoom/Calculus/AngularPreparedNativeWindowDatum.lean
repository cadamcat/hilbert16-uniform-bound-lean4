import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedNativeCutoffs
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordDatum
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedProduction
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnsweredStates
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # The prepared separation datum on its selected scalar answers

Its states, growth, cuts and cutoff receipts are read at the admissions
of the scalar answers. The word value at another datum is compared at
the same marked input.
Source: 03-separation.tex:91–112,1236–1299,1335–1427;
04-calculus.tex:42–77,223–241,356–402,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Cleanup Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}

/-- The prepared answers only read the room, backgrounds and side power
of the carrier, so a change of the core carrying them preserves the reply. -/
def PreparedScalarAnswers.withCarrier {X : FamilyCarrier C} (P : PreparedScalarAnswers X Out growth)
    (Y : FamilyCarrier Out) (room : Y.room = X.room) (background : Y.background = X.background)
    (power : Y.sidePower = X.sidePower) : PreparedScalarAnswers Y Out growth where
  Answer := P.Answer
  working := P.working
  cuts := P.cuts
  ordinary := P.ordinary
  background := P.background
  later := P.later
  reserve := P.reserve
  reserve_nonnegative := P.reserve_nonnegative
  reply a ι B rooms carries seed := P.reply a ι B rooms (by
    change CarriedFamily X.room X.background X.sidePower B
    rw [← room, ← background, ← power]
    exact carries) seed

/-- The selected cutoff decomposition is preserved under the same carrier change. -/
theorem PreparedScalarAnswers.withCarrier_cutoffs {X : FamilyCarrier C} (P : PreparedScalarAnswers X Out growth)
    (Y : FamilyCarrier Out) (room : Y.room = X.room) (background : Y.background = X.background)
    (power : Y.sidePower = X.sidePower) {a : P.Answer} {angles : Fin m → ℝ}
    (cutoffs : P.PreciseAtWithCutoffs a angles 0 0) :
    (P.withCarrier Y room background power).PreciseAtWithCutoffs a angles 0 0 := by
  intro ι B angular carries fixed seed
  exact cutoffs ι B angular (by
    change CarriedFamily X.room X.background X.sidePower B
    rw [← room, ← background, ← power]
    exact carries) fixed seed

/-- Build the separation datum from the selected answers themselves.
Its bounds have the literal working cuts of those answers. -/
def PreparedWindowWordFrame.ofScalarAnswers (P : PreparedScalarAnswers V.carrier C growth)
    (shape : ∀ R R', R.SameGrowthShape R' → growth R = growth R')
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a))
    (window : ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets W)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (ten : ∀ R, 10 ≤ (P.working (first R)).taylorOrder)
    (order : ℕ) (coherence : PacketCoherence C order (fun R => (P.cuts (first R)).plan (paid R))) :
    PreparedWindowWordFrame C growth :=
  let states := P.windowHistoryStates first paid joins service regime within below
  let production := P.windowForwardProduction shape first paid joins service regime within below window backgrounds
  let datum := packetDatumOnReservedCarriedHistories V.carrier regime _ (fun R => P.ordinary (first R)) order coherence
    states.availability production growth rfl (fun R => P.reserve (first R)) (fun R => P.reserve_nonnegative (first R))
    (P.answerReplies first paid)
  ⟨V, near, service, regime, P, first, paid, joins, within, below, ten, window, backgrounds, datum,
    rfl, HEq.rfl, rfl, rfl, fun _ _ => Iff.rfl⟩

#print axioms PreparedScalarAnswers.withCarrier_cutoffs
#print axioms PreparedWindowWordFrame.ofScalarAnswers

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
