import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # Answered requests over one frame

The answered requests of a list over a served chart of a frame are answered requests over every core with this frame:
the members, their requests, their cuts, rooms and columns are the same, and the replies on a family which the chart
carries are the replies of the same family. So the answered law of the solved list may be read over the first solved
member, whose frame is the frame of the solved members.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {T : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C D : PacketCore T F n b} {ι : Type}

/-- Joint estimates of scalars over one frame are joint estimates over every core with this frame. -/
def SameFrame.ownEstimates (h : SameFrame C D) {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} (J : OwnEstimates W A L) : OwnEstimates W A fun e => h.atom (L e) where
  evaluation := J.evaluation
  bounds := J.bounds
  threshold := J.threshold
  threshold_expressions := J.threshold_expressions
  bounds_ready := J.bounds_ready
  bounds_rates := J.bounds_rates
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room := J.join_room
  own_losses := J.own_losses
  cross_losses := J.cross_losses
  safe_columns := J.safe_columns
  cutoff_sources := J.cutoff_sources
  cutoff_control := J.cutoff_control

/-- The reply of scalars over one frame is a reply over every core with this frame. -/
theorem SameFrame.listReply (h : SameFrame C D) {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → T) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply W A L cuts seed G Good) : ListReply W A (fun e => h.atom (L e)) cuts seed G Good := by
  obtain ⟨J, rest⟩ := reply
  exact ⟨h.ownEstimates J, rest⟩

/-- The answered requests of a list over a served chart of a frame are answered requests over every core with this
frame. Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/
def SameFrame.listAnswers (h : SameFrame C D) {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V L G) :
    ListAnswers (h.chart V) (fun e => h.atom (L e)) G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reply := fun a {_} index on ι A rooms carried seed lifts δ hδ =>
    h.listReply (S.reply a index on ι A rooms
      ((ServedChart.carrier_carries V).mpr (h.carries ((ServedChart.carrier_carries (h.chart V)).mp carried))) seed lifts
      δ hδ)

/-- The answered law of a list over a served chart of a frame holds over every core with this frame. -/
theorem SameFrame.answeredLaw (h : SameFrame C D) {V : ServedChart C} {L : Fin v → FrameAtom C}
    (law : AnsweredLaw V L) : AnsweredLaw (h.chart V) fun e => h.atom (L e) := by
  obtain ⟨G, shape, ⟨S⟩⟩ := law
  exact ⟨G, shape, ⟨h.listAnswers S⟩⟩

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft in
/-- Transport the admission and literal answer together across the same frame. -/
def SameFrame.preparedListAnswers (h : SameFrame C D) {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswers V L G) :
    PreparedListAnswers (h.chart V) (fun e => h.atom (L e)) G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := fun a {_} index on ι A rooms carried seed lifts δ hδ =>
    h.listReply (S.reply a index on ι A rooms
      ((ServedChart.carrier_carries V).mpr (h.carries ((ServedChart.carrier_carries (h.chart V)).mp carried))) seed lifts
      δ hδ)

#print axioms SameFrame.preparedListAnswers

#print axioms SameFrame.ownEstimates
#print axioms SameFrame.listReply
#print axioms SameFrame.listAnswers
#print axioms SameFrame.answeredLaw

end Hilbert16.CleanRoom.Series
