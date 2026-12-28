import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared record with a trivial later word condition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {X : Fin s → PacketCore Tag F n b}

/-- The same reserved answer serves a trivial later word condition.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77`. -/
def PreparedListAnswers.ofCanonical (S : ReserveDraft.PreparedListAnswers V Y G) :
    PreparedListAnswers V Y G (fun _ _ => True) where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later a part ask active on extension _ := S.later a part ask active on extension
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := S.reply

private theorem canonical_to_listed (old : ReserveDraft.PreparedListedLaw C Y) :
    PreparedListedLaw (fun _ _ => True) C Y := by
  obtain ⟨V, near, order, finite, regime, anchor, same⟩ := old
  obtain ⟨growth, shape, S, short⟩ := finite.answered
  exact ⟨V, near, order, ⟨finite.service, finite.background_marks, finite.marks, finite.reads,
    finite.coherent, ⟨growth, shape, PreparedListAnswers.ofCanonical S, ⟨short.fits, short.orders, short.reply⟩⟩,
    finite.inside, finite.zero_pruned⟩, regime, anchor, same⟩

/-- The guarded calculation can read the original and recut answers
of the canonical reserved record at the same retained occurrences.
Source: `04-calculus.tex:42–77,95–127,223–241,1121–1133`. -/
theorem PreparedRecorded.ofCanonical (old : ReserveDraft.PreparedRecorded C X) :
    PreparedRecorded (fun _ _ => True) C X := by
  obtain ⟨v, Y, index, same, room, law, recuts, joint⟩ := old
  exact ⟨v, Y, index, same, room, canonical_to_listed law,
    fun U W context inside nonempty regime =>
      canonical_to_listed (recuts U W context inside nonempty regime), joint⟩

/-- Discharging the trivial guard recovers the canonical reader on the
same working requests, stored reserve and short windows.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77`. -/
def PreparedListAnswers.toCanonical (S : PreparedListAnswers V Y G (fun _ _ => True)) :
    ReserveDraft.PreparedListAnswers V Y G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later a part ask active on extension := S.later a part ask active on extension (fun _ _ => trivial)
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := S.reply

private theorem listed_to_canonical (old : PreparedListedLaw (fun _ _ => True) C Y) :
    ReserveDraft.PreparedListedLaw C Y := by
  obtain ⟨V, near, order, finite, regime, anchor, same⟩ := old
  obtain ⟨growth, shape, S, short⟩ := finite.answered
  exact ⟨V, near, order, ⟨finite.service, finite.background_marks, finite.marks, finite.reads,
    finite.coherent, ⟨growth, shape, S.toCanonical, ⟨short.fits, short.orders, short.reply⟩⟩,
    finite.inside, finite.zero_pruned⟩, regime, anchor, same⟩

theorem PreparedRecorded.toCanonical (old : PreparedRecorded (fun _ _ => True) C X) :
    ReserveDraft.PreparedRecorded C X := by
  obtain ⟨v, Y, index, same, room, law, recuts, joint⟩ := old
  exact ⟨v, Y, index, same, room, listed_to_canonical law,
    fun U W context inside nonempty regime =>
      listed_to_canonical (recuts U W context inside nonempty regime), joint⟩

#print axioms PreparedRecorded.ofCanonical
#print axioms PreparedRecorded.toCanonical

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
