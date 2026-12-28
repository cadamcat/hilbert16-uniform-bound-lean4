import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # Restricting the later requests of a reserved list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

section UnguardedPreparedRecord

variable {s : ℕ} (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- An unguarded prepared answer pays each of its allowed later requests
at its original reserve. Source: `04-calculus.tex:42–77,223–241`. -/
def PreparedListAnswers.of_unguarded
    (S : ReserveDraft.PreparedListAnswers V L G) : PreparedListAnswers V L G LaterWords where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later a part Q nonempty on later _ := S.later a part Q nonempty on later
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := S.reply

/-- The guarded projection keeps the selected sweep windows. -/
theorem PreparedListAnswers.ShortWindows.of_unguarded
    {S : ReserveDraft.PreparedListAnswers V L G} (short : S.ShortWindows) :
    (PreparedListAnswers.of_unguarded LaterWords S).ShortWindows :=
  ⟨short.fits, short.orders, short.reply⟩

/-- The guarded list uses the same chart, finite-order room services
and selected reserved answers. -/
theorem PreparedListedLaw.of_unguarded {Y : Fin s → FrameAtom C}
    (law : ReserveDraft.PreparedListedLaw C Y) : PreparedListedLaw LaterWords C Y := by
  obtain ⟨V, near, order, finite, regime, context⟩ := law
  obtain ⟨growth, shape, answers, short⟩ := finite.answered
  exact ⟨V, near, order, ⟨finite.service, finite.background_marks, finite.marks, finite.reads, finite.coherent,
    ⟨growth, shape, PreparedListAnswers.of_unguarded LaterWords answers,
      PreparedListAnswers.ShortWindows.of_unguarded LaterWords short⟩,
    finite.inside, finite.zero_pruned⟩, regime, context⟩

/-- Retain the occurrence, recut and joint witnesses of an existing
reserved record when later asks are restricted by a predicate.
Source: `04-calculus.tex:223–241,407–432,623–652`. -/
theorem PreparedRecorded.of_unguarded {X : Fin v → PacketCore Tag F n b}
    (old : ReserveDraft.PreparedRecorded C X) : PreparedRecorded LaterWords C X := by
  obtain ⟨u, Y, index, same, room, law, recuts, joint⟩ := old
  refine ⟨u, Y, index, same, room, PreparedListedLaw.of_unguarded LaterWords law, ?_, joint⟩
  intro U W context inside nonempty regime
  exact PreparedListedLaw.of_unguarded LaterWords (recuts U W context inside nonempty regime)

#print axioms PreparedListAnswers.ShortWindows.of_unguarded
#print axioms PreparedRecorded.of_unguarded

end UnguardedPreparedRecord

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
