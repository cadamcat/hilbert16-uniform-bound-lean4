import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The selected old answer for a solved column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {old : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ}

/-- The two interfaces for reading the numerical answer of the old list.
The prepared interface reads an actual earlier admission. -/
inductive SelectedColumnAnswer (V : ServedChart C) (old : Fin v → FrameAtom C)
    (g : Fin v → PacketRequest m n k b → ℝ) : Type 1
  | ordinary (list : ListAnswers V old g) (answer : list.Answer)
  | admitted (list : PreparedListAnswerData V old g) (answer : list.Answer) (short : list.ShortWindows)

namespace SelectedColumnAnswer

abbrev prepared (list : PreparedListAnswers V old g) (answer : list.Answer) (short : list.ShortWindows) :
    SelectedColumnAnswer V old g :=
  .admitted list.answerData answer short.answerData

def working : SelectedColumnAnswer V old g → ListRequest m n k v b
  | .ordinary law a => law.working a
  | .admitted law a _ => law.working a

def servesAll : SelectedColumnAnswer V old g → Prop
  | .ordinary law a => law.On a univ
  | .admitted law a _ => law.On a univ

/-- The ordinary interface admits the direct reading case. -/
def IsOrdinary : SelectedColumnAnswer V old g → Prop
  | .ordinary _ _ => True
  | .admitted _ _ _ => False

end SelectedColumnAnswer

variable {q d : ℕ} {u : Space q} {b₁ : Space d}
  {P : OrdinaryImplicitProblem Tag F d q b₁ u} {S : RealSquarePacketSystem P}
  {V₀ : ServedChart S.context} {Co : PacketCore Tag F (d + q) (Fin.append b₁ u)}
  {cut : PacketRestriction S.context Co} {members : Fin v → FrameAtom Co}
  {growth : Fin v → PacketRequest m (d + q) k (Fin.append b₁ u) → ℝ}

/-- A prepared paired-column service with the sweep orders on its earlier
family. The earlier reading interval covers the selected answer's reserve. -/
structure AdmittedSweepOrderedColumnService
    (law : PreparedListAnswerData (V₀.restrict cut) members growth) (a : law.Answer)
    (R : PacketRequest m d k b₁) (near : Set (ComplexSpace (d + q)))
    (order jets : ℕ) (side lead span step reserve : ℝ) where
  oldReserve : ℝ
  enough : law.reserve a ≤ oldReserve
  nonnegative : 0 ≤ oldReserve
  depth : RayDepth V₀.chart
  service : WindowServesRoomsAt V₀.chart V₀.mark order V₀.power near depth jets
    (replyReferenceRequest ((law.working a).controls.forSweepOrder (law.good a).sweeps.order)
      oldReserve nonnegative) side lead
  anchored : R.backstep + span ≤ (law.working a).controls.backstep
  early : span + oldReserve + step + 3 ≤ reserve

abbrev PreparedSweepOrderedColumnService (law : PreparedListAnswers (V₀.restrict cut) members growth)
    (a : law.Answer) :=
  AdmittedSweepOrderedColumnService law.answerData a

/-- Select the actual old-chart sweeps for the given numerical answer. -/
def SelectedColumnAnswer.good :
    SelectedColumnAnswer (V₀.restrict cut) members growth → GoodSweeps V₀.chart
  | .ordinary law a => law.good a
  | .admitted law a _ => law.good a

/-- The selected answer's paired service at the orders of its sweeps. -/
def SelectedColumnAnswer.columnService
    (answer : SelectedColumnAnswer (V₀.restrict cut) members growth)
    (R : PacketRequest m d k b₁) (near : Set (ComplexSpace (d + q)))
    (order jets : ℕ) (side lead span step reserve : ℝ) : Prop :=
  match answer with
  | .ordinary law a => PreparedColumnService law R near order jets side lead span step reserve a
  | .admitted law a _ => Nonempty (AdmittedSweepOrderedColumnService law a R near order jets side lead span step reserve)

/-- Read the earlier paired family through the interface of the selected answer. -/
def SelectedColumnAnswer.earlierReply
    (answer : SelectedColumnAnswer (V₀.restrict cut) members growth) {reserve : ℝ}
    (nonnegative : 0 ≤ reserve)
    (fit : answer.working.controls.Refines (replyReferenceRequest answer.working.controls reserve nonnegative)) : Prop :=
  match answer with
  | .ordinary law a =>
      ∀ {α : Type} (E : ControlledPacketTests F (Fin.append b₁ u)
        (replyReferenceRequest (law.working a).controls reserve nonnegative) α),
        E.InAngularRooms → V₀.carrier.Carries E → law.RepliesOnTrials a (E.weaken fit rfl)
  | .admitted law a _ => law.reserve a ≤ reserve

end Hilbert16.CleanRoom.Series
