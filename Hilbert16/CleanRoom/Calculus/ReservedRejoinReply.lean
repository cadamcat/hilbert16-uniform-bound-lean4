import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.RejoinedTrialReadingCut
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The old reply on the literal paired rejoin

At each chosen predecessor the rejoin is made on the reserve of the
old working request. Its safe-column reply reads at the original cut.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:42–77,101–127`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (law : ListAnswers V L g)
  {a : law.Answer} {ι : Type} {reserve : ℝ} {nonnegative : 0 ≤ reserve}

private def reservedRejoinRequest (W : PacketRequest m n k b) :
    PacketRequest m n k b :=
  W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)

/-- Rejoining first and cutting back uses the exact family received
from the selected old answer. -/
theorem repliesOnTrials_of_reservedRejoin (A : ControlledPacketTests F b (reservedRejoinRequest (nonnegative := nonnegative) (law.working a).controls) ι)
    (D : RejoinedTrialData A) (fit : (law.working a).controls.Refines (reservedRejoinRequest (nonnegative := nonnegative) (law.working a).controls))
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries A)
    (reply : ∀ E : ControlledPacketTests F b (reservedRejoinRequest (nonnegative := nonnegative) (law.working a).controls) ι,
      E.InAngularRooms → V.carrier.Carries E → law.RepliesOnTrials a (E.weaken fit rfl)) :
    law.RepliesOnTrials a (D.readingCut (reserve0 := nonnegative) fit).family := by
  rw [D.readingCut_family fit]
  exact reply D.family angular (D.carries V.carrier carried)

section ReadingFamily

variable {q : ℕ} {u : Space q} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {W : PacketRequest m (n + q) k (Fin.append b u)}

local notation "Long" => W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)

/-- Restricting the comparisons to rates and gaps commutes with the
literal reading cut and the grouping of the paired trials. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.rateGapOnly_readingFamily
    {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ι}
    {near : Set (ComplexSpace (n + q))} {order : ℕ}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {X : WindowFrameTrials K near order A}
    (S : WindowFrameServing K mark power Long X) (fit : W.Refines Long)
    (late : ∀ i, (S.actual.test i).workingAnchor - W.backstep < (X.point i).re)
    {ν : Type} (pick : ν → ι) :
    let short : WindowFrameServing K mark power W X := S.atReadingCut (reserve0 := nonnegative) fit late
    let old := (WindowFrameServing.rateGapOnly (W := Long) S).actual.reindex pick
    short.rateGapOnly.actual.reindex pick = ControlledPacketTests.weaken (R := W) (O := Long) old fit rfl := rfl

end ReadingFamily

#print axioms repliesOnTrials_of_reservedRejoin
#print axioms Hilbert16.CleanRoom.WindowFrameServing.rateGapOnly_readingFamily

end Hilbert16.CleanRoom.Series
