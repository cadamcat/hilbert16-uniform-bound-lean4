import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOwnAnswerReceipt
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
/-! # Short first columns in the primitive chart

The starting request may ask for a long safe interval. A column in
its initial subinterval serves the original request and gives the
fixed time allowance used in band propagation.
Source: `03-separation.tex:91–112,149–172,435–499`,
`04-calculus.tex:34–77,101–127,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {growth : PacketRequest m n k b → ℝ}
  (P : OwnAnswers V growth)

def shortFirst : OwnAnswers V growth where
  answers := P.answers
  shape := P.shape
  first R := P.first (shortColumnRequest R)
  paid R := (pays_shortColumnRequest R).trans (P.paid _)
  joins R := P.joins (shortColumnRequest R)
  floor R := P.floor (shortColumnRequest R)
  floor_positive R := P.floor_positive _
  floor_same _ _ h := P.floor_same _ _ (shortColumn_same h)
  keeps R := P.keeps (shortColumnRequest R)

theorem shortFirst_width (R : PacketRequest m n k b) :
    (P.shortFirst.plan R).working.safeIntervalLength ≤ 1 :=
  (P.paid (shortColumnRequest R)).safe.trans (min_le_right _ _)

theorem shortFirst_classes {ceiling : ℕ → Fin m → ℝ} (classes : P.ClassOrders ceiling) :
    P.shortFirst.ClassOrders ceiling := by
  obtain ⟨T, fixed, paid, agree⟩ := classes
  exact ⟨fun R => T (shortColumnRequest R), fun _ _ h => fixed _ _ (shortColumn_same h),
    fun R => paid (shortColumnRequest R), fun _ _ h => agree _ _ (shortColumn_same h)⟩

#print axioms shortFirst_width
#print axioms shortFirst_classes

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
