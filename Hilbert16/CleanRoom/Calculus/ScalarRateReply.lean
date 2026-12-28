import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedRateReply
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # The scalar evaluation using only rate and gap comparisons

The argument uses the carried family directly. It preserves the
ordinary tests, the prescribed lifts and the finite-request growth
estimates of the selected scalar answer.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,223–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ScalarAnswers

open Set Hilbert16.Blueprint
open Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Use the selected scalar answer on the same tests with their rate and
gap comparisons. The carrier and room proofs are supplied by the
original family. -/
theorem exists_evaluation_on_carried_rates (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} (angular : A.InAngularRooms)
    (carried : V.carrier.Carries (rateFamily A)) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) :
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds (rateFamily A) E),
      (∀ i, (E i).lift = (seed i).lift) ∧
      (∀ L, L.Refines (P.working a) → PacketLabelGrowth (rateFamily A) E L (growth L)) ∧
      CommonFar A B.threshold := by
  let Ar := rateFamily A
  have fixes : Ar.InAngularRooms := angular
  obtain ⟨Y, family, _, growthAt, _, _, _, _⟩ := P.reply a ι Ar fixes carried seed
  have move (B : ControlledPacketTests F b (P.working a) ι) (eq : Y.family = B) :
      ∃ (E : ∀ i, PacketEvaluation C (B.test i)) (D : DifferentiatedPacketBounds B E),
        (∀ i, (E i).lift = (seed i).lift) ∧
        ∀ L, L.Refines (P.working a) → PacketLabelGrowth B E L (growth L) := by
    subst B
    exact ⟨Y.evaluation, Y.bounds, fun i => funext fun sign => funext fun j => Y.lifts i sign j, growthAt⟩
  obtain ⟨E, B, own, grows⟩ := move Ar family
  exact ⟨E, B, own, grows, rates B.threshold_expressions⟩

#print axioms exists_evaluation_on_carried_rates

end Hilbert16.CleanRoom.JointGrowth.ScalarAnswers
