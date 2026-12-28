import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTerminalReply
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # The rate comparisons of a tracked scalar reply

The scalar can be evaluated on the same tests with only rate and gap
comparisons. The exact bounds and evaluations then have a view both on
the restricted family and on the original tests. The restricted view is
useful for transporting the numerical estimates through derivatives.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set
open Hilbert16.CleanRoom.RateFamily

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Retaining the numerical bounds on the restricted comparison list
also retains the growth of each demand at its scalar's price. -/
theorem Tracked.exists_evaluation_on_rates (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} {O : StripTests n b ι} {box : Set (ComplexSpace n)}
    (T : Tracked V near A O box) (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder)) {p : ℝ} (low : 2 < p)
    (high : p ≤ V.power) (power : ∀ i, (A.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) :
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds (rateFamily A) E),
      TrackedFamily V near growth A E ∧
      (∀ i, (E i).lift = (seed i).lift) ∧
      (∀ L, L.Refines (P.working a) → PacketLabelGrowth (rateFamily A) E L (growth L)) ∧
      CommonFar A B.threshold := by
  let Ar := rateFamily A
  have fixes : Ar.InAngularRooms := angular
  have taylor' : Nonempty (OrdinaryTaylorControl Ar (P.working a).taylorOrder) := taylor
  have carried : V.carrier.Carries Ar :=
    V.carrier_carries.mpr ⟨T.rulesTo, fun i => (power i).trans_le high, T.toTrackedRays.references, taylor'⟩
  obtain ⟨Y, family, _, growthAt, _, _, _, _⟩ := P.reply a ι Ar fixes carried seed
  have move (B : ControlledPacketTests F b (P.working a) ι) (eq : Y.family = B) :
      ∃ (E : ∀ i, PacketEvaluation C (B.test i)) (D : DifferentiatedPacketBounds B E),
        (∀ i, (E i).lift = (seed i).lift) ∧
        ∀ L, L.Refines (P.working a) → PacketLabelGrowth B E L (growth L) := by
    subst B
    exact ⟨Y.evaluation, Y.bounds, fun i => funext fun sign => funext fun j => Y.lifts i sign j, growthAt⟩
  obtain ⟨E, B, own, grows⟩ := move Ar family
  refine ⟨E, B, ⟨⟨O, box, T⟩, angular, taylor, fun i => (own i).trans (lifts i),
    ⟨p, low, high, power⟩, fun L h => RateFamily.growth (grows L h)⟩, own, grows, rates B.threshold_expressions⟩

#print axioms Tracked.exists_evaluation_on_rates

end Hilbert16.CleanRoom.JointGrowth
