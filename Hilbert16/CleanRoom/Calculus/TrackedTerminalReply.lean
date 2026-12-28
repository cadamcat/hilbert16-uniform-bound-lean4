import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossReindexData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalReplyClock
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # The loss and forward receipts of a tracked reply

The terminal comparison uses the particular evaluated packet of the tracked
reply. Its numerical source-loss and forward-readiness estimates are
retained on the same family, with the original evaluation marks and bounds.
Source: `03-separation.tex:91–112,142–172,1335–1392`; `04-calculus.tex:46–77,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Restriction to selected members keeps the same rate and gap thresholds for the losses. -/
theorem NumericalSourceLossesOn.reindex {bounds : DifferentiatedPacketBounds A E}
    (losses : NumericalSourceLossesOn E bounds) (index : κ → ι) :
    NumericalSourceLossesOn (A := A.reindex index) (fun i => E (index i)) (bounds.reindex index) := by
  intro ε positive
  obtain ⟨K, H, K0, common, loss⟩ := losses ε positive
  exact ⟨K, H, K0, common, loss.reindex index⟩

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

/-- Retain the source-loss and forward-readiness receipts with the actual
evaluation selected by the scalar reply. -/
theorem Tracked.exists_evaluation_with_losses (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b (P.working a) ι} {O : StripTests n b ι} {box : Set (ComplexSpace n)}
    (T : Tracked V near A O box) (angular : A.InAngularRooms)
    (taylor : Nonempty (OrdinaryTaylorControl A (P.working a).taylorOrder)) {p : ℝ} (low : 2 < p)
    (high : p ≤ V.power) (power : ∀ i, (A.test i).geometry.sidePower = p)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) :
    ∃ (E : ∀ i, PacketEvaluation C (A.test i)) (bounds : DifferentiatedPacketBounds A E),
      TrackedFamily V near growth A E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
      NumericalSourceLossesOn E bounds ∧
      ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i z, ForwardTarget A far i z → bounds.threshold.Ready (A.test i).path z.re := by
  have carried : V.carrier.Carries A :=
    V.carrier_carries.mpr ⟨T.rulesTo, fun i => (power i).trans_le high, T.toTrackedRays.references, taylor⟩
  obtain ⟨Y, family, _, growthAt, far, common, targets, losses⟩ := P.reply a ι A angular carried seed
  have own i : (Y.evaluation i).lift = (seed i).lift := funext fun sign => funext fun j => Y.lifts i sign j
  have tracked : TrackedFamily V near growth Y.family Y.evaluation := {
    strips := ⟨O, box, family.symm ▸ T⟩
    angular := family.symm ▸ angular
    taylor := family.symm ▸ taylor
    lifts := fun i => by rw [own i, lifts i, (Y.same_inputs i).1]
    power := ⟨p, low, high, fun i => (Y.side_power i).trans (power i)⟩
    labels := growthAt }
  have move (B : ControlledPacketTests F b (P.working a) ι) (eq : Y.family = B) :
      ∃ (E : ∀ i, PacketEvaluation C (B.test i)) (bounds : DifferentiatedPacketBounds B E),
        TrackedFamily V near growth B E ∧ (∀ i, (E i).lift = (seed i).lift) ∧
        NumericalSourceLossesOn E bounds ∧
        ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i z, ForwardTarget A far i z → bounds.threshold.Ready (B.test i).path z.re := by
    subst B
    exact ⟨Y.evaluation, Y.bounds, tracked, own, losses, far, common, fun i z h => (targets i z h).2⟩
  exact move A family

#print axioms Tracked.exists_evaluation_with_losses
#print axioms NumericalSourceLossesOn.reindex

end Hilbert16.CleanRoom.JointGrowth
