import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! Choose the source and join rates of the scalar from its operand's working request.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:245–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C} {Z : FrameAtom C}

/-- A one-operand rule pays the selected share of its operand's source rate
and keeps the operand's join rate. -/
theorem OperandMap.rule_replyWithPrecision {x : Fin v} (f : OperandMap (Y x) Z)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (factor : PacketRequest m n k b → PacketRequest m n k b → ℝ)
    (nonnegative : ∀ R O, 0 ≤ factor R O)
    (estimates : f.EstimatesWithPrecision (fun R O source join source' join' =>
      factor R O * source ≤ source' ∧ join' = join)) :
    (f.rule (V := V) G shape).ReplyWithPrecision
      (fun S working source join =>
        (factor (raisedDemand f.map (G x) S) (working ()) * source (), join ())) := by
  intro u W ι A _ _ S _ _ E
  choose src lifts reads using fun i => f.seed_exists (E i)
  refine ⟨fun _ i => src i, fun _ i => lifts i, ?_⟩
  intro L B place same rates _ liftE G' grows growths paid agree _ _ source join floors
  obtain ⟨cut, M, far, names, precision, lift, cutoffs, main, background⟩ :=
    f.member_exists_with_precision (transport := fun R O source join source' join' =>
      factor R O * source ≤ source' ∧ join' = join) (@estimates) (B := B) (same ()) shape rates
    (fun Q small => by
      have h := grows (place ()) Q small
      rwa [growths ()] at h) S (paid ())
  have factor0 := nonnegative (raisedDemand f.map (G x) S) (W.member (place ()))
  have sourcePaid := (mul_le_mul_of_nonneg_left (floors ()).1 factor0).trans precision.1
  have joinPaid := precision.2.symm ▸ (floors ()).2
  refine ⟨cut, M, far, ⟨sourcePaid, joinPaid⟩, names, fun i => (lift i).trans (liftE i), fun i c word z here there => ?_, main, background⟩
  obtain ⟨inside, jets⟩ := cutoffs i c
  obtain ⟨domain, seedJets⟩ := reads i c
  exact (jets word z here).trans ((agree () i (f.cutoffs c) word z (inside here) (domain.symm ▸ there)).trans
    (seedJets word z))

#print axioms OperandMap.rule_replyWithPrecision

end Hilbert16.CleanRoom.JointGrowth
