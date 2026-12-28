import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveWithinFamily
import Hilbert16.CleanRoom.Calculus.PositiveWithinReplies
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # The angular replies with leads fixed by the controls

The replies with the constants chosen with the family and one lead chosen with the working request, for a datum
certified
through points at a mark function, give the replies of `PositiveAngularReplies`, whose lead is fixed before the controls
and whose other leads are fixed by the controls before the family, once the Taylor controls
of the families within the controls are within one constant and moduli fixed by the controls
(`repliesWithin_of_after` on the family of all members within the controls). The room chosen before the derivative words
serves every set of words.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The Taylor controls of the families within a set of controls at a working request are within one constant and
moduli fixed by the controls, the moduli below those of the controls. -/
def TaylorWithinControls {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  ∀ (Q : PacketRequest m n k b) (K : FamilyControls m),
    let reference := (D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)
    ∃ (c : ℝ) (μ : ℝ → VanishingModulus),
      (∀ L u, (μ L).value u ≤ (K.smallJets L).value u) ∧
      ∀ (ι : Type) (B : ControlledPacketTests F b reference ι), B.WithinControls K →
        OrdinaryTaylorControl B reference.taylorOrder → TaylorWithin B c μ

/-- The replies with the leads chosen with the family, for a datum certified through points at a mark function, give
the angular replies with leads fixed by the controls when the Taylor controls are within the controls. -/
theorem positiveAngularReplies_of_after {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (after : PositiveAngularRepliesAfterAt (CertifiedThrough D mark) (ZeroPrefixPruned C) D continuation mark)
    (taylor : TaylorWithinControls D) :
    PositiveAngularReplies D continuation mark := by
  intro forward through rebase positive branches request germ asked
  obtain ⟨J, E, room, roomOpen, roomGerm, afterJ⟩ := after forward through rebase positive branches request germ asked
  refine ⟨J, E, room, roomOpen, roomGerm, fun words keeps inside jet taylorOrder => ?_⟩
  obtain ⟨lower, afterLower⟩ := afterJ words keeps inside jet taylorOrder
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, ceilingPos, later⟩ := afterLower bound
  refine ⟨ceiling, ceilingPos, fun request' before retained joinGaps => ?_⟩
  obtain ⟨cut, angle, gapBudget, η, anglePos, gapPos, ηPos, terms, serve⟩ := later request' before retained joinGaps
  refine ⟨cut, angle, gapBudget, η, anglePos, gapPos, ηPos, terms, fun demand Q => ?_⟩
  intro W refines ready working jetBound taylorBound fit closed side angles demands growthUses gapClause coefficients
    agree labels nextUses
  obtain ⟨lead, lead0, replies⟩ :=
    serve demand Q refines ready working jetBound taylorBound fit closed side angles demands growthUses gapClause
      coefficients agree labels nextUses
  refine ⟨lead, fun controls => ?_⟩
  obtain ⟨c, μ, hμ, taylorIn⟩ := taylor Q controls
  obtain ⟨leads, hlead, serveWithin⟩ := repliesWithin_of_after lead0 replies controls c μ hμ
  refine ⟨leads, hlead, ?_⟩
  intro reference ι B A seed covers within carried lifts _ _ taylorB rates
  exact serveWithin ι B seed covers within (taylorIn ι B within taylorB) carried lifts rates

/-- The Taylor controls of the families within a set of controls are within its Taylor constant and small jets. -/
theorem taylorWithinControls {C : PacketCore Tag F n b} (D : PacketData C) : TaylorWithinControls D :=
  fun _ K => ⟨K.jets, K.smallJets, fun _ _ => le_rfl, fun _ _ within _ => within.jets⟩

/-- The replies with the leads chosen with the family, for a datum certified through points at a mark function, give
the angular replies with leads fixed by the controls. -/
theorem positiveAngularReplies_of_afterAt {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (after : PositiveAngularRepliesAfterAt (CertifiedThrough D mark) (ZeroPrefixPruned C) D continuation mark) :
    PositiveAngularReplies D continuation mark :=
  positiveAngularReplies_of_after after (taylorWithinControls D)

#print axioms TaylorWithinControls
#print axioms positiveAngularReplies_of_after
#print axioms taylorWithinControls
#print axioms positiveAngularReplies_of_afterAt

end Hilbert16.CleanRoom
