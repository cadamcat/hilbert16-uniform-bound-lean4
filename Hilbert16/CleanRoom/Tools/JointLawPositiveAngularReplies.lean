import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
/-! # Responses with the angular positive estimates

The analytic core of the angular estimates of a positive scalar, on one datum of the scalar and its complex
continuation. The finite request comes first: every finite set of derivative words fixes an order and one open room
about the ordinary point (its ordinary neighbourhoods may depend on the finite request). A later request which keeps its labels, asks only these words and has its orders at least this
order fixes a lower bound of the side weight; then a bound of the orders of the working requests fixes one positive
ceiling of the retained angles. For every request which agrees with it before the ceiling, has its retained
angles below the ceiling and a gap transition at every retained join, cleaned cuts are chosen with their children below the budgets, together with
a ceiling of the other angles, a ceiling of the budgets of new gap transitions and a part of
the side weight which absorbs the growth of the kept children. At every ready input whose working request works for the
later request, has its orders at most the bound and its side weight at least the lower bound, pays the cuts, keeps these
bounds, has a growth extension for the kept children and the asked words, and
has the closure of its larger box in the room, for every set of controls (`FamilyControls`) the leads and
constants of the estimates are fixed; then every family within these controls in the rooms of the continuation which the
chart of the datum carries, with cap and Taylor control and a threshold read on rates and gaps, has a response with the
same ordinary tests which carries the estimates that the later request asks: for its words, at every band, at the
forward targets the lead beyond the backstep of the working request, from thresholds chosen with the family and the
response.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The complex continuation of a datum answers on forward targets of families whose thresholds read rates and gaps
only. Its admitted responses keep the joins of the family, the planned receipt of the request and such thresholds, grow
at the datum's constants with thresholds read on rates and gaps only, also for every finite request whose labels, uses,
derivative words and transitions the working request asks, whatever its other controls, are started and ready at the
forward targets of one common far threshold and absorb their source losses there, as the planned responses of the datum
do on their full forward domains. An anchor clock would not be ready near the cut of the forward targets.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:40–77,101–122,228–231,288–310`. -/
def ForwardContinuation {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D) :
    Prop :=
  ∀ R Q, continuation.ready R Q → ∀ (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (D.plan Q).comparisons → continuation.rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder →
    (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ response : FlagPacketResponse A seed, response.KeepsJoins ∧
      continuation.evaluations.accepts Q ι response.family response.evaluation ∧
      continuation.rooms.familyRoom Q ι response.family ∧
      (∀ e ∈ response.family.threshold.comparisons, RateGapExpression e.1) ∧
      Nonempty (OrdinaryTaylorControl response.family (D.plan Q).working.taylorOrder) ∧
      (∀ i, (response.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
      PlannedCuts (D.plan Q) response ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        PacketLabelGrowthAt response.family response.evaluation L H (D.uniform_forward_anchors.growthBound L)) ∧
      (∀ L : PacketRequest m n k b, L.labels ⊆ (D.plan Q).working.labels →
        (∀ u ∈ L.domainUses, u ∈ (D.plan Q).working.domainUses) → L.derivatives ⊆ (D.plan Q).working.derivatives →
        (∀ t ∈ L.transitions, t ∈ (D.plan Q).working.transitions) → ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
        PacketLabelGrowthAt response.family response.evaluation L H (D.uniform_forward_anchors.growthBound L)) ∧
      (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets response far) ∧
      ResponseSourceLosses response

end Hilbert16.CleanRoom
