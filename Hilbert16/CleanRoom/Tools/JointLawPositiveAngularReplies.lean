import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRebaseOnPreparedReply
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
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

set_option autoImplicit false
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

/-- When the continuation answers on forward targets (`ForwardContinuation`), the datum is certified through points at a
mark function for the lifts (`CertifiedThrough`: the interpolation tests belong to such a family,
`04-calculus.tex:80–90`; the lifts of its members are the marks of their free logarithms), its certified families have
successors along every later request whose rooms lie inside theirs (`RebaseWithRoomInclusions`, `03-separation.tex:91–112,
1211–1287`) and the scalar is
positive (the array of
its tree is positive, `04-calculus.tex:540–605`) with its tree pruned at the zero prefixes (`ZeroPrefixPruned`: a zero
prefix with a child is reachable, so the zero packets which the cleanup inserts are its own raws,
`04-calculus.tex:494–499,571–573`), the responses of a datum and its complex
continuation carry the angular positive estimates on the families which the chart of the datum carries in the angular
rooms, with one room and one ceiling of the retained angles after the derivative words and orders and a bound of the
orders of the working requests. An order `J`, a finite list `E` of requests (the symbol demands of the words) and the
room are chosen with every finite set of derivative words; the working request asks the finite demands of each member of
`E` (`DemandsIn`), and the order and the room are those which their symbols need. The order is
asked by the readers of the orders of their words before the first join (every finite request can use a larger working
Taylor order, `04-calculus.tex:199–202`; its ordinary neighbourhoods may depend on it, `04-calculus.tex:34–37`). A lower bound
of the side weight is chosen with the words of a request which keeps its labels, asks only these words and has orders at least `J`;
the ceiling with the bound. The working request refines the later request, so its backstep is at least that of the later
request; the estimates are read a lead beyond it (fixed backsteps and slightly larger argument ranges are available,
`04-calculus.tex:41–43,735–742`). The lead, the bound and the decay of the estimates, and the leads of the limits and the
free decays at each accuracy, depend only on the controls of the family (`FamilyControls`): the common bound, the
polylog and buffer exponents, the floors, the angular parameters of the rooms, the rate and gap comparisons, the moduli of
the flag errors, of the small jets, of the cap comparisons and of the slow forward jets, the constant of the ordinary
Taylor control, and the drift and Taylor constants of the ordinary tests (its members are besides explicit from their
working starts, a clause without a constant);
they are chosen before the family (the backstep is chosen using the common lower bound, `03-separation.tex:91–101`).
The lead of the answers, the fixed loss of the backstep, is one number chosen after the working request and before the
controls, from the request and the flag constants (`03-separation.tex:1376–1394`). The
cuts, the ceiling of the
other angles, the ceiling of the budgets of new gap transitions and the part `η` of the side weight are chosen with the
later request, before the ready input. A gap transition at a retained join is one of the later request; the working
request has a gap transition at every band. The growth of
the kept children of the cuts and of the asked words is read on a request whose labels, uses, words and transitions the
working request asks (the continuation grows on it, `ForwardContinuation`), at the growth constant of the datum, below a part `η` of the side
weight, together with the kept children of the planned cuts of the
new gap transitions. The demand refines the later request apart from the angles. The seeds of the family have as lifts
the marks of the free logarithms of its members (the readers' seeds are such marks). On a family whose threshold reads
rates and gaps only the response is the reply on the family itself, keeping the angle and the good contour of every join,
not necessarily admitted by the continuation,
with one side weight above the requested one, Taylor control, the ordinary tests and later anchors of the family, the
planned cuts and the source losses, the uniform packet bounds and the cleaned transitions which the later request asks.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/
def PositiveAngularReplies {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ForwardContinuation D continuation → CertifiedThrough D mark →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)),
    IsOpen room ∧ complexify b ∈ room ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ),
          0 < angle ∧ 0 < gapBudget ∧ 0 < η ∧
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            CleanupTermsFit cut W → closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ e ∈ E, JointGrowth.DemandsIn e W) →
            (∃ L : PacketRequest m n k b, L.labels ⊆ W.labels ∧ (∀ u ∈ L.domainUses, u ∈ W.domainUses) ∧
              L.derivatives ⊆ W.derivatives ∧ (∀ t ∈ L.transitions, t ∈ W.transitions) ∧
              (∀ t ht hzero a, a ∈ (cut t ht hzero).terms → 0 ≤ a →
                (PacketLabel.child t.band t.prefixValues a).1 ≠ Fin.last m →
                ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
                  owner := t.band, region := .fringe} : PacketDomainUse m) ∈ L.domainUses) ∧
              (∀ t (ht : t ∈ W.transitions), t ∉ request'.transitions → ∀ a ∈ ((D.plan Q).truncation t ht).terms,
                0 ≤ a → (PacketLabel.child t.band t.prefixValues a).1 ≠ Fin.last m →
                ({sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
                  owner := t.band, region := .fringe} : PacketDomainUse m) ∈ L.domainUses) ∧
              request'.derivatives ⊆ L.derivatives ∧
              2 * (D.uniform_forward_anchors.growthBound L + 1) ≤ η * W.minimumSideWeight) →
            (∀ sign (j : Fin m), ∃ t ∈ W.transitions, t.sign = sign ∧ t.band = j ∧
              t.prefixValues = 0 ∧ 0 < t.budget ∧ (t.budget ≤ gapBudget ∨ t ∈ request'.transitions)) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            (∀ sign (j : Fin m) (h : j.val + 1 < m),
              ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
                backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses) →
            ∃ lead : ℝ, ∀ controls : FamilyControls m, ∃ leads : AngularLeads n k, leads.lead = lead ∧
            let reference := W.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)
            ∀ (ι : Type) (B : ControlledPacketTests F b reference ι),
              let A := B.weaken (W.refines_familyAdmission (D.familyReserve_nonnegative Q)) rfl
              ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i),
              A.Covers (D.plan Q).comparisons → B.WithinControls controls → D.carrier.Carries B →
              (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl B reference.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
                (∃ side : ℝ, W.minimumSideWeight ≤ side ∧ ∀ i, (O.family.test i).geometry.sideWeight = side) ∧
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) ∧
                (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
                (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
                PlannedCuts (D.plan Q) O ∧ ResponseSourceLosses O ∧
                TargetAngularPacketBoundsFrom request' leads O ∧ TargetCleanedTransitionsFrom cut leads O

#print axioms ForwardContinuation
#print axioms PositiveAngularReplies

end Hilbert16.CleanRoom
