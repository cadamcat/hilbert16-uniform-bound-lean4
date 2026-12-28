import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularParts
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCutChildren
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveInsideCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAsked
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveWithinAssembly
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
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
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The analytic core for a datum certified through points at a mark function

The analytic core and its part inside the contours with the datum certified through points at a mark function
(`CertifiedThrough D mark`) and the seeds of the families marked by the free logarithms of their members. The core
splits into the deleted children (`NegativeCoreAsked`, which reads neither) and the part inside the contours; with the
room inside the coefficient domains of the positive terminal children of the zero prefixes below two
(`exists_terminalChildren_room`) and gap budgets at most one it gives, from a continuation whose responses keep their
joins (`ForwardContinuation`), the replies with the constants chosen with the family and one lead, the largest of
the lead of the core (chosen after the asked words) and the difference of the backsteps of the working and the later
request, and so the angular replies of the text (`positiveAngularReplies_of_afterAt`). The part inside the contours
follows from
the statement on sequences of marked configurations.
Source: `03-separation.tex:91–147,222–265,1211–1427`; `04-calculus.tex:34–77,128–134,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The analytic core for a datum certified through points at a mark function, on families whose seeds are marked. -/
def PositiveAnalyticCoreMark (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  CertifiedThrough D mark →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ),
    IsOpen room ∧ complexify b ∈ room ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle gapBudget : ℝ, 0 < angle ∧ 0 < gapBudget ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            (∀ e ∈ E, JointGrowth.DemandsIn e W) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              (∃ K : FamilyControls m, A.WithinControls K) →
              (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                (∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
                  L.derivatives ⊆ W.derivatives → (∀ t ∈ L.transitions, t ∈ W.transitions) → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                NegativeChildrenSmall (D.plan Q) request'
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O ∧
                  (ZeroPrefixGaps request' O →
                    ZeroPrefixJetBoundsInside request' O lead ∧ ZeroPrefixJetLimitsInside request' O ∧
                      ZeroPrefixFreeDecayInside request' O)

/-- The gap estimate can start before the interior estimate by a
fixed amount, allowing a safe column on the intervening interval.
Source: `03-separation.tex:435–499`, `04-calculus.tex:46–77,540–605`. -/
def PositiveAnalyticCoreMarkWithStart (earlier : ℝ → ℝ) (mode : TerminalStripMode) (fromLead : Bool) (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  mode.through D mark →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ),
    IsOpen room ∧ complexify b ∈ room ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle gapBudget : ℝ, 0 < angle ∧ 0 < gapBudget ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            (∀ e ∈ E, JointGrowth.DemandsIn e W) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              mode.familyWithin A →
              (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                (∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
                  L.derivatives ⊆ W.derivatives → (∀ t ∈ L.transitions, t ∈ W.transitions) → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                (if fromLead then NegativeChildrenSmallAfter (D.plan Q) request'
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O (max 0 (earlier lead))
                  else NegativeChildrenSmall (D.plan Q) request'
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O) ∧
                  ((if fromLead then ZeroPrefixGapsOn request' O (fun i z => max 0 (earlier lead) ≤ familyLead A i z)
                    else ZeroPrefixGaps request' O) →
                    ZeroPrefixJetBoundsInside request' O lead ∧
                  ZeroPrefixJetLimitsInside request' O (if mode.fixedLead then some lead else none) ∧
                      ZeroPrefixFreeDecayInside request' O (if mode.fixedLead then some lead else none))

abbrev PositiveAnalyticCoreMarkWith (mode : TerminalStripMode) (fromLead : Bool)
    (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  PositiveAnalyticCoreMarkWithStart id mode fromLead D continuation mark

/-- The original analytic core reads the gaps throughout the forward domain. -/
abbrev PositiveAnalyticCoreMarkUsing (mode : TerminalStripMode) (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  PositiveAnalyticCoreMarkWith mode false D continuation mark

/-- The part of the analytic core inside the contours for a datum certified through points at a mark function, on
families whose seeds are marked. -/
def InsideCoreMark (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  CertifiedThrough D mark →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ),
    IsOpen room ∧ complexify b ∈ room ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle : ℝ, 0 < angle ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            (∀ e ∈ E, JointGrowth.DemandsIn e W) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              (∃ K : FamilyControls m, A.WithinControls K) →
              (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                (∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
                  L.derivatives ⊆ W.derivatives → (∀ t ∈ L.transitions, t ∈ W.transitions) → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                ZeroPrefixGaps request' O →
                ZeroPrefixJetBoundsInside request' O lead ∧ ZeroPrefixJetLimitsInside request' O ∧
                  ZeroPrefixFreeDecayInside request' O

/-- The lead for the inside estimates, with an optional lower bound from cleanup. -/
abbrev InteriorLead (minimum : Option ℝ) : Type :=
  match minimum with
  | none => ℝ
  | some L => {lead : ℝ // L ≤ lead}

/-- The distance from the working cut at which the inside estimates are read. -/
def InteriorLead.value : (minimum : Option ℝ) → InteriorLead minimum → ℝ
  | none, lead => lead
  | some _, lead => lead.val

def InsideCoreMarkWithStart (earlier : ℝ → ℝ) (mode : TerminalStripMode) (minimum : Option ℝ) (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  mode.through D mark →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : InteriorLead minimum),
    IsOpen room ∧ complexify b ∈ room ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle : ℝ, 0 < angle ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            (∀ e ∈ E, JointGrowth.DemandsIn e W) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              mode.familyWithin A →
              (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                (∀ L : PacketRequest m n k b, L.GrowthExtension Q → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                (∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
                  L.derivatives ⊆ W.derivatives → (∀ t ∈ L.transitions, t ∈ W.transitions) → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                (if minimum.isSome then ZeroPrefixGapsOn request' O
                  (fun i z => max 0 (earlier (InteriorLead.value minimum lead)) ≤ familyLead A i z)
                  else ZeroPrefixGaps request' O) →
                ZeroPrefixJetBoundsInside request' O (InteriorLead.value minimum lead) ∧
                  ZeroPrefixJetLimitsInside request' O (if mode.fixedLead then some (InteriorLead.value minimum lead) else none) ∧
                  ZeroPrefixFreeDecayInside request' O (if mode.fixedLead then some (InteriorLead.value minimum lead) else none)

abbrev InsideCoreMarkWith (mode : TerminalStripMode) (minimum : Option ℝ)
    (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  InsideCoreMarkWithStart id mode minimum D continuation mark

/-- The inside estimates when the gaps are known throughout the forward domain. -/
abbrev InsideCoreMarkUsing (mode : TerminalStripMode) (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  InsideCoreMarkWith mode none D continuation mark

/-- The analytic core at a mark function from its two parts. -/
theorem positiveAnalyticCoreMark_of_partsUsing {mode : TerminalStripMode} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (negative : NegativeCoreAsked D continuation) (inside : InsideCoreMarkUsing mode D continuation mark) :
    PositiveAnalyticCoreMarkUsing mode D continuation mark := by
  intro through rebase positive branches request germ asked
  obtain ⟨JN, EN, roomN, openN, germN, wordsN⟩ := negative positive branches request germ asked
  obtain ⟨JI, EI, roomI, leadI, openI, germI, wordsI⟩ := inside through rebase positive branches request germ asked
  refine ⟨max JN JI, EN ++ EI, roomN ∩ roomI, leadI, openN.inter openI, ⟨germN, germI⟩,
    fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lowerN, boundN⟩ :=
    wordsN words keeps inside ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
  obtain ⟨lowerI, boundI⟩ :=
    wordsI words keeps inside ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor)
  refine ⟨max lowerN lowerI, fun bound => ?_⟩
  obtain ⟨ceilN, posN, laterN⟩ := boundN bound
  obtain ⟨ceilI, posI, laterI⟩ := boundI bound
  refine ⟨fun j => min (ceilN j) (ceilI j), fun j => lt_min (posN j) (posI j),
    fun request' before retained joinGaps => ?_⟩
  obtain ⟨angleN, gapN, angleNpos, gapNpos, serveN⟩ :=
    laterN request' before (fun j hj => (retained j hj).trans (min_le_left _ _)) joinGaps
  obtain ⟨angleI, angleIpos, serveI⟩ :=
    laterI request' before (fun j hj => (retained j hj).trans (min_le_right _ _)) joinGaps
  refine ⟨min angleN angleI, gapN, lt_min angleNpos angleIpos,
    gapNpos, ?_⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels demands ι A
    seed covers angular carried within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets
    growthO askedO
  exact ⟨serveN demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_left)
      ((le_max_left _ _).trans side) (fun j hj => (angles j hj).trans (min_le_left _ _))
      coefficients agree labels (fun e he => demands e (List.mem_append_left _ he)) ι A seed covers angular carried
      cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO,
    serveI demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_right)
      ((le_max_right _ _).trans side) (fun j hj => (angles j hj).trans (min_le_right _ _))
      coefficients agree labels (fun e he => demands e (List.mem_append_right _ he)) ι A seed covers angular carried
      within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets growthO askedO⟩

theorem positiveAnalyticCoreMark_of_parts {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (negative : NegativeCoreAsked D continuation) (inside : InsideCoreMark D continuation mark) :
    PositiveAnalyticCoreMark D continuation mark :=
  positiveAnalyticCoreMark_of_partsUsing (mode := .slow) negative inside

/-- The strictly positive terminal children of the zero prefixes below a bound are finitely many, so their coefficient
domains contain one open neighbourhood of the germ. Source: `04-calculus.tex:46–50,494–537`. -/
theorem exists_terminalChildren_room (C : PacketCore Tag F n b) (B : ℝ) :
    ∃ T : Set (ComplexSpace n), IsOpen T ∧ complexify b ∈ T ∧
      ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < B →
        ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
          T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain := by
  classical
  let X : Set (Bool × Space m) := ⋃ sign : Bool, ⋃ j : Fin m, ⋃ a ∈ C.tree.children sign j 0 ∩ Set.Iic B,
    {x | ∃ terminal : (PacketLabel.child j (0 : Space j.val) a).1 = Fin.last m,
      x = (sign, (PacketLabel.child j (0 : Space j.val) a).terminalExponent terminal)}
  have finite : X.Finite := Set.finite_iUnion fun sign => Set.finite_iUnion fun j =>
    (C.tree.children_left_finite sign j 0 B).biUnion fun a _ => Set.Subsingleton.finite (by
      rintro x ⟨h, rfl⟩ y ⟨h', rfl⟩
      rfl)
  refine ⟨⋂ x ∈ X, (C.coefficient x.1 x.2).domain,
    finite.isOpen_biInter fun x _ => (C.coefficient x.1 x.2).domain_open,
    Set.mem_iInter₂.mpr fun x _ => (C.coefficient x.1 x.2).contains_germ, ?_⟩
  intro sign j π a hπ child below terminal
  subst hπ
  refine Set.biInter_subset_of_mem (t := fun x : Bool × Space m => (C.coefficient x.1 x.2).domain)
    (x := (sign, (PacketLabel.child j (0 : Space j.val) a).terminalExponent terminal)) ?_
  exact Set.mem_iUnion_of_mem sign (Set.mem_iUnion_of_mem j (Set.mem_biUnion (x := a) ⟨child, below.le⟩
    ⟨terminal, rfl⟩))

/-- The replies with the constants chosen with the family and one lead chosen after the working request, at a datum
certified through points at a mark function, from a continuation whose responses keep their joins and the analytic
core at the mark function. The room lies in the coefficient domains of the strictly positive terminal children
of the zero prefixes below `2`, and the ceiling of the budgets of new gap transitions is at most `1`, so the planned
truncations of the new gap transitions fit the room. -/
theorem positiveAngularReplies_of_coreMarkWithStart {earlier : ℝ → ℝ} (le : ∀ t, earlier t ≤ t)
    {mode : TerminalStripMode} {fromLead : Bool} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) 
    (fixed : fromLead = true → mode.fixedLead = true) (core : PositiveAnalyticCoreMarkWithStart earlier mode fromLead D continuation mark) :
    PositiveAngularRepliesAfterAtUsing mode (mode.through D mark) (ZeroPrefixPruned C) D continuation mark := by
  classical
  intro _ through rebase positive branches request germ asked
  obtain ⟨J, E, room, lead, roomOpen, roomGerm, afterAsked⟩ :=
    core through rebase positive branches request germ asked
  obtain ⟨T, Topen, Tgerm, terminalRoom⟩ := exists_terminalChildren_room C 2
  refine ⟨J, E, room ∩ T, max 0 lead, roomOpen.inter Topen, ⟨roomGerm, Tgerm⟩, le_max_left _ _,
    fun words keepsWords inside jet taylor => ?_⟩
  obtain ⟨lower, afterLower⟩ := afterAsked words keepsWords inside jet taylor
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, ceilingPos, later⟩ := afterLower bound
  refine ⟨ceiling, ceilingPos, fun request' before retained joinGaps => ?_⟩
  obtain ⟨angle, gapBudget, anglePos, gapPos, serve⟩ := later request' before retained joinGaps
  let cut := sourceCleanupCut C request'
  obtain ⟨ηc, ηcPos, cutMargin⟩ := exists_cut_margin cut
  let S : ℝ := ∑ t ∈ request'.transitions.toFinset, |t.budget|
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ηg, ηgPos, childMargin⟩ := exists_zero_children_margin C (gapBudget + S + 1)
  refine ⟨cut, angle, min gapBudget 1, min ηc ηg, anglePos, lt_min gapPos one_pos, lt_min ηcPos ηgPos,
    rfl, sourceCleanupCut_terms C request', ?_⟩
  intro demand Q W refines ready working jetBound taylorBound fit closed side angles demands growthUses gapClause
    coefficients agree labels nextUses
  intro ι (A : ControlledPacketTests F b W ι) seed covers angular carried within marks cap rooms taylor rateGap
  set P := D.plan Q with hP
  set η := min ηc ηg with hη
  have ηPos : 0 < η := lt_min ηcPos ηgPos
  -- the facts of the working request
  have transitions : ∀ t ∈ request'.transitions, t ∈ W.transitions := working.2.2.2.2.2.2.1
  have wordsW : ∀ word ∈ request'.derivatives, word ∈ W.derivatives := working.2.2.1
  have contains : ∀ t ht hzero, (P.truncation t (transitions t ht)).terms ⊆ (cut t ht hzero).terms :=
    fun t ht _ => planned_terms_subset t (transitions t ht) (le_of_eq rfl)
  -- the response
  obtain ⟨O, keepsO, accepts, roomsO, _, taylorO, ordinary, anchors, cuts, growthAll, growthIn, atTargets, losses⟩ :=
    forwardKeeps demand Q ready ι A seed covers rooms taylor rateGap
  obtain ⟨negative, inside⟩ :=
    serve demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_left) side angles coefficients
      agree labels demands ι A seed covers angular
      carried within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets growthAll growthIn
  obtain ⟨L, labelsL, usesL, wordsL, transitionsL, cutUses, gapUses, words, side⟩ := growthUses
  obtain ⟨HL, commonL, growth⟩ := growthIn L labelsL usesL wordsL transitionsL
  have growthReady : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i z, ForwardTarget A H i z → HL.Ready (A.test i).path z.re :=
    ⟨HL, commonL, fun _ _ target => target.2.2⟩
  have sideBound : 2 * (D.uniform_forward_anchors.growthBound L + 1) / η ≤ W.minimumSideWeight := by
    rw [div_le_iff₀ ηPos]
    linarith
  -- the gap transitions
  let gap : TransitionRequest m → Prop := fun t => t ∈ request'.transitions ∨ t.budget ≤ min gapBudget 1
  have gapTransitions : ∀ sign (j : Fin m), ∃ t, ∃ _ : t ∈ W.transitions,
      gap t ∧ t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget := by
    intro sign j
    obtain ⟨t, ht, tsign, tband, tzero, tpos, tgap⟩ := gapClause sign j
    exact ⟨t, ht, tgap.symm, tsign, tband, tzero, tpos⟩
  -- a planned child of a transition of the later request is a child of its cut
  have plannedInCut {t : TransitionRequest m} (own : t ∈ request'.transitions) (ht : t ∈ W.transitions)
      (hzero : t.prefixValues = 0) {a : ℝ} (ha : a ∈ (P.truncation t ht).terms) : a ∈ (cut t own hzero).terms :=
    contains t own hzero ha
  have gapFit' : ∀ t (ht : t ∈ W.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a →
      ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
        closure W.ordinary.larger ⊆
          (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain := by
    intro t ht hgap hzero a ha pos terminal
    rcases hgap with own | low
    · exact (fit t own hzero a (plannedInCut own ht hzero ha) pos.le).2 terminal
    · have below : a < 2 := by
        have term := P.truncation_terms t ht a ha
        have budget : max 0 t.budget ≤ 1 := max_le zero_le_one (low.trans (min_le_right _ _))
        linarith
      exact (closed.trans inter_subset_right).trans (terminalRoom t.sign t.band t.prefixValues a hzero
        (((P.truncation t ht).exact_terms a).mp ha).1 below terminal)
  have gapUses' : ∀ t (ht : t ∈ W.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses := by
    intro t ht hgap hzero a ha pos next
    rcases hgap with own | low
    · exact cutUses t own hzero a (plannedInCut own ht hzero ha) pos.le (child_ne_last next _ a)
    · by_cases own : t ∈ request'.transitions
      · exact cutUses t own hzero a (plannedInCut own ht hzero ha) pos.le (child_ne_last next _ a)
      · exact gapUses t ht own a ha pos.le (child_ne_last next _ a)
  have uses : ∀ t (ht : t ∈ request'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms,
      0 ≤ a → t.band.val + 1 < m →
      (⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩ : PacketDomainUse m) ∈
        L.domainUses :=
    fun t ht hzero a ha nonneg next => cutUses t ht hzero a ha nonneg (child_ne_last next _ a)
  -- the margins
  have margin : ∀ t (ht : t ∈ request'.transitions) (hzero : t.prefixValues = 0), ∀ a ∈ (cut t ht hzero).terms,
      (0 < a → 4 * η ≤ a) ∧ (t.budget < a → t.budget + 2 * η ≤ a) := by
    intro t ht hzero a ha
    obtain ⟨first, second⟩ := cutMargin t ht hzero a ha
    have le : η ≤ ηc := min_le_left _ _
    exact ⟨fun pos => by linarith [first pos], fun above => by linarith [second above]⟩
  have gapMargin : ∀ t (ht : t ∈ W.transitions), gap t → t.prefixValues = 0 →
      ∀ a ∈ (P.truncation t ht).terms, 0 < a → 4 * η ≤ a := by
    intro t ht hgap hzero a ha pos
    obtain ⟨child, _⟩ := ((P.truncation t ht).exact_terms a).mp ha
    rw [hzero] at child
    have below := P.truncation_terms t ht a ha
    have budget : max 0 t.budget ≤ gapBudget + S := by
      refine max_le (by linarith) ?_
      rcases hgap with own | low
      · have : |t.budget| ≤ S :=
          Finset.single_le_sum (f := fun t : TransitionRequest m => |t.budget|) (fun _ _ => abs_nonneg _)
            (List.mem_toFinset.mpr own)
        linarith [le_abs_self t.budget]
      · linarith [min_le_left gapBudget 1]
    have := childMargin t.sign t.band a child pos (by linarith)
    linarith [min_le_right ηc ηg]
  let cleanLead := if fromLead then max 0 (earlier lead) else 0
  have clean0 : 0 ≤ cleanLead := by cases fromLead <;> simp [cleanLead]
  have cleanLe : cleanLead ≤ max 0 lead := by
    cases fromLead with
    | false => exact le_max_left _ _
    | true => exact max_le_max le_rfl (le lead)
  have small : NegativeChildrenSmallAfter P request'
      (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O cleanLead := by
    cases fromLead with
    | false => exact NegativeChildrenSmall.after negative 0
    | true => exact negative
  obtain ⟨cleaned, gaps⟩ := cleanedTransitions_and_gapsAfter O cuts cut transitions contains fit wordsW labels
    nextUses coefficients agree atTargets gap gapTransitions gapFit' clean0
    (small.mono fun t sel => sel.elim Or.inl fun g => g.elim Or.inl fun low => Or.inr (low.trans (min_le_left _ _)))
    growth growthReady words uses gapUses' ηPos margin gapMargin sideBound
  have readGaps : (if fromLead then ZeroPrefixGapsOn request' O (fun i z => max 0 (earlier lead) ≤ familyLead A i z)
      else ZeroPrefixGaps request' O) := by
    cases fromLead with
    | true => exact gaps
    | false =>
      obtain ⟨M, p, far, M0, p0, common, estimate⟩ := gaps
      exact ⟨M, p, far, M0, p0, common, fun word hw i sign j z fringe target =>
        estimate word hw i sign j z fringe target (sub_nonneg.mpr target.1)⟩
  have presence := zeroPrefixPresence_of_reply O atTargets labels nextUses
  obtain ⟨jetsInside, limitsInside, decayInside⟩ := inside readGaps
  let fixedLead : Option ℝ := if mode.fixedLead then some lead else none
  have byAccuracy (L : AngularAccuracyLead fixedLead) :
      cleanLead ≤ max 0 (AngularAccuracyLead.value fixedLead L) := by
    cases h : fromLead with
    | false => simp [cleanLead, h]
    | true =>
      cases mode with
      | slow => exact Bool.noConfusion (fixed h)
      | bounded => exact cleanLe
  have jets := zeroPrefixJetBounds_of_insideOn O jetsInside gaps (fun _ _ h => cleanLe.trans h) presence (coefficients true)
  have limits := zeroPrefixJetLimits_of_insideUsingOn O limitsInside gaps (fun L _ _ h => (byAccuracy L).trans h) presence
  have decay := zeroPrefixFreeDecay_of_insideUsingOn O decayInside gaps (fun L _ _ h => (byAccuracy L).trans h) presence
  obtain ⟨p, large, inRooms⟩ := angular
  refine ⟨O, keepsO, ⟨p.side, large, fun i => (O.side_weight i).trans (inRooms i).2.1⟩, taylorO, ordinary,
    anchors, cuts, losses, ?_, cleaned.mono cleanLe⟩
  have bounds := targetAngularPacketBounds_of_partsUsingOn presence jets limits decay gaps (fun _ _ h => cleanLe.trans h)
  have sameLead : (if mode.fixedLead then some lead else none).map (max 0) =
      (if mode.fixedLead then some (max 0 lead) else none) := by
    cases mode <;> rfl
  exact sameLead ▸ bounds

theorem positiveAngularReplies_of_coreMarkWith {mode : TerminalStripMode} {fromLead : Bool} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation)
    (fixed : fromLead = true → mode.fixedLead = true) (core : PositiveAnalyticCoreMarkWith mode fromLead D continuation mark) :
    PositiveAngularRepliesAfterAtUsing mode (mode.through D mark) (ZeroPrefixPruned C) D continuation mark :=
  positiveAngularReplies_of_coreMarkWithStart (earlier := id) (fun _ => le_rfl) forwardKeeps fixed core

theorem positiveAngularReplies_of_coreMarkUsing {mode : TerminalStripMode} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) (core : PositiveAnalyticCoreMarkUsing mode D continuation mark) :
    PositiveAngularRepliesAfterAtUsing mode (mode.through D mark) (ZeroPrefixPruned C) D continuation mark :=
  positiveAngularReplies_of_coreMarkWith forwardKeeps (fun h => by cases h) core


theorem positiveAngularReplies_of_coreMark {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) (core : PositiveAnalyticCoreMark D continuation mark) :
    PositiveAngularRepliesAfterAt (CertifiedThrough D mark) (ZeroPrefixPruned C) D continuation mark := by
  intro forward through rebase positive branches request germ asked
  obtain ⟨J, E, room, lead, opened, contains, lead0, reply⟩ :=
    positiveAngularReplies_of_coreMarkUsing (mode := .slow) forwardKeeps core forward through rebase positive branches
      request germ asked
  refine ⟨J, E, room, opened, contains, fun words keeps uses jet taylor => ?_⟩
  obtain ⟨lower, atBound⟩ := reply words keeps uses jet taylor
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, positiveCeiling, atRequest⟩ := atBound bound
  refine ⟨ceiling, positiveCeiling, fun R before angleFit gaps => ?_⟩
  obtain ⟨cut, angle, gap, η, angle0, gap0, η0, _, terms, serve⟩ := atRequest R before angleFit gaps
  refine ⟨cut, angle, gap, η, angle0, gap0, η0, terms, ?_⟩
  intro demand Q W refines ready working jetBound taylorBound fit closed side angles demands growthUses gapClause
    coefficients agree labels nextUses
  exact ⟨lead, lead0, serve demand Q refines ready working jetBound taylorBound fit closed side angles demands growthUses
    gapClause coefficients agree labels nextUses⟩

/-- The seeds of a configuration are marked by the free logarithms of its members. -/
def CoreConfiguration.Marked {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
    {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ i, (c.seed i).lift = mark (c.A.test i).path.freeLog

/-- The part inside the contours at a mark function from the statement on sequences of marked configurations. -/
def InsideSequencesWithStart (earlier : ℝ → ℝ) (mode : TerminalStripMode) (minimum : Option ℝ)
    (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  mode.through D mark →
      Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
      C.tree.array.IsPositive → ZeroPrefixPruned C →
      ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
        ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
          (room : Set (ComplexSpace n)) (lead : InteriorLead minimum),
        IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∃ lower : ℝ, ∀ bound : ℕ,
          ∃ (ceiling : Fin m → ℝ) (angle : ℝ), (∀ j, 0 < ceiling j) ∧ 0 < angle ∧
          ∀ c : CoreConfiguration D continuation room words, c.bound = bound → c.Marked mark → c.Grown → c.Asked →
            mode.familyWithin c.A → c.Demands E →
            lower ≤ (D.plan c.Q).working.minimumSideWeight →
            (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ ceiling j) →
            (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ angle) →
            (if minimum.isSome then ZeroPrefixGapsOn c.request' c.O
              (fun i z => max 0 (earlier (InteriorLead.value minimum lead)) ≤ familyLead c.A i z)
              else ZeroPrefixGaps c.request' c.O) →
            InsideBoundSequences c.request' c.O (InteriorLead.value minimum lead) ∧ InsideLimitSequences c.request' c.O (InteriorLead.value minimum lead) ∧
              InsideFreeSequences c.request' c.O (InteriorLead.value minimum lead)

theorem insideCoreMark_of_sequencesWithStart {earlier : ℝ → ℝ}
    {mode : TerminalStripMode} {minimum : Option ℝ} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (sequences : InsideSequencesWithStart earlier mode minimum D continuation mark) :
    InsideCoreMarkWithStart earlier mode minimum D continuation mark := by
  intro through rebase positive branches request germ asked
  obtain ⟨J, E, room, lead, roomOpen, roomGerm, serveAsked⟩ :=
    sequences through rebase positive branches request germ asked
  refine ⟨J, E, room, lead, roomOpen, roomGerm, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lower, serveWords⟩ := serveAsked words keeps inside jet taylor
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, angle, ceilingPos, anglePos, serveBound⟩ := serveWords bound
  refine ⟨ceiling, ceilingPos, fun request' before retained joinGaps => ⟨angle, anglePos, ?_⟩⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels demands ι A
    seed covers angular carried within marks cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets
    growthO askedO gaps
  let c : CoreConfiguration D continuation room words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := covers, angular := angular,
      carried := carried, cap := cap, rooms := rooms, taylor := taylor, rateGap := rateGap, O := O,
      keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  obtain ⟨bounds, limits, free⟩ := serveBound c rfl marks growthO askedO within demands side retained angles gaps
  exact ⟨zeroPrefixJetBoundsInside_of_sequences bounds, zeroPrefixJetLimitsInside_of_sequencesUsing mode.fixedLead limits,
    zeroPrefixFreeDecayInside_of_sequencesUsing mode.fixedLead free⟩


theorem insideCoreMark_of_sequencesWith {mode : TerminalStripMode} {minimum : Option ℝ} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (sequences : InsideSequencesWithStart id mode minimum D continuation mark) :
    InsideCoreMarkWith mode minimum D continuation mark :=
  insideCoreMark_of_sequencesWithStart sequences

theorem insideCoreMark_of_sequencesUsing {mode : TerminalStripMode} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (sequences : mode.through D mark →
      Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
      C.tree.array.IsPositive → ZeroPrefixPruned C →
      ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
        ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
          (room : Set (ComplexSpace n)) (lead : ℝ),
        IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∃ lower : ℝ, ∀ bound : ℕ,
          ∃ (ceiling : Fin m → ℝ) (angle : ℝ), (∀ j, 0 < ceiling j) ∧ 0 < angle ∧
          ∀ c : CoreConfiguration D continuation room words, c.bound = bound → c.Marked mark → c.Grown → c.Asked →
            mode.familyWithin c.A → c.Demands E →
            lower ≤ (D.plan c.Q).working.minimumSideWeight →
            (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ ceiling j) →
            (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ angle) →
            ZeroPrefixGaps c.request' c.O →
            InsideBoundSequences c.request' c.O lead ∧ InsideLimitSequences c.request' c.O lead ∧
              InsideFreeSequences c.request' c.O lead) :
    InsideCoreMarkUsing mode D continuation mark :=
  insideCoreMark_of_sequencesWith (minimum := none) sequences


theorem insideCoreMark_of_sequences {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (sequences : CertifiedThrough D mark →
      Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
        D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
      C.tree.array.IsPositive → ZeroPrefixPruned C →
      ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
        ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
          (room : Set (ComplexSpace n)) (lead : ℝ),
        IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∃ lower : ℝ, ∀ bound : ℕ,
          ∃ (ceiling : Fin m → ℝ) (angle : ℝ), (∀ j, 0 < ceiling j) ∧ 0 < angle ∧
          ∀ c : CoreConfiguration D continuation room words, c.bound = bound → c.Marked mark → c.Grown → c.Asked →
            c.Within → c.Demands E →
            lower ≤ (D.plan c.Q).working.minimumSideWeight →
            (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ ceiling j) →
            (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ angle) →
            ZeroPrefixGaps c.request' c.O →
            InsideBoundSequences c.request' c.O lead ∧ InsideLimitSequences c.request' c.O lead ∧
              InsideFreeSequences c.request' c.O lead) :
    InsideCoreMark D continuation mark :=
  insideCoreMark_of_sequencesUsing (mode := .slow) sequences

/-- The angular replies of the text from the deleted children and the part inside the contours at the mark function. -/
theorem positiveAngularReplies_of_partsMark {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) (negative : NegativeCoreAsked D continuation)
    (inside : InsideCoreMark D continuation mark) : PositiveAngularReplies D continuation mark :=
  positiveAngularReplies_of_afterAt
    (positiveAngularReplies_of_coreMark forwardKeeps (positiveAnalyticCoreMark_of_parts negative inside))

/-- Positive angular bounds and cleaned transitions on a selected family with bounded forward jets.
The inputs keep Taylor control and the fixed-window moduli at the original anchors.
Source: `04-calculus.tex:46–77,197–205,494–605`. -/
theorem positiveAngularReplies_of_boundedPartsMark {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (forwardKeeps : ForwardContinuation D continuation) (negative : NegativeCoreAsked D continuation)
    (inside : InsideCoreMarkUsing .bounded D continuation mark) :
    PositiveAngularRepliesAfterAtUsing .bounded (CertifiedBoundedThrough D mark) (ZeroPrefixPruned C)
      D continuation mark :=
  positiveAngularReplies_of_coreMarkUsing forwardKeeps (positiveAnalyticCoreMark_of_partsUsing negative inside)

#print axioms positiveAngularReplies_of_boundedPartsMark
#print axioms PositiveAnalyticCoreMark
#print axioms InsideCoreMark
#print axioms positiveAnalyticCoreMark_of_parts
#print axioms exists_terminalChildren_room
#print axioms positiveAngularReplies_of_coreMark
#print axioms insideCoreMark_of_sequences
#print axioms positiveAngularReplies_of_partsMark

end Hilbert16.CleanRoom
