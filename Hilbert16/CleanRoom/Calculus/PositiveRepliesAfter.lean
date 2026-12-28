import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThroughTheta
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Responses with the angular positive estimates, the leads chosen with the family

The replies on one family: every family in the rooms of the continuation which the chart of the datum carries in the
angular rooms, within some controls, whose seeds have as lifts the marks of the free logarithms of its
members, with cap and Taylor control and a threshold read on rates and gaps, has a response with the same ordinary tests which carries the estimates that the
later request asks, with the lead, the bound and the decay chosen with the family and the response
(`RepliesAfter`). The outer choices are those of `PositiveAngularReplies`, with one room before the derivative words.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The replies on one family at a ready input `Q`, for a later request `request'` with its cuts: the estimates which
the later request asks, with the constants chosen with the family and the response, at leads at most `lead`. -/
def RepliesAfter {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (Q request' : PacketRequest m n k b)
    (cut : CleanupTruncations C request') (lead : ℝ) : Prop :=
  ∀ (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
    (∃ K : FamilyControls m, A.WithinControls K) →
    (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
    Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
      (∃ side : ℝ, (D.plan Q).working.minimumSideWeight ≤ side ∧ ∀ i, (O.family.test i).geometry.sideWeight = side) ∧
      Nonempty (OrdinaryTaylorControl O.family (D.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (D.plan Q) O ∧ ResponseSourceLosses O ∧
      TargetAngularPacketBoundsAfter request' lead O ∧ TargetCleanedTransitionsAfter cut lead O

def RepliesAfterUsing (mode : TerminalStripMode) {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (Q request' : PacketRequest m n k b)
    (cut : CleanupTruncations C request') (lead : ℝ) : Prop :=
  ∀ (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
    A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
    mode.familyWithin A →
    (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
    Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
    OrdinaryTaylorControl A (D.plan Q).working.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
    ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
      (∃ side : ℝ, (D.plan Q).working.minimumSideWeight ≤ side ∧ ∀ i, (O.family.test i).geometry.sideWeight = side) ∧
      Nonempty (OrdinaryTaylorControl O.family (D.plan Q).working.taylorOrder) ∧
      (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
      PlannedCuts (D.plan Q) O ∧ ResponseSourceLosses O ∧
      TargetAngularPacketBoundsAfter request' lead O (if mode.fixedLead then some lead else none) ∧ TargetCleanedTransitionsAfter cut lead O

/-- The replies with the constants chosen with the family and one lead chosen with the working request before the
family (`RepliesAfter`), after the outer choices of `PositiveAngularReplies`, for a datum certified in the sense
`certified` and a tree with the zero-prefix condition `zero`. -/
def PositiveAngularRepliesAfterAt (certified zero : Prop) {C : PacketCore Tag F n b} (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ForwardContinuation D continuation → certified →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → zero →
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
            ∃ lead : ℝ, 0 ≤ lead ∧ RepliesAfter D continuation mark Q request' cut lead

/-- The terminal lead is fixed with the analytic core, before the working backstep.
Source: `04-calculus.tex:40–77,735–786`. -/
def PositiveAngularRepliesAfterAtUsing (mode : TerminalStripMode) (certified zero : Prop) {C : PacketCore Tag F n b} (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ForwardContinuation D continuation → certified →
  Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
    D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True →
  C.tree.array.IsPositive → zero →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ),
    IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ),
          0 < angle ∧ 0 < gapBudget ∧ 0 < η ∧ cut = sourceCleanupCut C request' ∧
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
            RepliesAfterUsing mode D continuation mark Q request' cut lead

/-- The replies with the leads chosen with the family, for a datum certified through points with fixed angles of the
bands before. -/
def PositiveAngularRepliesAfter {C : PacketCore Tag F n b} (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  PositiveAngularRepliesAfterAt (CertifiedThroughTheta D) (ZeroPrefixBranches C) D continuation mark

#print axioms RepliesAfter
#print axioms PositiveAngularRepliesAfterAt
#print axioms PositiveAngularRepliesAfter

end Hilbert16.CleanRoom
