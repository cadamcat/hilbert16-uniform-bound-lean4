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
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularUpTo
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveNegativeLast
import Hilbert16.CleanRoom.Calculus.PositiveRetainedWiring
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
/-! # The angular datum law of a positive scalar from the replies of its datum

The angular datum law (`AngularDatumLawWith`) asks of one datum of the scalar the fields of its complex test laws, planned
responses uniform on full forward domains, and the angular estimates for every bound of the orders. With working
requests which refine the requests (`TargetAngularEstimatesUpToRefined`), the estimates follow from the asked estimates
(`targetAngularEstimatesUpToRefined_of_asked`), these from the replies of the datum (`targetAngularEstimatesAsked_of_replies`),
and the replies from the chain of the words (`positiveAngularReplies_of_retained`). So the law with refining working
requests holds for a positive scalar with the zero branches whose datum has those fields, a continuation answering on
forward targets, the certification through points at the marks, the rebase with nested rooms and prepared reply inputs,
given the decay of the deleted children at the bands before the last and the growth exponents of the chain fixed by the
words
(`angularDatumLawWithRefined_of_retained`). The law itself asks, besides, working requests with the backstep of the
request; an angular datum law gives the law with refining working requests (`AngularDatumLawWith.refined`).
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,80–90,110–122,128–134,197–205,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The angular datum law of one datum with working requests which refine the requests: `AngularDatumLawWith` with
`TargetAngularEstimatesUpToRefined` in place of `TargetAngularEstimatesUpTo`. -/
def AngularDatumLawWithRefined (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
    AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound ∧
    FullForwardData D ∧ TargetAngularEstimatesUpToRefined C D continuation mark

/-- The estimates for every bound of the orders give those at refining working requests. -/
theorem TargetAngularEstimatesUpTo.refined {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : TargetAngularEstimatesUpTo C D continuation mark) : TargetAngularEstimatesUpToRefined C D continuation mark := by
  intro request germ T
  obtain ⟨bound, ceiling, positive, answer⟩ := h request germ T
  refine ⟨bound, ceiling, positive, fun request' keeps below small gaps => ?_⟩
  obtain ⟨demand, prepared, cut, working, held⟩ := answer request' keeps below small gaps
  exact ⟨demand, prepared, cut, working.1, working.2.1, working.2.2.2, held⟩

/-- An angular datum law gives the law with refining working requests. -/
theorem AngularDatumLawWith.refined {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : AngularDatumLawWith C D continuation mark) : AngularDatumLawWithRefined C D continuation mark :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.refined⟩

/-- The angular datum law with refining working requests of a positive scalar with the zero branches, from the fields
of its datum, a continuation answering on forward targets, the certification through points at the marks, the rebase
with nested rooms and prepared reply inputs, given the decay of the deleted children before the last band and the growth
exponents of the chain of the words. -/
theorem angularDatumLawWithRefined_of_retained (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (starts : CertifiedFamilyStartRestrictions D.uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains D.uniform_forward_anchors)
    (labelGrowth : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (full : FullForwardData D) (forwardKeeps : ForwardContinuation D continuation)
    (certified : CertifiedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (zero : ZeroPrefixPruned C)
    (prepared : PreparedReplyInputsBelow D continuation)
    (negative : NegativeDecayBelowLast D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (retainedChain hm C D positive) L Lc)
    (growth : ∀ positive, GrowthFixedAfterFirst D continuation (retainedChain hm C D positive)) :
    AngularDatumLawWithRefined C D continuation mark :=
  ⟨starts, rebases, labelGrowth, full, targetAngularEstimatesUpToRefined_of_asked
    (targetAngularEstimatesAsked_of_replies
      (positiveAngularReplies_of_retained hm C D continuation forwardKeeps negative capped growth)
      forwardKeeps certified rebase positive zero prepared)⟩

/-- The answers of the estimates at refining working requests keep at most the backstep of the working request: the
request refines the working request. -/
theorem TargetAngularEstimatesUpToRefined.backstep_le {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : TargetAngularEstimatesUpToRefined C D continuation mark) :
    ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → ∀ T : ℕ,
      ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
        ∀ request' : PacketRequest m n k b, KeepsLabels request request' → request'.OrdersBelow T →
          (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
          GapTransitionsAtJoins request' →
          ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
            ((D.plan prepared).working.jetOrder ≤ bound ∧ (D.plan prepared).working.taylorOrder ≤ bound ∧
              request'.backstep ≤ (D.plan prepared).working.backstep ∧
              ∀ j ∈ request'.retainedJoins,
                request'.maximumJoinEpsilon j / 4 ≤ (D.plan prepared).working.maximumJoinEpsilon j) ∧
              TargetAngularAnswerAll C D continuation mark request' demand prepared cut := by
  intro request germ T
  obtain ⟨bound, ceiling, positive, answer⟩ := h request germ T
  refine ⟨bound, ceiling, positive, fun request' keeps below small gaps => ?_⟩
  obtain ⟨demand, prepared, cut, jet, taylor, quarter, held⟩ := answer request' keeps below small gaps
  exact ⟨demand, prepared, cut, ⟨jet, taylor, held.2.2.1.2.2.2.2.2.2.2.2.2.2.1, quarter⟩, held⟩

/-- The step from working requests below a bound with at least the backstep of the request and a quarter of each of its
retained angles to the working requests of the angular law. -/
def WorkingBelowStep (m n k : ℕ) (b : Space n) : Prop :=
  ∀ (W R : PacketRequest m n k b) (bound : ℕ), W.jetOrder ≤ bound → W.taylorOrder ≤ bound → R.backstep ≤ W.backstep →
    (∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j / 4 ≤ W.maximumJoinEpsilon j) → W.WorkingBelow R bound

/-- The step holds: the working requests of the law have their orders at most the bound, at least the backstep of the
request they answer and at least a quarter of each of its retained angles. -/
theorem workingBelowStep : WorkingBelowStep m n k b :=
  fun _ _ _ jet taylor back quarter => ⟨jet, taylor, back, quarter⟩

/-- With the step, the estimates at refining working requests are the estimates of the law. -/
theorem TargetAngularEstimatesUpToRefined.upTo {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (step : WorkingBelowStep m n k b) (h : TargetAngularEstimatesUpToRefined C D continuation mark) :
    TargetAngularEstimatesUpTo C D continuation mark := by
  intro request germ T
  obtain ⟨bound, ceiling, positive, answer⟩ := h.backstep_le request germ T
  refine ⟨bound, ceiling, positive, fun request' keeps below small gaps => ?_⟩
  obtain ⟨demand, prepared, cut, ⟨jet, taylor, back, quarter⟩, held⟩ := answer request' keeps below small gaps
  exact ⟨demand, prepared, cut, step _ _ _ jet taylor back quarter, held⟩

/-- With the step, the law with refining working requests is the angular datum law. -/
theorem AngularDatumLawWithRefined.lawWith {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (step : WorkingBelowStep m n k b) (h : AngularDatumLawWithRefined C D continuation mark) :
    AngularDatumLawWith C D continuation mark :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, TargetAngularEstimatesUpToRefined.upTo step h.2.2.2.2⟩

/-- The law with refining working requests is the angular datum law. -/
theorem AngularDatumLawWithRefined.law {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : AngularDatumLawWithRefined C D continuation mark) : AngularDatumLawWith C D continuation mark :=
  h.lawWith workingBelowStep

/-- The angular datum law with refining working requests from the fields of the datum and the asked estimates. -/
theorem AngularDatumLawWithRefined.of_asked {C : PacketCore Tag F n b} {D : PacketData C}
    {continuation : RoomComplexPathSupply C D} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (starts : CertifiedFamilyStartRestrictions D.uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains D.uniform_forward_anchors)
    (labelGrowth : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (full : FullForwardData D) (asked : TargetAngularEstimatesAsked C D continuation mark) :
    AngularDatumLawWithRefined C D continuation mark :=
  ⟨starts, rebases, labelGrowth, full, targetAngularEstimatesUpToRefined_of_asked asked⟩

#print axioms AngularDatumLawWithRefined
#print axioms TargetAngularEstimatesUpTo.refined
#print axioms TargetAngularEstimatesUpToRefined.backstep_le
#print axioms AngularDatumLawWithRefined.of_asked
#print axioms AngularDatumLawWith.refined
/-- With one band the angular datum law with refining working requests of a positive scalar with the zero branches
holds from the fields of its datum, a continuation answering on forward targets, the certification through points at
the marks, the rebase with nested rooms and prepared reply inputs. -/
theorem angularDatumLawWithRefined_of_one (hm : 0 < m) (one : m = 1) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (starts : CertifiedFamilyStartRestrictions D.uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains D.uniform_forward_anchors)
    (labelGrowth : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (full : FullForwardData D) (forwardKeeps : ForwardContinuation D continuation)
    (certified : CertifiedThrough D mark)
    (rebase : Hilbert16.FramePolynomial.RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified True)
    (positive : C.tree.array.IsPositive) (zero : ZeroPrefixPruned C)
    (prepared : PreparedReplyInputsBelow D continuation)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (retainedChain hm C D positive) L Lc) :
    AngularDatumLawWithRefined C D continuation mark :=
  AngularDatumLawWithRefined.of_asked starts rebases labelGrowth full
    (targetAngularEstimatesAsked_of_replies
      (positiveAngularReplies_of_retained_one hm one C D continuation forwardKeeps capped)
      forwardKeeps certified rebase positive zero prepared)

#print axioms angularDatumLawWithRefined_of_retained
#print axioms angularDatumLawWithRefined_of_one

end Hilbert16.CleanRoom
