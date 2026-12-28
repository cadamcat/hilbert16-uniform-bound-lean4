import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors.Adapter
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
/-! # Polynomial history images under prescribed start restrictions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.EliminationCenterPackages.PolynomialCertifiedStartRestrictions

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceDemand

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  (A : PacketTuple C s) (maps : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  {R Y : PacketRequest m n k b}
  (S : SelectedHistoryFamily (polyCapturedAvailability A maps p D reads)
    D.uniform_forward_anchors.rateConstant R)
  (B : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
  (image : B.ImageAlong PolyHistory.baseHistory S)

include A maps p D reads S B image

/-- The output request forgets demands of its retained base request.
Source: 04-calculus.tex:245–313. -/
theorem image_refines (q : ℕ) : R.Refines Y := by
  let h := S.history q
  have hb : (D.availability.state h.baseHistory).request = Y := by
    rw [image.1 q]
    exact B.request q
  rw [← S.request q, ← hb]
  exact PacketRequest.overlay_refines_right
    (((polyOrdinaryFullMap (polySourceTuple A maps) p).refines _).trans h.prep_refines)

/-- Overlaying a polynomial demand keeps the base backstep.
Source: 03-separation.tex:91–112; 04-calculus.tex:245–313. -/
theorem image_backstep : R.backstep = Y.backstep := by
  have h := congrArg PacketRequest.backstep (S.request 0)
  change (D.availability.state (S.history 0).baseHistory).request.backstep = R.backstep at h
  rw [image.1 0, B.request 0] at h
  exact h.symm

/-- A selected polynomial test is the weakening of its actual base test.
Source: 04-calculus.tex:245–313. -/
theorem image_test (q : ℕ) :
    S.family.test q = (B.family.test q).weaken (image_refines A maps p D reads S B image q) := by
  let h := S.history q
  have hb : (D.availability.state h.baseHistory).request = Y := by
    rw [image.1 q]
    exact B.request q
  have ht : HEq ((D.availability.state h.baseHistory).family.test ()) (B.family.test q) := by
    rw [image.1 q]
    exact B.tests q
  exact eq_of_heq ((S.tests q).symm.trans (PacketTest.weaken_heq hb (S.request q) ht
    (PacketRequest.overlay_refines_right
      (((polyOrdinaryFullMap (polySourceTuple A maps) p).refines _).trans h.prep_refines))
    (image_refines A maps p D reads S B image q)))

/-- Substitute the restricted base histories without changing any member's
polynomial demand. Availability growth supplies their prepared label bounds.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–313. -/
def cutHistory
    (states : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (B' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
    (q : ℕ) : PolyHistory A maps p D where
  request := (S.history q).request
  zeros := (S.history q).zeros
  baseHistory := B'.history q
  prep_refines := by
    rw [B'.request q, ← B.request q, ← image.1 q]
    exact (S.history q).prep_refines
  joins_eq := by
    rw [B'.request q, ← B.request q, ← image.1 q]
    exact (S.history q).joins_eq
  growth := by
    rw [← PolyForwardFamilies.prepared_growth_bound (A := A) (evalMap := maps)
      (p := p) (D := D) (S.history q).request]
    apply states
    rw [B'.request q, ← B.request q, ← image.1 q]
    exact (S.history q).prep_refines

/-- The substituted history has the original output request.
Source: 04-calculus.tex:288–313. -/
theorem cutHistory_request
    (states : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (B' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
    (q : ℕ) :
    ((polyCapturedAvailability A maps p D reads).state
      (cutHistory A maps p D reads S B image states B' q)).request = R := by
  change (polyDemand A maps p D (S.history q).request).overlay
    (D.availability.state (B'.history q)).request = R
  rw [B'.request q, ← B.request q, ← image.1 q]
  exact S.request q

/-- The substituted history realizes precisely the weakened restricted base test.
Source: 03-separation.tex:106–112; 04-calculus.tex:288–313. -/
theorem cutHistory_test
    (states : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound)
    (B' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
    (q : ℕ) :
    HEq (((polyCapturedAvailability A maps p D reads).state
      (cutHistory A maps p D reads S B image states B' q)).family.test ())
      ((B'.family.test q).weaken (image_refines A maps p D reads S B image q)) := by
  exact PacketTest.weaken_heq (B'.request q)
    (cutHistory_request A maps p D reads S B image states B' q) (B'.tests q)
    (PacketRequest.overlay_refines_right
      (((polyOrdinaryFullMap (polySourceTuple A maps) p).refines _).trans
        (cutHistory A maps p D reads S B image states B' q).prep_refines))
    (image_refines A maps p D reads S B image q)

end Hilbert16.EliminationCenterPackages.PolynomialCertifiedStartRestrictions
