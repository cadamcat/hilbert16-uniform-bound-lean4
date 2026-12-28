import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.CertifiedFamilyStartGrowth
import Hilbert16.EliminationCenterPackages.Pending.PolynomialCertifiedStartRestrictions.Image
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
/-! # Later angular starts for certified polynomial families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply

/-- Certified polynomial families retain prescribed later starts on their
actual availability, with the original lifts and literal threshold.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313.

Restrict the original polynomial family with packet_start_restriction_proof
to preserve its threshold and evaluation agreement. Restrict its certified
base family using source and states, and rebuild the polynomial histories
with the resulting member growth at the prepared request. Transport the
certificate through the retained history image and threshold expressions. -/
theorem polynomialData_certifiedFamilyStartRestrictions
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (maps : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (source : CertifiedFamilyStartRestrictions D.uniform_forward_anchors)
    (states : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound) :
    CertifiedFamilyStartRestrictions
      (polyOrdinaryPacketData A maps p D reads).uniform_forward_anchors := by
  intro R S start anchor certified hs ha hback
  obtain ⟨⟨Y, B, image, certB⟩, growth⟩ := certified
  have hsB : ∀ i, (B.family.test i).geometry.commonStart ≤ start i := by
    intro i
    have h := hs i
    rw [PolynomialCertifiedStartRestrictions.image_test A maps p D reads S B image i,
      (B.family.test i).weaken_commonStart_of_backstep _
        (PolynomialCertifiedStartRestrictions.image_backstep A maps p D reads S B image)] at h
    exact h
  have haB : ∀ i, (B.family.test i).workingAnchor ≤ anchor i := by
    intro i
    have h := ha i
    rw [PolynomialCertifiedStartRestrictions.image_test A maps p D reads S B image i] at h
    exact h
  have hbackB : ∀ i, start i = anchor i - Y.backstep := by
    intro i
    rw [← PolynomialCertifiedStartRestrictions.image_backstep A maps p D reads S B image]
    exact hback i
  obtain ⟨B', certB', cuts, lifts, threshold⟩ :=
    source Y B start anchor certB hsB haB hbackB
  obtain ⟨Q⟩ := packet_start_restriction_proof (polyOrdinaryTerminalCore A p) R ℕ
    S.family S.evaluation S.bounds start anchor hs ha (fun i => by linarith [hback i])
  have tests (i : ℕ) :
      (B'.family.test i).weaken
        (PolynomialCertifiedStartRestrictions.image_refines A maps p D reads S B image i) =
      Q.controlled.family.test i := by
    apply Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport.restriction_unique
      (T := S.family.test i)
    · rw [PolynomialCertifiedStartRestrictions.image_test A maps p D reads S B image i]
      exact Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport.restriction_weaken
        (cuts i) _ (PolynomialCertifiedStartRestrictions.image_backstep A maps p D reads S B image)
    · exact Q.controlled.tests i
  let history := PolynomialCertifiedStartRestrictions.cutHistory A maps p D reads S B image states B'
  have history_tests (i : ℕ) :
      HEq (((SourceDemand.polyCapturedAvailability A maps p D reads).state
        (history i)).family.test ()) (Q.controlled.family.test i) :=
    (PolynomialCertifiedStartRestrictions.cutHistory_test A maps p D reads S B image states B' i).trans
      (heq_of_eq (tests i))
  have history_lifts (i : ℕ) :
      (((SourceDemand.polyCapturedAvailability A maps p D reads).state
        (history i)).evaluation ()).lift = (Q.evaluation i).lift := by
    let M := polyOrdinaryFullMap (polySourceTuple A maps) p
    refine (M.evaluateOverlay_lift (history i).prep_refines
      ((D.availability.state (history i).baseHistory).evaluation ())).trans ?_
    change ((D.availability.state (B'.history i)).evaluation ()).lift = _
    rw [B'.lifts i, lifts i]
    have hstate := M.evaluateOverlay_lift (S.history i).prep_refines
      ((D.availability.state (S.history i).baseHistory).evaluation ())
    have h : ((D.availability.state (S.history i).baseHistory).evaluation ()).lift =
        (S.evaluation i).lift := hstate.symm.trans (S.lifts i)
    rw [image.1 i, B.lifts i] at h
    exact h.trans (Q.agreement i).lifts.symm
  let S' := Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport.restrictedFamily
    S Q hs ha hback history
    (PolynomialCertifiedStartRestrictions.cutHistory_request A maps p D reads S B image states B')
    history_tests history_lifts
  refine ⟨S', ?_, Q.controlled.tests, fun i => (Q.agreement i).lifts, Q.controlled.threshold⟩
  constructor
  · refine ⟨Y, B', ⟨fun _ => rfl, ?_, ?_⟩, certB'⟩
    · intro e he
      have heB : e ∈ B.family.threshold.comparisons := by
        rw [← threshold]
        exact he
      obtain ⟨t, ht, het⟩ := image.2.1 e heB
      refine ⟨t, ?_, het⟩
      change t ∈ Q.controlled.family.threshold.comparisons
      rw [Q.controlled.threshold]
      exact ht
    · intro e he
      have heS : e ∈ S.family.threshold.comparisons := by
        change e ∈ Q.controlled.family.threshold.comparisons at he
        rw [Q.controlled.threshold] at he
        exact he
      obtain ⟨t, ht, het⟩ := image.2.2 e heS
      exact ⟨t, by rw [threshold]; exact ht, het⟩
  · intro L hL
    exact Q.growth L _ (growth L hL)

end Hilbert16.EliminationCenterPackages
