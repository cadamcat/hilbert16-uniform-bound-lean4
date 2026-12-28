import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Data
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Image
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
import Hilbert16.PacketCalculus.Pending.OverlayTransportAnchors
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Restrict the output family by packet_start_restriction_proof, retaining its threshold,
   bounds, lifts and growth. Extract the certified base family and apply hcut with the
   same starts and anchors. Rebuild overlay histories at one original overlay request;
   prove their tests agree with the output cut using the full restriction identities.
   The new certificate uses that same base cut and the retained output growth.
   Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–158. -/
/-- Prescribed admissible start cuts pass to the coordinate production.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–158. -/
theorem coordinateTransportProduction_startRestrictions
    (P : RealPacketField Tag F n b) (j : Fin n)
    (hcut : CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors) :
    CertifiedFamilyStartRestrictions (coordinateTransportProduction P j) := by
  intro R S s anchor hcert hs ha hslack
  rcases hcert with ⟨⟨B, A, himage, hAcert⟩, hgrowth⟩
  have hsA : ∀ i, (A.family.test i).geometry.commonStart ≤ s i := by
    intro i
    have h := hs i
    rw [CoordinateStartRestrictionTransport.image_test P j S A himage i] at h
    exact ((A.family.test i).commonStart_le_weakenCut (CoordinateStartRestrictionTransport.image_refines P j S A himage i)).trans h
  have haA : ∀ i, (A.family.test i).workingAnchor ≤ anchor i := by
    intro i
    have h := ha i
    rw [CoordinateStartRestrictionTransport.image_test P j S A himage i] at h
    exact h
  have hslackA : ∀ i, s i = anchor i - B.backstep := by
    intro i
    rw [← CoordinateStartRestrictionTransport.image_backstep P j S A himage]
    exact hslack i
  obtain ⟨A', hA'cert, hcuts, hlifts, hthreshold⟩ := hcut B A s anchor hAcert hsA haA hslackA
  obtain ⟨Q⟩ := packet_start_restriction_proof (coordinateCore P j) R ℕ
    S.family S.evaluation S.bounds s anchor hs ha (fun i => by linarith [hslack i])
  have htests (i : ℕ) :
      (A'.family.test i).weaken
          (CoordinateStartRestrictionTransport.image_refines P j S A himage i) =
        Q.controlled.family.test i := by
    apply CoordinateStartRestrictionTransport.restriction_unique
      (T := S.family.test i)
    · rw [CoordinateStartRestrictionTransport.image_test P j S A himage i]
      exact CoordinateStartRestrictionTransport.restriction_weaken (hcuts i) _
        (CoordinateStartRestrictionTransport.image_backstep P j S A himage)
    · exact Q.controlled.tests i
  let history := CoordinateStartRestrictionTransport.cutHistory P j S A himage A'
  have hhistory_tests (i : ℕ) :
      HEq (((coordinateAvailability P j).state (history i)).family.test ())
        (Q.controlled.family.test i) :=
    (CoordinateStartRestrictionTransport.cutHistory_test P j S A himage A' i).trans
      (heq_of_eq (htests i))
  have hhistory_lifts (i : ℕ) :
      (((coordinateAvailability P j).state (history i)).evaluation ()).lift =
        (Q.evaluation i).lift := by
    change ((coordinateMap P j).evaluateOverlay (history i).prep_refines
      ((P.data.availability.state (A'.history i)).evaluation ())).lift = _
    refine ((coordinateMap P j).evaluateOverlay_lift (history i).prep_refines
      ((P.data.availability.state (A'.history i)).evaluation ())).trans ?_
    rw [A'.lifts i, hlifts i]
    have hstate := (coordinateMap P j).evaluateOverlay_lift (S.history i).prep_refines
      ((P.data.availability.state (S.history i).baseHistory).evaluation ())
    have h : ((P.data.availability.state (S.history i).baseHistory).evaluation ()).lift =
        (S.evaluation i).lift := hstate.symm.trans (S.lifts i)
    rw [himage.1 i, A.lifts i] at h
    exact h.trans (Q.agreement i).lifts.symm
  let S' := CoordinateStartRestrictionTransport.restrictedFamily S Q hs ha hslack history
    (CoordinateStartRestrictionTransport.cutHistory_request P j S A himage A')
    hhistory_tests hhistory_lifts
  refine ⟨S', ?_, Q.controlled.tests, fun i => (Q.agreement i).lifts,
    Q.controlled.threshold⟩
  constructor
  · refine ⟨B, A', ?_, hA'cert⟩
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro e he
      have heA : e ∈ A.family.threshold.comparisons := by
        rw [← hthreshold]
        exact he
      obtain ⟨t, ht, het⟩ := himage.2.1 e heA
      refine ⟨t, ?_, het⟩
      change t ∈ Q.controlled.family.threshold.comparisons
      rw [Q.controlled.threshold]
      exact ht
    · intro e he
      have heS : e ∈ S.family.threshold.comparisons := by
        change e ∈ Q.controlled.family.threshold.comparisons at he
        rw [Q.controlled.threshold] at he
        exact he
      obtain ⟨t, ht, het⟩ := himage.2.2 e heS
      refine ⟨t, ?_, het⟩
      rw [hthreshold]
      exact ht
  · intro L hL
    exact Q.growth L _ (hgrowth L hL)


end Hilbert16.OrdinaryPacketPackages
