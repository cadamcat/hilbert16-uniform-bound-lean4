import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedForwardFamilies
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedRebase
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.Retest.FormalArray
/-! # Source restrictions on a product room

Restricting the real room copies the original histories, tests and complex
evaluations. Certified cuts keep the literal output threshold, and certified
rebases keep the angular domains of the same indexed source members.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

open private ProductRoom.restricted_source_request_eq ProductRoom.restricted_source_test_eq
  from Hilbert16.OrdinaryPacketPackages.Pending.RestrictedForwardFamilies
open private ProductRoom.rebaseSelected ProductRoom.rebaseSelected_certificate
  ProductRoom.rebaseSelected_growthAt
  from Hilbert16.OrdinaryPacketPackages.Pending.RestrictedRebase

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

namespace ProductRoom
variable (D : ProductRoom C)
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
  {V : PacketAvailability C plan}

private theorem restrictedSourceLiftEq {rate : ℝ} {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily (D.restrictedAvailability plan V) rate R}
    {A : SelectedHistoryFamily V rate R}
    (himage : SelectedHistoryFamily.ImageAlong
      (V := V) (V' := D.restrictedAvailability plan V) id A S) (i : ℕ) :
    (S.evaluation i).lift = (A.evaluation i).lift := by
  calc
    (S.evaluation i).lift =
        (((D.restrictedAvailability plan V).state (S.history i)).evaluation ()).lift :=
      (S.lifts i).symm
    _ = ((V.state (A.history i)).evaluation ()).lift := by
      have hh : S.history i = A.history i := himage.1 i
      rw [hh]
      rfl
    _ = (A.evaluation i).lift := A.lifts i

/-- Prescribed later cuts retain the same source, lifts and literal
threshold in the restricted production.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem restrictedForward_startRestrictions (U : UniformForwardAnchorProduction C plan V)
    (W : PacketRegimeWitness D.core) (cuts : CertifiedFamilyStartRestrictions U) :
    CertifiedFamilyStartRestrictions (D.restrictedForward plan U W) := by
  intro R S s anchor hcert hs ha hslack
  rcases hcert with ⟨⟨B, A, himage, hAcert⟩, hgrowth⟩
  have hBR : B = R := ProductRoom.restricted_source_request_eq (D := D) (plan := plan) himage
  subst B
  have htests := fun i => ProductRoom.restricted_source_test_eq (D := D) (plan := plan) himage rfl i
  have hlifts := restrictedSourceLiftEq D plan himage
  obtain ⟨A', hA'cert, hcuts, hcutLifts, hthreshold⟩ := cuts R A s anchor hAcert
    (fun i => by rw [← htests i]; exact hs i)
    (fun i => by rw [← htests i]; exact ha i) hslack
  obtain ⟨Q⟩ := packet_start_restriction_proof D.core R ℕ
    S.family S.evaluation S.bounds s anchor hs ha (fun i => by linarith [hslack i])
  have hcutTests (i : ℕ) : A'.family.test i = Q.controlled.family.test i := by
    apply CoordinateStartRestrictionTransport.restriction_unique (T := S.family.test i)
    · rw [htests i]
      exact hcuts i
    · exact Q.controlled.tests i
  let history := A'.history
  have hhistoryTests (i : ℕ) :
      HEq (((D.restrictedAvailability plan V).state (history i)).family.test ())
        (Q.controlled.family.test i) :=
    (A'.tests i).trans (heq_of_eq (hcutTests i))
  have hhistoryLifts (i : ℕ) :
      (((D.restrictedAvailability plan V).state (history i)).evaluation ()).lift =
        (Q.evaluation i).lift :=
    (A'.lifts i).trans ((hcutLifts i).trans ((hlifts i).symm.trans (Q.agreement i).lifts.symm))
  let S' := CoordinateStartRestrictionTransport.restrictedFamily S Q hs ha hslack
    history A'.request hhistoryTests hhistoryLifts
  refine ⟨S', ?_, Q.controlled.tests, fun i => (Q.agreement i).lifts,
    Q.controlled.threshold⟩
  constructor
  · refine ⟨R, A', ⟨fun _ => rfl, ?_, ?_⟩, hA'cert⟩
    · intro ex hex
      have hA : ex ∈ A.family.threshold.comparisons := by rw [← hthreshold]; exact hex
      obtain ⟨t, ht, het⟩ := himage.2.1 ex hA
      refine ⟨t, ?_, het⟩
      change t ∈ Q.controlled.family.threshold.comparisons
      rw [Q.controlled.threshold]
      exact ht
    · intro ex hex
      have hS : ex ∈ S.family.threshold.comparisons := by
        change ex ∈ Q.controlled.family.threshold.comparisons at hex
        rwa [Q.controlled.threshold] at hex
      obtain ⟨t, ht, het⟩ := himage.2.2 ex hS
      exact ⟨t, by rw [hthreshold]; exact ht, het⟩
  · intro R' hR'
    exact Q.growth R' _ (hgrowth R' hR')

/-- The same selected source supplies a domain-preserving rebase in the
restricted production, under the original range and room-fit premises.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem restrictedForward_rebaseDomains (U : UniformForwardAnchorProduction C plan V)
    (W : PacketRegimeWitness D.core) (domains : CertifiedFamilyRebaseDomains U) :
    CertifiedFamilyRebaseDomains (D.restrictedForward plan U W) := by
  intro R S hcert R' hLater held hsmall hFit background
  rcases hcert.1 with ⟨B, A, himage, hAcert⟩
  have hBR : B = R := ProductRoom.restricted_source_request_eq (D := D) (plan := plan) himage
  subst B
  have htests := fun i => ProductRoom.restricted_source_test_eq (D := D) (plan := plan) himage rfl i
  have hlifts := restrictedSourceLiftEq D plan himage
  have hFitC : OrdinaryRoomFits C (R.withRoom R'.ordinary) R' := by
    refine ⟨?_, hFit.2⟩
    intro sign α hterm hnew
    exact hFit.1 sign α hterm (by simpa [PacketRequest.NewLabel, ProductRoom.core] using hnew)
  have hBackC : BackgroundRoomFits C (R.withRoom R'.ordinary) R' :=
    fun l sign α last added => background l sign α last added
  obtain ⟨R'', href, hlater, hfit, hjoins, hcollar, shift₀, hshift₀, hback, hcontinue⟩ :=
    domains R A hAcert R' hLater held
      (fun i sign j z hz => by rw [← htests i] at hz ⊢; exact hsmall i sign j z hz) hFitC hBackC
  refine ⟨R'', href, hlater, hfit, hjoins, hcollar, shift₀, hshift₀, hback, ?_⟩
  intro shift hshift
  obtain ⟨A', hexact, hfloor, hsuccessor, hexpressions, hclock, hphase, hcert',
    hgrowth, hdomains⟩ := hcontinue shift hshift
  refine ⟨ProductRoom.rebaseSelected D plan V A', ?_, hfloor, ?_, ?_, hclock, hphase,
    ProductRoom.rebaseSelected_certificate D plan V U A' hcert',
    ProductRoom.rebaseSelected_growthAt D plan V A' hgrowth, ?_⟩
  · intro i
    obtain ⟨bounds, hb⟩ := hexact i
    refine ⟨D.toDifferentiatedBounds bounds, ?_⟩
    change D.toState (V.state (A'.history i)) = _
    rw [hb]
    rfl
  · intro i
    obtain ⟨hpath, hanchor, hlift, hjoin⟩ := hsuccessor i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [htests i]
      exact hpath
    · rw [htests i]
      exact hanchor
    · rw [hlifts i]
      exact hlift
    · rw [htests i]
      exact hjoin
  · intro ex hex
    obtain ⟨base, hbase, heq⟩ := himage.2.2 ex hex
    obtain ⟨out, hout, heq'⟩ := hexpressions base hbase
    exact ⟨out, hout, heq.trans heq'⟩
  · intro i sign j
    rw [htests i]
    exact hdomains i sign j

/-- Both source laws hold for the production installed in the literal
restricted datum. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–122. -/
theorem restrictedData_sourceRetention (P : PacketData C) (W : PacketRegimeWitness D.core)
    (cuts : CertifiedFamilyStartRestrictions P.uniform_forward_anchors)
    (domains : CertifiedFamilyRebaseDomains P.uniform_forward_anchors) :
    CertifiedFamilyStartRestrictions (D.restrictedData P W).uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains (D.restrictedData P W).uniform_forward_anchors :=
  ⟨restrictedForward_startRestrictions D P.plan P.uniform_forward_anchors W cuts,
    restrictedForward_rebaseDomains D P.plan P.uniform_forward_anchors W domains⟩

end ProductRoom
end Hilbert16.OrdinaryPacketPackages
