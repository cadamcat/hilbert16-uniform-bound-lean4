import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePull
import Hilbert16.CleanRoom.Realization
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineForwardFamilies
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceRetention
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Family
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
/-! # Prescribed starts under a change of the independent ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Affine

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem restrictionPull (c : Space n) (L : Space n ≃L[ℝ] Space n)
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s anchor : ℝ}
    (h : PacketTestStartRestriction T U s anchor) :
    PacketTestStartRestriction (pullPacketTest b c L T) (pullPacketTest b c L U) s anchor where
  path := h.path
  ordinary := congrArg (affineOrdinaryTest b c L) h.ordinary
  anchor := h.anchor
  input := by
    funext z
    apply complexAffinePacketInput_injective b c L
    rw [pullPacketTest_input, pullPacketTest_input]
    exact congrFun h.input z
  start := h.start
  determination := h.determination
  sideDefining := h.sideDefining
  sideWeight := h.sideWeight
  sidePower := h.sidePower
  epsilon := h.epsilon
  constant := h.constant
  error := h.error
  jetOrder := h.jetOrder
  polylogPower := h.polylogPower
  bufferPower := h.bufferPower
  rooms := h.rooms
  domains := h.domains
  collars := h.collars
  fringes := h.fringes

variable (P : RealPacketField Tag F n b) (law : ComplexDatumLaw P.core)
  (c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- Use the selected histories of the calculated operand. The
request and the prescribed start are pulled back together.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,95–127`. -/
def datum : PacketData (affineCore b c L P.core) :=
  pullData b c L (prepare P law)

theorem datum_starts (X : AffineDatumSource Tag F n b)
    (cuts : CertifiedFamilyStartRestrictions X.data.uniform_forward_anchors) :
    CertifiedFamilyStartRestrictions (pullDatum b c L X).uniform_forward_anchors := by
  let V := pullDatumAvailability b c L X X.data.availability
  change CertifiedFamilyStartRestrictions (pullDatumUniformForward b c L X)
  intro R S s anchor cert hs ha hslack
  rcases cert with ⟨⟨B, A, himage, hAcert⟩, hgrowth⟩
  have hh : ∀ i, S.history i = A.history i := fun i => by
    simpa only [pullDatumAvailability, id_eq] using himage.1 i
  have hreq : pullRequest b c L B = R := by
    calc
      pullRequest b c L B =
          pullRequest b c L ((X.data.availability.state (A.history 0)).request) :=
        congrArg (pullRequest b c L) (A.request 0).symm
      _ = (V.state (S.history 0)).request := by
        rw [hh 0]
        rfl
      _ = R := S.request 0
  subst R
  have htests (i : ℕ) : pullPacketTest b c L (A.family.test i) = S.family.test i := by
    have h0 := heq_pullPacketTest b c L (A.request i) (A.tests i)
    have h1 := S.tests i
    rw [hh i] at h1
    change HEq (pullPacketTest b c L
      ((X.data.availability.state (A.history i)).family.test ())) (S.family.test i) at h1
    exact eq_of_heq (h0.symm.trans h1)
  have hlift (i : ℕ) : (S.evaluation i).lift = (A.evaluation i).lift := by
    have h := S.lifts i
    rw [hh i] at h
    change ((X.data.availability.state (A.history i)).evaluation ()).lift =
      (S.evaluation i).lift at h
    exact h.symm.trans (A.lifts i)
  have hsA : ∀ i, (A.family.test i).geometry.commonStart ≤ s i := by
    intro i
    have h := hs i
    rw [← htests i] at h
    exact h
  have haA : ∀ i, (A.family.test i).workingAnchor ≤ anchor i := by
    intro i
    have h := ha i
    rw [← htests i] at h
    exact h
  obtain ⟨A', certA', cutA', liftA', thresholdA'⟩ :=
    cuts B A s anchor hAcert hsA haA hslack
  obtain ⟨Q⟩ := packet_start_restriction_proof (affineCore b c L X.core) _ ℕ
    S.family S.evaluation S.bounds s anchor hs ha (fun i => by linarith [hslack i])
  have hcutTests (i : ℕ) :
      pullPacketTest b c L (A'.family.test i) = Q.controlled.family.test i := by
    apply CoordinateStartRestrictionTransport.restriction_unique (T := S.family.test i)
    · rw [← htests i]
      exact restrictionPull c L (cutA' i)
    · exact Q.controlled.tests i
  have hhistoryRequest (i : ℕ) :
      (V.state (A'.history i)).request =
        pullRequest b c L B := by
    exact congrArg (pullRequest b c L) (A'.request i)
  have hhistoryTests (i : ℕ) :
      HEq ((V.state (A'.history i)).family.test ())
        (Q.controlled.family.test i) :=
    (heq_pullPacketTest b c L (A'.request i) (A'.tests i)).trans (heq_of_eq (hcutTests i))
  have hhistoryLifts (i : ℕ) :
      ((V.state (A'.history i)).evaluation ()).lift =
        (Q.evaluation i).lift := by
    change ((X.data.availability.state (A'.history i)).evaluation ()).lift = _
    exact (A'.lifts i).trans ((liftA' i).trans ((hlift i).symm.trans (Q.agreement i).lifts.symm))
  let S' := CoordinateStartRestrictionTransport.restrictedFamily S Q hs ha hslack A'.history
    hhistoryRequest hhistoryTests hhistoryLifts
  refine ⟨S', ?_, Q.controlled.tests, fun i => (Q.agreement i).lifts, Q.controlled.threshold⟩
  constructor
  · refine ⟨B, A', ?_, certA'⟩
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro e he
      have heA : e ∈ A.family.threshold.comparisons := by
        rw [← thresholdA']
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
      rw [thresholdA']
      exact ht
  · intro D hD
    exact Q.growth D _ (hgrowth D hD)

theorem starts : CertifiedFamilyStartRestrictions (datum P law c L).uniform_forward_anchors :=
  datum_starts c L (AffineDatumSource.ofReal (prepare P law)) law.choose_spec.2.1

/-- Every old growth request on a pulled history is read at the
push of that request. The push of the pulled request is covered
by the original state, also on the original ordinary domains.
Source: `03-separation.tex:93–103,1211–1287`, `04-calculus.tex:288–304`. -/
theorem datum_growth (X : AffineDatumSource Tag F n b)
    (growth : AvailabilityLabelGrowth X.data.availability X.data.uniform_forward_anchors.growthBound) :
    AvailabilityLabelGrowth (pullDatum b c L X).availability
      (pullDatum b c L X).uniform_forward_anchors.growthBound := by
  intro history R h
  let S := X.data.availability.state history
  have cut : R.Refines (pullRequest b c L S.request) := h
  exact pullLabelGrowth b c L (growth history (pushRequest b c L R)
    ((pushRequest_refines cut).trans (push_pull_refines S.request)))

theorem growth : AvailabilityLabelGrowth (datum P law c L).availability
    (datum P law c L).uniform_forward_anchors.growthBound :=
  datum_growth c L (AffineDatumSource.ofReal (prepare P law)) law.choose_spec.2.2.2

#print axioms datum
#print axioms starts
#print axioms growth

end Hilbert16.CleanRoom.Calculation.Affine
