import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutFamilyOrigin
import Hilbert16.FramePolynomial.CutPayloadCertifiedAt
import Hilbert16.FramePolynomial.CutRequestOriginAt
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.CutRequestOriginAtGeometry
import Hilbert16.FramePolynomial.Pending.CutRequestOriginAtImage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Test laws of framed polynomial anchor families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply
open Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

variable {C : PacketCore Tag F n b} (D : PacketData C)
  (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
    (D.availability.state h).request = (D.plan R₀).working)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists m n b)

local notation "Q" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "g" => framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
local notation "copyFamily" => framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
  A index hindex p Z Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

local notation "Data" => framePolyCutPayloadData D hstates Src prepare refines W L prepareWords A index hindex p Z

/-- Restrict the original common source family to the prescribed starts
and anchors, then evaluate the same framed polynomial on that family.
The new exact histories and common bound come from this one cut image.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,245–313. -/
theorem framePolyCutPayload_startRestrictions
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (starts : CertifiedFamilyStartRestrictions D.uniform_forward_anchors) :
    CertifiedFamilyStartRestrictions (Data fit).uniform_forward_anchors := by
  intro R P start anchor certified startLater anchorLater backstep
  obtain ⟨T, rawCertified, copy⟩ := certified
  obtain ⟨K, O, S, sourceCertified, origin, _⟩ := rawCertified
  have origin' := origin
  obtain ⟨prepared, _, _, _, _, request, joins, _, _, _, selected, _, _⟩ := origin'
  subst request
  have zeros : ListsFixedZeros C K := (selected 0).1 ▸ (T.history 0).zeros
  obtain ⟨refined, originalFamily, originalLifts, _⟩ :=
    framePolyCutRequestOriginAt_geometry D hstates Src prepare refines W L prepareWords
      A index hindex p K O S T origin
  subst copy
  have copied : (copyFamily T).family = T.family :=
    ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T
  have sourceStart (i : ℕ) : (S.family.test i).geometry.commonStart ≤ start i := by
    have h : ((copyFamily T).family.test i).geometry.commonStart ≤ start i := startLater i
    rw [copied, originalFamily] at h
    change ((S.family.test i).weaken
      (PacketRequest.frameOverlay_refines_right refined)).geometry.commonStart ≤ start i at h
    rwa [(S.family.test i).weaken_commonStart_of_backstep
      (PacketRequest.frameOverlay_refines_right refined) rfl] at h
  have sourceAnchor (i : ℕ) : (S.family.test i).workingAnchor ≤ anchor i := by
    have h : ((copyFamily T).family.test i).workingAnchor ≤ anchor i := anchorLater i
    rw [copied, originalFamily] at h
    exact h
  obtain ⟨S', sourceCertified', cuts, lifts, threshold⟩ :=
    starts O S start anchor sourceCertified sourceStart sourceAnchor backstep
  obtain ⟨T', origin', _, _, _, _, certify⟩ :=
    framePolyCutRequestOriginAtImage_exists D hstates Src prepare refines W L prepareWords A index hindex p
      K O S' zeros prepared joins
  obtain ⟨_, reachedFamily, reachedLifts, _⟩ :=
    framePolyCutRequestOriginAt_geometry D hstates Src prepare refines W L prepareWords
      A index hindex p K O S' T' origin'
  have copied' : (copyFamily T').family = T'.family :=
    ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T'
  refine ⟨copyFamily T', ⟨T', certify sourceCertified', rfl⟩, ?_, ?_, ?_⟩
  · intro i
    change PacketTestStartRestriction ((copyFamily T).family.test i) ((copyFamily T').family.test i)
      (start i) (anchor i)
    rw [copied, copied', originalFamily, reachedFamily]
    exact restriction_weaken (cuts i) (PacketRequest.frameOverlay_refines_right refined) rfl
  · intro i
    change ((copyFamily T').evaluation i).lift = ((copyFamily T).evaluation i).lift
    exact (ItemGuard.familyTwice_lift (framePolyCore A p) (framePolyInitialSourceDomains A p)
        (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T' i).trans
      (((reachedLifts i).trans ((lifts i).trans (originalLifts i).symm)).trans
        (ItemGuard.familyTwice_lift (framePolyCore A p) (framePolyInitialSourceDomains A p)
          (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T i).symm)
  · change (copyFamily T').family.threshold = (copyFamily T).family.threshold
    rw [copied, copied', reachedFamily, originalFamily]
    exact threshold

/-- The same rebase used by the native polynomial producer retains the
nested angular rooms of its source. Source: 03-separation.tex:91–112,
1211–1287; 04-calculus.tex:46–77,245–313. -/
theorem framePolyCutPayload_rebaseDomains_onData
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (source : CertifiedFamilyRebaseDomains D.uniform_forward_anchors) :
    CertifiedFamilyRebaseDomains (Data fit).uniform_forward_anchors :=
  (rebaseWithRoomInclusions_true_iff (Data fit).uniform_forward_anchors).mp
    (framePolyCutPayload_rebaseDomains D hstates Src prepare refines W L prepareWords
      A index hindex p Z fit source)

/-- Growth at the native payload request constant is inherited through the
stored original library histories. Source: 03-separation.tex:91–112;
04-calculus.tex:288–313. -/
theorem framePolyCutPayload_labelGrowth
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound) :
    AvailabilityLabelGrowth (Data fit).availability
      (Data fit).uniform_forward_anchors.growthBound :=
  framePolyPayloadRequestAvailability_growth D hstates Src prepare refines W L
    A index hindex p Z Q g joint.2.1 joint.2.2.1
    (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
      L.contextGrowthBound prepareWords)
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (frameJointRequest_cutSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

#print axioms framePolyCutPayload_startRestrictions
#print axioms framePolyCutPayload_rebaseDomains_onData
#print axioms framePolyCutPayload_labelGrowth

end Hilbert16.FramePolynomial
