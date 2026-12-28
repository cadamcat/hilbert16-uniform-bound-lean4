import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.BackgroundFitTransport
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.FramePolynomial.CutRebaseHeld
import Hilbert16.FramePolynomial.CutRequestOriginAt
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.LaterSourceRequest
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadSuccessorAt
import Hilbert16.FramePolynomial.Pending.CutRequestOriginAtGeometry
import Hilbert16.FramePolynomial.Pending.CutRequestSuccessorAt
import Hilbert16.FramePolynomial.Pending.FrameOverlayReachedRequest
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.LaterSourceRequestControls
import Hilbert16.FramePolynomial.Pending.LaterSourceRequestFit
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.RetainedTransitions
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Certified rebasing of retained polynomial payload families

Source: 03-separation.tex:91–112,1211–1287,1335–1354;
04-calculus.tex:34–77,95–127,288–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The later output room lies in both prepared source boxes and fits all
new prepared source domains. This is required at each actual working
request, including those reached after a previous rebase.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
def FramePolyPayloadLaterFit {C : PacketCore Tag F n b}
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ) : Prop :=
  let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G G₀ R)
  ∀ (K O R' : PacketRequest m n k b), K.Refines O → (prepare (Q K)).Refines O →
    LaterRequestExtension (K.frameOverlay O) R' →
    OrdinaryRoomFits (framePolyPayloadCore A p Z) ((K.frameOverlay O).withRoom R'.ordinary) R' →
    R'.ordinary.smaller ⊆ (prepare (Q R')).ordinary.smaller ∧
    R'.ordinary.larger ⊆ (prepare (Q R')).ordinary.larger ∧
    OrdinaryRoomFits C (O.withRoom R'.ordinary) (prepare (Q R'))

/-- The rebase with nested rooms, read on the certified families of a production. -/
theorem rebaseWithRoomInclusions_true_iff {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R} {V : PacketAvailability C plan}
    (U : UniformForwardAnchorProduction C plan V) :
    RebaseWithRoomInclusions V U.rateConstant U.growthBound U.certified True ↔
      CertifiedFamilyRebaseDomains U := by
  unfold RebaseWithRoomInclusions CertifiedFamilyRebaseDomains
  simp only [true_implies]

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
local notation "Vraw" => framePolyRequestAvailability D hstates Src prepare refines W L
  A index hindex p Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2
local notation "V" => framePolyPayloadRequestAvailability D hstates Src prepare refines W L
  A index hindex p Z Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2
local notation "copyFamily" => framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
  A index hindex p Z Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

/-- The later context request of a payload rebase: the union of the reached
context, the later output and its prepared source, in the room of the output.
It extends the context and fits its item domains.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
private theorem framePolyCutPayload_laterContext
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    {K O R' : PacketRequest m n k b} (hKO : K.Refines O) (hPO : (prepare (Q K)).Refines O)
    (hext : LaterRequestExtension (K.frameOverlay O) R')
    (hfit : OrdinaryRoomFits (framePolyPayloadCore A p Z)
      ((K.frameOverlay O).withRoom R'.ordinary) R') :
    let B := framePolyBase prepare (Q R') R'
    let J := frameLaterSourceRequest O R' B
    LaterRequestExtension O J ∧ R'.Refines J ∧ J.retainedJoins = R'.retainedJoins ∧
      B.Refines J ∧ OrdinaryRoomFits C (O.withRoom J.ordinary) J := by
  intro B J
  obtain ⟨hsmall, hlarge, hBfit⟩ := hfitSupplier K O R' hKO hPO hext hfit
  have hjoin : B.retainedJoins = R'.retainedJoins := (L.prepare_joinControls (Q R')).1
  have heps : ∀ j ∈ R'.retainedJoins,
      B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j :=
    fun j hj => (L.prepare_joinControls (Q R')).2.1 j hj
  have hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0 :=
    fun r hr hn j hj l hl => (L.prepare_joinControls (Q R')).2.2.1 r hr hn j hj l hl
  obtain ⟨hextJ, hRJ, hJjoins, _, hIff⟩ :=
    frameLaterSourceRequest_controls hKO hext B hjoin heps hnorm
      (framePolyBase_keepsJoinedTransitions (X := Q K)
        (Y := Q R') (prepare := prepare) hext hPO
        (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound
          R' K)
        ((L.prepare_joinControls (Q K)).2.2.2 (Q R')))
  have hRB : R'.Refines B :=
    ((polyTransitionClosure_refines A p R').trans
      ((polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R')).trans (joint.2.1 R'))).trans
      ((refines (Q R')).trans (framePolyBase_refines prepare (Q R') R'))
  exact ⟨hextJ, hRJ, hJjoins, hIff.mpr ⟨hsmall, hlarge⟩,
    frameLaterSourceRequest_fit C O R' B R'.ordinary hRB hBfit⟩

private theorem framePolyCutPayload_rebaseWithRoomInclusions
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    {trackRooms : Prop}
    (sourceRebase : RebaseWithRoomInclusions D.availability D.uniform_forward_anchors.rateConstant
      D.uniform_forward_anchors.growthBound D.uniform_forward_anchors.certified trackRooms) :
    RebaseWithRoomInclusions V D.uniform_forward_anchors.rateConstant g
      (framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Z)
      trackRooms := by
  intro Rout P₀ hcert R' hext held hvals hfit _
  obtain ⟨T₀, hraw, hcopy₀⟩ := hcert
  obtain ⟨K, O, S, hsource, horigin, _⟩ := hraw
  have horigin_copy := horigin
  obtain ⟨hPO, hKO, E₀, hE₀, H, hRout, hjoins, hfam, heval, hbounds,
    hhistory, himage, hstate⟩ := horigin_copy
  subst hRout
  have copied : (copyFamily T₀).family = T₀.family :=
    ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T₀
  have hrange : ∀ q sign (j : Fin m) z,
      z ∈ ((S.family.test q).geometry.room sign j).domain →
        (S.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
    rw [hcopy₀] at hvals
    have hfam_eq : T₀.family = S.family.weaken (PacketRequest.frameOverlay_refines_right hKO) rfl :=
      eq_of_heq hfam
    rw [copied, hfam_eq] at hvals
    intro q sign j z hz
    apply hvals q sign j z
    change z ∈ (((S.family.test q).weaken
      (PacketRequest.frameOverlay_refines_right hKO)).geometry.room sign j).domain
    rwa [(S.family.test q).weaken_room_of_backstep
      (PacketRequest.frameOverlay_refines_right hKO) rfl sign j]
  have zeros : ListsFixedZeros C K := (hhistory 0).1 ▸ (T₀.history 0).zeros
  have laterZeros : ListsFixedZeros C R' := by
    have overlaid : ListsFixedZeros C (K.frameOverlay O) := ⟨zeros.1, zeros.2⟩
    exact overlaid.mono hext.1
  let B := framePolyBase prepare (Q R') R'
  let J := frameLaterSourceRequest O R' B
  obtain ⟨hextJ, hRJ, hJjoins, hBJ, hfitJ⟩ :=
    framePolyCutPayload_laterContext D Src prepare refines W L A index p Z hfitSupplier hKO hPO hext hfit
  have hHeldJ : HeldDemandsKept O J :=
    framePolyCutRebase_held D Src prepare refines W L A index p prepareWords K O R' hKO zeros hjoins held hPO
  have hBackgroundJ : BackgroundRoomFits C (O.withRoom J.ordinary) J :=
    D.uniform_forward_anchors.certified_background_later O S hsource J hextJ hHeldJ hfitJ
  obtain ⟨O₁, hJO₁, hOO₁, hfitO₁, hjoinsO₁, hcollar, minShift, hm, hback, hshift⟩ :=
    sourceRebase O S hsource J hextJ hHeldJ hrange hfitJ hBackgroundJ
  have hP₁ : (prepare (Q R')).Refines O₁ :=
    (framePolyBase_refines prepare (Q R') R').trans (hBJ.trans hJO₁)
  have hjoins₁ : O₁.retainedJoins = R'.retainedJoins := hjoinsO₁.trans hJjoins
  obtain ⟨hrequested, hextOut, hfitOut, hjoinsOut, hcollarOut, hbackOut⟩ :=
    frameOverlay_reached_request (framePolyPayloadCore A p Z) C
      hext hRJ hJO₁ hOO₁ hfit hfitO₁ hjoins₁ hcollar minShift hback
  refine ⟨R'.frameOverlay O₁, hrequested, hextOut, hfitOut, hjoinsOut, hcollarOut,
    minShift, hm, hbackOut, ?_⟩
  intro shift hs
  obtain ⟨S₁, _, hfloor, hsucc, hexpr, hclock, hphase, hcert₁, _, nested⟩ := hshift shift hs
  obtain ⟨T₁, horigin₁, _, hfloor₁, hsucc₁, hexpr₁, hclock₁, hphase₁, hraw₁, hgrowth₁⟩ :=
    framePolyCutRequestSuccessorAt_exists D hstates Src prepare refines W L prepareWords
      A index hindex p K S T₀ horigin R' O₁ S₁ laterZeros hP₁ hjoins₁
      shift hfloor hsucc hexpr hclock hphase hcert₁
  obtain ⟨hcertP₁, hexactP₁, hfloorP₁, hsuccP₁, hexprP₁, hclockP₁, hphaseP₁, hgrowthP₁⟩ :=
    framePolyCutPayloadSuccessorAt D hstates Src prepare refines W L prepareWords
      A index hindex p Z T₀ T₁ P₀ hcopy₀ shift hfloor₁ hsucc₁ hexpr₁ hclock₁ hphase₁ hraw₁ R' hgrowth₁
  refine ⟨copyFamily T₁, hexactP₁, hfloorP₁, hsuccP₁, hexprP₁, hclockP₁, hphaseP₁,
    hcertP₁, hgrowthP₁, ?_⟩
  intro track
  obtain ⟨oldRefines, oldFamily, _, _⟩ := framePolyCutRequestOriginAt_geometry D hstates Src prepare refines
    W L prepareWords A index hindex p K O S T₀ horigin
  obtain ⟨newRefines, newFamily, _, _⟩ := framePolyCutRequestOriginAt_geometry D hstates Src prepare refines
    W L prepareWords A index hindex p R' O₁ S₁ T₁ horigin₁
  have copied₁ : (copyFamily T₁).family = T₁.family :=
    ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T₁
  rw [hcopy₀, copied, copied₁, newFamily, oldFamily]
  intro q sign j
  change (((S₁.family.test q).weaken
    (PacketRequest.frameOverlay_refines_right newRefines)).geometry.room sign j).domain ⊆
    (((S.family.test q).weaken
      (PacketRequest.frameOverlay_refines_right oldRefines)).geometry.room sign j).domain
  rw [(S₁.family.test q).weaken_room_of_backstep
    (PacketRequest.frameOverlay_refines_right newRefines) rfl sign j,
    (S.family.test q).weaken_room_of_backstep
      (PacketRequest.frameOverlay_refines_right oldRefines) rfl sign j]
  exact nested track q sign j

/-- Rebase a certified payload from its actual working request. The source
certificate retains the original whole source family, so one source rebase
supplies all common shifts. Its exact successor is copied back with the
original payload fixed and certified again at the reached working request.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 04-calculus.tex:34–77,95–127. -/
theorem framePolyCutPayload_rebase
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound) :
    CertifiedRebaseClause V D.uniform_forward_anchors.rateConstant g
      (framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Z) :=
  rebaseWithRoomInclusions_false_iff.mp
    (framePolyCutPayload_rebaseWithRoomInclusions D hstates Src prepare refines W L prepareWords
      A index hindex p Z hfitSupplier
      (rebaseWithRoomInclusions_false_iff.mpr D.uniform_forward_anchors.forward_families.rebase))

/-- The original nested rebase of a certified source family keeps every
angular room nested in the polynomial payload, through the same source
choice, common shift and literal polynomial family image.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,245–313. -/
theorem framePolyCutPayload_rebaseDomains
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (domains : CertifiedFamilyRebaseDomains D.uniform_forward_anchors) :
    RebaseWithRoomInclusions V D.uniform_forward_anchors.rateConstant g
      (framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Z)
      True :=
  framePolyCutPayload_rebaseWithRoomInclusions D hstates Src prepare refines W L prepareWords
    A index hindex p Z hfitSupplier
    ((rebaseWithRoomInclusions_true_iff D.uniform_forward_anchors).mpr domains)

/-- The certified payload families keep the background fit of their context
families: the output reads fewer uses and transitions in the same room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem framePolyCutPayload_certifiedBackground :
    CertifiedBackground
      (framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Z) := by
  intro R S certified
  obtain ⟨T, raw, _⟩ := certified
  obtain ⟨K, O, S₀, original, origin, _⟩ := raw
  obtain ⟨_, hKO, _, _, _, rfl, _⟩ := origin
  exact backgroundRoomFits_of_source (C := C) (R := K.frameOverlay O) (Y := O) rfl Set.Subset.rfl
    (D.uniform_forward_anchors.certified_background O S₀ original) hKO.2.2.2.2.2.2.1 hKO.2.2.2.1

/-- On a certified payload family the ordinary fit of a later request pays its
background fit, through the later context request of the same rebase.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–304. -/
theorem framePolyCutPayload_certifiedBackgroundLater
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R)
    (certified : framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords
      A index hindex p Z R S) (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (held : HeldDemandsKept R R')
    (hfit : OrdinaryRoomFits (framePolyPayloadCore A p Z) (R.withRoom R'.ordinary) R') :
    BackgroundRoomFits (framePolyPayloadCore A p Z) (R.withRoom R'.ordinary) R' := by
  obtain ⟨T, raw, _⟩ := certified
  obtain ⟨K, O, S₀, original, origin, _⟩ := raw
  obtain ⟨hPO, hKO, _, _, _, rfl, hjoins, _, _, _, hhistory, _⟩ := origin
  have zeros : ListsFixedZeros C K := (hhistory 0).1 ▸ (T.history 0).zeros
  obtain ⟨hextJ, hRJ, _, _, hfitJ⟩ :=
    framePolyCutPayload_laterContext D Src prepare refines W L A index p Z hfitSupplier hKO hPO hext hfit
  have heldJ := framePolyCutRebase_held D Src prepare refines W L A index p prepareWords K O R'
    hKO zeros hjoins held hPO
  have inside : R'.ordinary.larger ⊆ O.ordinary.larger := by
    rcases hext.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, large, _⟩
    exact large
  let J := frameLaterSourceRequest O R' (framePolyBase prepare (Q R') R')
  have background : BackgroundRoomFits C (O.withRoom J.ordinary) J :=
    D.uniform_forward_anchors.certified_background_later O S₀ original J hextJ heldJ hfitJ
  exact backgroundRoomFits_of_prepared (C := C) (R := (K.frameOverlay O).withRoom R'.ordinary)
    (Y := O) rfl (closure_mono inside)
    (D.uniform_forward_anchors.certified_background O S₀ original)
    background
    hRJ.2.2.2.2.2.2.1 hRJ.2.2.2.1

#print axioms framePolyCutPayload_rebase
#print axioms framePolyCutPayload_rebaseDomains
#print axioms framePolyCutPayload_certifiedBackground
#print axioms framePolyCutPayload_certifiedBackgroundLater

end Hilbert16.FramePolynomial
