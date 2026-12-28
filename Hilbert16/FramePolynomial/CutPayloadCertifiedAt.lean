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
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutFamilyOrigin
import Hilbert16.FramePolynomial.CutPayloadFamilyCertificate
import Hilbert16.FramePolynomial.CutRequestFamilyCertificate
import Hilbert16.FramePolynomial.CutRequestOriginAt
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutRequestOriginAtImage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadAvailability.Transport
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Payload certification at actual working requests

Source: 03-separation.tex:78–112,1335–1354;
04-calculus.tex:34–77,95–127,288–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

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

/-- The payload retains its same whole request family, certified at the
actual working request. The literal family equality fixes the copied tests,
evaluation, common differentiated bound and histories together.
Source: 03-separation.tex:78–112,1335–1354; 04-calculus.tex:34–77,95–127. -/
def framePolyCutPayloadCertifiedAt (R : PacketRequest m n k b)
    (S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R) : Prop :=
  ∃ S : SelectedHistoryFamily Vraw D.uniform_forward_anchors.rateConstant R,
    framePolyCutRequestCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p R S ∧
    S' = copyFamily S

/-- Initial strong payload certification embeds with the same retained raw
family and the same literal payload copy.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,288–313. -/
theorem framePolyCutPayloadFamilyCertified_at (R : PacketRequest m n k b)
    (S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R)
    (hcert : framePolyCutPayloadFamilyCertified D hstates Src prepare refines W L prepareWords
      A index hindex p Z R S') :
    framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Z R S' := by
  obtain ⟨S, hraw, hcopy⟩ := hcert
  exact ⟨S, framePolyCutRequestFamilyCertified_at D hstates Src prepare refines W L prepareWords
    A index hindex p R S hraw, hcopy⟩

/-- Read the same whole raw family and its actual cut certificate. The
payload evaluation and common bound are their literal copies, histories
are identical, and every member state uses the restriction of that same
copied common bound. Label growth is copied at each fixed extension.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:34–77,95–127,288–313. -/
theorem framePolyCutPayloadCertifiedAt_properties (R : PacketRequest m n k b)
    (S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R)
    (hcert : framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords
      A index hindex p Z R S') :
    ∃ S : SelectedHistoryFamily Vraw D.uniform_forward_anchors.rateConstant R,
      framePolyCutRequestCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p R S ∧
      S' = copyFamily S ∧ HEq S'.family S.family ∧
      HEq S'.evaluation (fun q => framePolyPayloadEvaluation A p Z
        (framePolyGuardedEvaluation A p (S.evaluation q))) ∧
      HEq S'.bounds (PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) ∧
      (∀ q, S'.history q = S.history q) ∧ S'.Exact ∧ S'.LabelGrowth g ∧
      ∀ q, PayloadAvailability.pathState A p Z (S'.history q).state
          (PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z (S'.history q).state.bounds) = {
        request := R
        family := S'.family.reindex (fun _ : Unit => q)
        evaluation := fun _ => S'.evaluation q
        bounds := S'.bounds.reindex (fun _ : Unit => q) } := by
  obtain ⟨S, hraw, rfl⟩ := hcert
  obtain ⟨family, evaluation, bounds, history, exact, growth⟩ :=
    framePolyPayloadFamilyOfRequest_copy D hstates Src prepare refines W L
      A index hindex p Z Q g joint.2.1 joint.2.2.1
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (frameJointRequest_cutSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 S
  have hraw_copy := hraw
  obtain ⟨K, O, S₀, hsource, horigin, hlabel⟩ := hraw_copy
  obtain ⟨hPO, hRO, E₀, hE₀, H, hR, hjoins, hfam, heval, hbounds,
    hhistory, himage, hstate⟩ := horigin
  exact ⟨S, hraw, rfl, family, evaluation, bounds, history,
    exact fun q => ⟨_, hstate q⟩, growth g hlabel,
    fun q => framePolyPayloadFamilyOfRequest_state D hstates Src prepare refines W L
      A index hindex p Z Q g joint.2.1 joint.2.2.1
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (frameJointRequest_cutSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 S q (hstate q)⟩

end Hilbert16.FramePolynomial
