import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutPayloadCertifiedAt
import Hilbert16.FramePolynomial.CutPayloadFamilyCertificate
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadAimedFamilies
import Hilbert16.FramePolynomial.Pending.CutPayloadProbeFamilies
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
/-! # Forward families of retained polynomial payloads

Source: 03-separation.tex:91–112,1131–1166,1211–1299,1335–1374;
04-calculus.tex:34–77,95–127,288–313,704–794.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology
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
local notation "V" => framePolyPayloadRequestAvailability D hstates Src prepare refines W L
  A index hindex p Z Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2
local notation "Certified" => framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords
  A index hindex p Z

/-- One generalized certificate serves successors, prescribed probes, aimed
families and rebasing. Aimed and probe families retain the same histories,
targets, ordinary subspace, profiles, growth and regime subsequences when
their initial certificates are embedded. Successors keep the rebase's
common shifts and the same generalized certificate at the reached request.
Source: 03-separation.tex:91–112,1131–1166,1211–1299,1335–1374;
04-calculus.tex:34–77,95–127,288–313,704–794. -/
theorem framePolyCutPayload_forwardFamilies
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound) :
    ForwardFamilyClauses V D.uniform_forward_anchors.rateConstant g Certified := by
  have hrebase := framePolyCutPayload_rebase D hstates Src prepare refines W L prepareWords
    A index hindex p Z hfitSupplier
  refine ⟨CertifiedRebaseClause.toCertifiedSuccessorGrowthClause _ _ _ _ hrebase,
    ?_, ?_, hrebase⟩
  · intro K hK hKb regime d M R₀ hR₀
    obtain ⟨room, hopen, hb, hroom⟩ :=
      framePolyCutPayloadProbes D hstates Src prepare refines W L prepareWords A index hindex p Z
        K hK hKb regime d M R₀ hR₀
    refine ⟨room, hopen, hb, ?_⟩
    intro t ht hM
    obtain ⟨R₁, R, S, targets, lead, hGrowReq, hRef, hJoins, hRoom, htarget,
      hLead, hLeadTop, hAnchor, hOrd, hInput, hLift, hApprox, hConstraint,
      hCert, hGrowth, hProfile, sub, hsub, hfree⟩ := hroom t ht hM
    exact ⟨R₁, R, S, targets, lead, hGrowReq, hRef, hJoins, hRoom, htarget,
      hLead, hLeadTop, hAnchor, hOrd, hInput, hLift, hApprox, hConstraint,
      framePolyCutPayloadFamilyCertified_at D hstates Src prepare refines W L prepareWords
        A index hindex p Z R S hCert, hGrowth, hProfile, sub, hsub, hfree⟩
  · intro d M K T hM
    obtain ⟨σ, lead, S, hσ, hLead, hLeadTop, hAnchor, hInput, hLift, hSlow,
      hConstraint, hCert, hGrowth, hProfile⟩ :=
      framePolyCutPayloadAimed D hstates Src prepare refines W L prepareWords A index hindex p Z
        d M K T hM
    exact ⟨σ, lead, S, hσ, hLead, hLeadTop, hAnchor, hInput, hLift, hSlow,
      hConstraint, framePolyCutPayloadFamilyCertified_at D hstates Src prepare refines W L prepareWords
        A index hindex p Z _ S hCert, hGrowth, hProfile⟩

end Hilbert16.FramePolynomial
