import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutPayloadFamilyCertificate
import Hilbert16.FramePolynomial.CutRequestFamilyCertificate
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutRequestProbeFamilies
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Strong cut origins on polynomial payload families

Source: 03-separation.tex:78–112,1335–1354;
04-calculus.tex:34–77,95–127,288–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Native payload probes retain the genuine strong-certified request
family, its whole common origin, actual probe room, ordinary profile and
regime subsequence on the same history indices.
Source: 03-separation.tex:91–112,1288–1299,1335–1354;
04-calculus.tex:34–77,95–127,288–304. -/
theorem framePolyCutPayloadProbes {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    let G := fun e => L.growthBound (index e)
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G L.contextGrowthBound R)
    let g := framePolyGrowthBound A p G L.contextGrowthBound
    let joint := framePolyCanonicalCutJoint A p G
      (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
    let hQ := joint.2.1
    let hQjoin := joint.2.2.1
    let hrule := joint.2.2.2
    let V := framePolyPayloadRequestAvailability D hstates Src prepare refines W L
      A index hindex p Z Q g hQ hQjoin
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (frameJointRequest_cutSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) hrule
    CertifiedRequestProbeGrowthClause V D.uniform_forward_anchors.rateConstant g
      (framePolyCutPayloadFamilyCertified D hstates Src prepare refines W L prepareWords A index hindex p Z) K := by
  exact ItemGuard.familyTwice_probeClause (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds)
    (fun _ S hS => ⟨S, hS, rfl⟩)
    (framePolyCutRequestProbes D hstates Src prepare refines W L prepareWords A index hindex p K hK hKb)

end Hilbert16.FramePolynomial
