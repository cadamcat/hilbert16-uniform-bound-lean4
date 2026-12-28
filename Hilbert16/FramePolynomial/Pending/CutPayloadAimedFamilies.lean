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
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadAnchorCopy
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutRequestAimedFamilies
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Responses
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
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

/-- Copy the genuine strong-certified aimed request family to the same
payload availability, retaining its whole origin and every original target,
subsequence, slow-profile and growth conclusion.
Source: 03-separation.tex:78–112,1288–1299; 04-calculus.tex:34–77,95–127,704–794. -/
theorem framePolyCutPayloadAimed {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    :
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
    ∀ (d : ℕ) (M : Fin d → Fin n → ℝ) (K : PacketRequest m n k b)
      (T : PacketTargets (framePolyPayloadCore A p Z)
        (framePolyPlan A p D prepare refines Q hQ K).working),
      (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
      ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ)
        (S : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant
          (framePolyPlan A p D prepare refines Q hQ K).working),
        StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (T.point (σ q) j : ℂ)) ∧
        (∀ q, (S.evaluation q).lift true (framePolyPayloadCore A p Z).firstBand = T.lift (σ q)) ∧
        S.SlowStrips ∧ (∀ q z, OrdinaryConstraint b M ((S.family.test q).ordinary.value z)) ∧
        framePolyCutPayloadFamilyCertified D hstates Src prepare refines W L prepareWords A index hindex p Z
          (framePolyPlan A p D prepare refines Q hQ K).working S ∧
        S.GrowthAt K g ∧
        S.SlowValueOffsetProfile (fun q i => T.point (σ q) (Fin.castAdd k i))
          (fun q => (S.family.test q).workingAnchor + lead q) := by
  intro G Q g joint hQ hQjoin hrule V d M K T hM
  let T₀ : PacketTargets (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ K).working :=
    framePolyPayloadSourceTargets A p Z T
  have hM₀ : ∀ q, OrdinaryConstraint b M (fun j => (T₀.point q (Fin.castAdd k j) : ℂ)) := by
    rw [show T₀.point = T.point from framePolyPayloadSourceTargets_point A p Z T]
    exact hM
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
      hconstraint, hcert, hgrowth, hprofile⟩ :=
    framePolyCutRequestAimed D hstates Src prepare refines W L prepareWords A index hindex p
      d M K T₀ hM₀
  have properties := framePolyPayloadFamilyOfRequest_properties D hstates Src prepare refines W L
    A index hindex p Z Q g hQ hQjoin
    (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
      L.contextGrowthBound prepareWords)
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (frameJointRequest_cutSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound) hrule S
  obtain ⟨input, lift, slow, profile⟩ := ItemGuard.familyTwice_aimed (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) S T σ _ _
    ⟨hinput, hlift, hslow, hprofile⟩
  exact ⟨σ, lead, framePolyPayloadFamilyOfRequest D hstates Src prepare refines W L
    A index hindex p Z Q g hQ hQjoin
    (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
      L.contextGrowthBound prepareWords)
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (frameJointRequest_cutSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound) hrule S,
    hσ, hlead, hleadTendsto, hanchor, input, lift, slow,
    hconstraint, ⟨S, hcert, rfl⟩, properties.2.2 K hgrowth, profile⟩

end Hilbert16.FramePolynomial
