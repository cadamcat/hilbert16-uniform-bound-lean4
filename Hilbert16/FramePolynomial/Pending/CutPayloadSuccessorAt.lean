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
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutPayloadCertifiedAt
import Hilbert16.FramePolynomial.CutRequestOriginAt
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardFamily
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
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
/-! # Common-shift successors of retained payload families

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

/-- Copy the supplied actual raw successor, keeping the original payload
family fixed. Paths, common anchor shift, lifts, retained joins, expressions,
clock and phase agree through the literal family copies. The new payload
keeps that same raw successor as its certificate witness and its growth.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 04-calculus.tex:34–77,95–127. -/
theorem framePolyCutPayloadSuccessorAt
    {R₀ R₁ : PacketRequest m n k b}
    (T₀ : SelectedHistoryFamily Vraw D.uniform_forward_anchors.rateConstant R₀)
    (T₁ : SelectedHistoryFamily Vraw D.uniform_forward_anchors.rateConstant R₁)
    (P₀ : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R₀)
    (hcopy₀ : P₀ = copyFamily T₀)
    (shift : ℝ) (hfloor : T₁.StartFloor) (hsucc : T₀.Successor shift T₁)
    (hexpr : ExpressionsKept T₀.family T₁.family)
    (hclock : ∃ t ∈ T₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (hphase : UniformHorizontalPhase T₁.family)
    (hcert : framePolyCutRequestCertifiedAt D hstates Src prepare refines W L prepareWords
      A index hindex p R₁ T₁)
    (K : PacketRequest m n k b) (hgrowth : T₁.GrowthAt K g) :
    let P₁ := copyFamily T₁
    framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords A index hindex p Z R₁ P₁ ∧
    P₁.Exact ∧ P₁.StartFloor ∧ P₀.Successor shift P₁ ∧
    ExpressionsKept P₀.family P₁.family ∧
    (∃ t ∈ P₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
    UniformHorizontalPhase P₁.family ∧ P₁.GrowthAt K g := by
  intro P₁
  have hcert₁ : framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords
      A index hindex p Z R₁ P₁ := ⟨T₁, hcert, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, hexact₁, _, _⟩ :=
    framePolyCutPayloadCertifiedAt_properties D hstates Src prepare refines W L prepareWords
      A index hindex p Z R₁ P₁ hcert₁
  subst hcopy₀
  have family₀ : (copyFamily T₀).family = T₀.family :=
    ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T₀
  have family₁ : (copyFamily T₁).family = T₁.family :=
    ItemGuard.familyTwice_family (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T₁
  refine ⟨hcert₁, hexact₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ItemGuard.familyTwice_startFloor (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T₁ hfloor
  · exact ItemGuard.familyTwice_successor (framePolyCore A p) (framePolyInitialSourceDomains A p)
      (framePolyPayloadLists A p Z) (fun S => PayloadPlannedEstimates.payloadDifferentiatedBounds A p Z S.bounds) T₀ T₁ hsucc
  · change ExpressionsKept (copyFamily T₀).family (copyFamily T₁).family
    rw [family₀, family₁]
    exact hexpr
  · change ∃ t ∈ (copyFamily T₁).family.threshold.comparisons, t.1 = RateExpression.sinceAnchor
    rw [family₁]
    exact hclock
  · change UniformHorizontalPhase (copyFamily T₁).family
    rw [family₁]
    exact hphase
  · exact (framePolyPayloadFamilyOfRequest_properties D hstates Src prepare refines W L
      A index hindex p Z Q g joint.2.1 joint.2.2.1
    (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
      L.contextGrowthBound prepareWords)
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (frameJointRequest_cutSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 T₁).2.2 K hgrowth

end Hilbert16.FramePolynomial
