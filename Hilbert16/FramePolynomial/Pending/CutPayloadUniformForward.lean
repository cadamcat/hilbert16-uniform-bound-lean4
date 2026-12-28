import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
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
import Hilbert16.FramePolynomial.PayloadAimedFamilies
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadInitialProduction
import Hilbert16.FramePolynomial.PayloadRequestAvailability
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadForwardFamilies
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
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
/-! # Uniform forward anchors for retained polynomial payloads

Source: 03-separation.tex:78–112,1211–1287,1335–1374;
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
local notation "V" => framePolyPayloadRequestAvailability D hstates Src prepare refines W L
  A index hindex p Z Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

/-- Initial families and their member histories retain the same payload
evaluation, bounds, geometry, subspace profile and request growth. Later
states use the same request-dependent growth, and the certified families
carry the original source through every successor and rebase.
Source: 03-separation.tex:78–112,1211–1287,1335–1374;
04-calculus.tex:34–77,95–127,288–313. -/
def framePolyCutPayloadUniformForward
    (hfitSupplier : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound) :
    UniformForwardAnchorProduction (framePolyPayloadCore A p Z)
      (framePolyPayloadPlan A p Z D prepare refines Q joint.2.1) V := by
  refine {
    targets := fun R => framePolyPayloadTargets_nonempty D A p Z _
    growthBound := g
    growthBound_sameShape := fun J J' h => framePolyGrowthBound_sameShape A p
      (fun e => L.growthBound (index e)) (fun e => L.growthBound_sameShape (index e))
      L.contextGrowthBound L.contextGrowthBound_sameShape h
    rateConstant := D.uniform_forward_anchors.rateConstant
    rateConstant_positive := D.uniform_forward_anchors.rateConstant_positive
    produce := ?_
    next_growth := ?_
    subspace_produce := ?_
    certified := framePolyCutPayloadCertifiedAt D hstates Src prepare refines W L prepareWords
      A index hindex p Z
    certified_background := framePolyCutPayload_certifiedBackground D hstates Src prepare refines W L
      prepareWords A index hindex p Z
    certified_background_later := framePolyCutPayload_certifiedBackgroundLater D hstates Src prepare refines W L
      prepareWords A index hindex p Z hfitSupplier
    certified_growth := ?_
    forward_families := framePolyCutPayload_forwardFamilies D hstates Src prepare refines W L prepareWords
      A index hindex p Z hfitSupplier }
  · intro K
    rw [PayloadAvailability.working_eq A p Z D prepare refines Q joint.2.1 K,
      PayloadAvailability.comparisons_eq A p Z D prepare refines Q joint.2.1 K]
    intro T
    let M : Fin 0 → Fin n → ℝ := fun e => Fin.elim0 e
    have hconstraint : ∀ q, OrdinaryConstraint b M
        (fun j => (T.point q (Fin.castAdd k j) : ℂ)) := by
      intro q e
      exact Fin.elim0 e
    obtain ⟨I, profile, subspace, bounds, geometry, forward, rate, growth, history, hhistory⟩ :=
      framePolyPayloadRequestSubspaceProducedHistories_exists D hstates Src prepare refines W L
        A index hindex p Z Q g joint.2.1 joint.2.2.1
        (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
        (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
          L.contextGrowthBound prepareWords)
        (frameJointRequest_cutPlannedSourceGuard D A p prepare g
          (fun e => L.growthBound (index e)) L.contextGrowthBound)
        (frameJointRequest_cutSourceGuard D A p prepare g
          (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 K T 0 M hconstraint
    exact ⟨I, bounds, geometry, forward, rate, growth, history, hhistory⟩
  · intro h R' hr words J hJ
    apply framePolyPayloadRequestAvailability_growth D hstates Src prepare refines W L
      A index hindex p Z Q g joint.2.1 joint.2.2.1
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (frameJointRequest_cutSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 ((V).next h R' hr words) J
    exact hJ.refines.trans ((V).requested h R' hr words)
  · intro d M K
    rw [PayloadAvailability.working_eq A p Z D prepare refines Q joint.2.1 K,
      PayloadAvailability.comparisons_eq A p Z D prepare refines Q joint.2.1 K]
    intro T hconstraint
    exact framePolyPayloadRequestSubspaceProducedHistories_exists D hstates Src prepare refines W L
      A index hindex p Z Q g joint.2.1 joint.2.2.1
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (frameJointRequest_cutSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 K T d M hconstraint
  · intro R S hcert
    obtain ⟨Sraw, hraw, hcopy, hfamily, hevaluation, hbounds, hhistory, hexact, hgrowth, hstate⟩ :=
      framePolyCutPayloadCertifiedAt_properties D hstates Src prepare refines W L prepareWords
        A index hindex p Z R S hcert
    exact hgrowth

end Hilbert16.FramePolynomial
