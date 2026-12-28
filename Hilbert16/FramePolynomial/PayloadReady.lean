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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.PayloadControlPlanFit
import Hilbert16.FramePolynomial.Plan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputReady
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Finite readiness of a framed polynomial and its context -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The public request of a framed polynomial hands this request to the
original context. Source: 04-calculus.tex:46–77,245–313. -/
def framePolyContextRequest (D : PacketData C) (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare sourceRequest : PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  framePolyBase prepare (sourceRequest (framePolyControlPlan A p D R).working) R

/-- The context request as it occurs in the payload datum's working plan.
Source: 04-calculus.tex:46–77,245–313. -/
abbrev framePolyPayloadContextRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) (prepare sourceRequest : PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  framePolyBase prepare (sourceRequest (framePolyPayloadControlPlan A p Z R).working) R

theorem framePolyPayloadContextRequest_eq (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (prepare sourceRequest : PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) :
    framePolyPayloadContextRequest A p Z prepare sourceRequest R =
      framePolyContextRequest D A p prepare sourceRequest R :=
  congrArg (fun W : PacketRequest m n k b => framePolyBase prepare (sourceRequest W) R)
    (framePolyPayloadControlPlan_working_eq A p Z D R)

theorem framePolyPayloadControl_refines_context (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (prepare sourceRequest : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (sourceRefines : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines
      (sourceRequest R)) (R : PacketRequest m n k b) :
    (framePolyPayloadControlPlan A p Z R).working.Refines
      (D.plan (framePolyPayloadContextRequest A p Z prepare sourceRequest R)).working :=
  Eq.mpr (congrArg (fun W : PacketRequest m n k b =>
    W.Refines (D.plan (framePolyBase prepare (sourceRequest W) R)).working)
    (framePolyPayloadControlPlan_working_eq A p Z D R))
    (framePolyControl_refines_base A p D prepare refines sourceRequest sourceRefines R)

theorem framePolyContextRequest_refines (D : PacketData C) (A : PacketTuple C s)
    (p : PacketPolynomial s) (prepare sourceRequest : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (sourceRefines : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines
      (sourceRequest R)) (R : PacketRequest m n k b) :
    R.Refines (framePolyContextRequest D A p prepare sourceRequest R) := by
  let W := (framePolyControlPlan A p D R).working
  exact (framePolyControlPlan A p D R).refines.trans
    ((polyTransitionClosure_refines A p W).trans ((polyOrdinarySourceRequest_refines
      A p (polyTransitionClosure A p W)).trans ((sourceRefines W).trans
        ((refines (sourceRequest W)).trans (framePolyBase_refines prepare (sourceRequest W) R)))))

variable (D : PacketData C)
  (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
    (D.availability.state h).request = (D.plan R₀).working)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists m n b)

local notation "src" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
local notation "base" => framePolyContextRequest D A p prepare src
local notation "Data" => framePolyCutPayloadData D hstates Src prepare refines W L prepareWords A index hindex p Z

private theorem baseJoins (R : PacketRequest m n k b) : (base R).retainedJoins = R.retainedJoins := by
  let K := (framePolyControlPlan A p D R).working
  exact (L.prepare_joinControls (src K)).1.trans (joint.2.2.1 K).1

variable (fit : FramePolyPayloadLaterFit prepare A p Z
  (fun e => L.growthBound (index e)) L.contextGrowthBound)

/-- The public input pays both fixed output plans. Stating the second demand
on the public request lets further refinements keep it, since every actual
input preparation extends that public request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–241,245–313. -/
def FramePolyPayloadReady (R Q : PacketRequest m n k b) : Prop :=
  initialChartRetainedInputReady (Data fit) R Q ∧ initialChartRetainedInputReady D (base R) Q

theorem framePolyPayloadReady_enlarge {R Q Q' : PacketRequest m n k b}
    (ready : FramePolyPayloadReady D hstates Src prepare refines W L prepareWords A index hindex p Z fit R Q)
    (more : Q.Refines Q') (joins : Q'.retainedJoins = Q.retainedJoins)
    (buffers : ∀ j ∈ Q.angularBufferPowers, j ∈ Q'.angularBufferPowers)
    (safe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (collar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    FramePolyPayloadReady D hstates Src prepare refines W L prepareWords A index hindex p Z fit R Q' :=
  ⟨initialChartRetainedInputReady_enlarge _ _ _ _ ready.1 more joins buffers safe collar,
    initialChartRetainedInputReady_enlarge _ _ _ _ ready.2 more joins buffers safe collar⟩

/-- One finite common input pays both the polynomial and its actual context
request before the tests arrive. The union keeps all retained joins.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/
theorem framePolyPayloadReady_exists (R : PacketRequest m n k b) :
    ∃ Q, FramePolyPayloadReady D hstates Src prepare refines W L prepareWords A index hindex p Z fit R Q := by
  obtain ⟨P, polyReady⟩ := initialChartRetainedInputReady_exists (Data fit) R
  obtain ⟨B, baseReady⟩ := initialChartRetainedInputReady_exists D (base R)
  have sameJoins : B.retainedJoins = P.retainedJoins :=
    baseReady.1.2.1.trans ((baseJoins (D := D) (Src := Src) (prepare := prepare) (refines := refines)
      (W := W) (L := L) (A := A) (index := index) (p := p) R).trans polyReady.1.2.1.symm)
  refine ⟨finiteRequestUnion P B, ?_, ?_⟩
  · exact initialChartRetainedInputReady_enlarge _ _ _ _ polyReady
      (finiteRequestUnion_refines_left P B) (Finset.union_eq_left.mpr sameJoins.subset)
      (finiteRequestUnion_buffers P B).1 (min_le_left _ _) (le_max_left _ _)
  · exact initialChartRetainedInputReady_enlarge _ _ _ _ baseReady
      (finiteRequestUnion_refines_right P B) (Finset.union_eq_right.mpr sameJoins.symm.subset)
      (finiteRequestUnion_buffers P B).2 (min_le_right _ _) (le_max_right _ _)

/-- Use the same common readiness at the literal context input used by the
polynomial planned response. In particular, the context can reuse the
supplied tests at its fixed output request.
Source: 04-calculus.tex:46–77,223–241,245–313. -/
theorem FramePolyPayloadReady.context {R Q : PacketRequest m n k b}
    (ready : FramePolyPayloadReady D hstates Src prepare refines W L prepareWords A index hindex p Z fit R Q) :
    initialChartRetainedInputReady D (base R) (base Q) :=
  initialChartRetainedInputReady_enlarge _ _ _ _ ready.2
    (framePolyContextRequest_refines D A p prepare src refines joint.2.1 Q)
    (baseJoins (D := D) (Src := Src) (prepare := prepare) (refines := refines)
      (W := W) (L := L) (A := A) (index := index) (p := p) Q) (fun _ h => h) le_rfl le_rfl

#print axioms framePolyPayloadReady_exists
#print axioms FramePolyPayloadReady.context

theorem FramePolyPayloadReady.payloadContext {R Q : PacketRequest m n k b}
    (ready : FramePolyPayloadReady D hstates Src prepare refines W L prepareWords A index hindex p Z fit R Q) :
    initialChartRetainedInputReady D
      (framePolyPayloadContextRequest A p Z prepare src R)
      (framePolyPayloadContextRequest A p Z prepare src Q) :=
  Eq.mpr (congrArg₂ (initialChartRetainedInputReady D)
    (framePolyPayloadContextRequest_eq D A p Z prepare src R)
    (framePolyPayloadContextRequest_eq D A p Z prepare src Q)) ready.context

#print axioms FramePolyPayloadReady.payloadContext

end Hilbert16.FramePolynomial
