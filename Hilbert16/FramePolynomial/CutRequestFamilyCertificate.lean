import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutSelectedFamilyOrigin
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAimedFamilies
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Common cut origins of request-history families

Source: 03-separation.tex:78–112,149–204,1335–1354;
04-calculus.tex:34–77,95–127,245–313.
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
  (p : PacketPolynomial s)

local notation "Q" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "g" => framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
local notation "V" => framePolyRequestAvailability D hstates Src prepare refines W L
  A index hindex p Q g joint.2.1 joint.2.2.1
  (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
    L.contextGrowthBound prepareWords)
  (frameJointRequest_cutPlannedSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound)
  (frameJointRequest_cutSourceGuard D A p prepare g
    (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2

/-- One given source family supplies the common origin of this whole
polynomial family. Its original input, actual source histories, source
evaluations and joint preparation are retained before members are read.
The selected origins retain input K and their entire states on the request
carrier; each member uses the restriction of this same common bound.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
def FramePolyCutRequestFamilyOriginOn (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    {R' : PacketRequest m n k b}
    (S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R') : Prop :=
  ∃ (hPO : (prepare (Q (framePolyControlPlan A p D K).working)).Refines O)
    (hRO : (framePolyControlPlan A p D K).working.Refines O)
    (E₀ : ∀ e x q, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
      (framePolyCanonicalFamilyIndex index e)).source x)).core (S.family.test q))
    (hE₀ : ∀ e x q sign j, (E₀ e x q).lift sign j = (S.evaluation q).lift sign j)
    (H : FramePolyCutFamilyOrigin D Src prepare refines W L A index hindex p
      (framePolyControlPlan A p D K).working (Q (framePolyControlPlan A p D K).working)
      O hPO hRO S.family S.evaluation E₀ hE₀),
    R' = (framePolyControlPlan A p D K).working.frameOverlay O ∧
    O.retainedJoins = K.retainedJoins ∧
    HEq S'.family (S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) ∧
    HEq S'.evaluation H.evaluation ∧ HEq S'.bounds H.bounds ∧
    ∃ selected : ℕ → FramePolySelectedHistory D A p prepare Q g,
      (∀ q, (selected q).source.input = K) ∧
      (∀ q, (S'.history q).working = (framePolyControlPlan A p D K).working) ∧
      (∀ q, (S'.history q).context = (selected q).source.context) ∧
      (∀ q, (S'.history q).state = (selected q).state) ∧
      S.ImageAlong (fun Hs : FramePolyRequestHistory D A p prepare Q g => Hs.context) S' ∧
      ∀ q, (S'.history q).state = {
      request := R'
      family := S'.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S'.evaluation q
      bounds := S'.bounds.reindex (fun _ : Unit => q) }

/-- A certified polynomial family retains the source certificate on the
same family that supplies its common cut origin, together with label
growth at the fixed canonical request-level bound.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:95–127,288–304. -/
def framePolyCutRequestFamilyCertified (R' : PacketRequest m n k b)
    (S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant R') : Prop :=
  ∃ (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O),
    D.uniform_forward_anchors.certified O S ∧
    FramePolyCutRequestFamilyOriginOn D hstates Src prepare refines W L prepareWords A index hindex p K O S S' ∧
    S'.LabelGrowth g

end Hilbert16.FramePolynomial
