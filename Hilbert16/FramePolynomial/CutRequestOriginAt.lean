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
import Hilbert16.FramePolynomial.CutRequestFamilyCertificate
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Common cut origins at arbitrary working requests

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

/-- A whole common cut origin at the actual working request. Each member
retains the source history at that same index and the restriction of the
same differentiated bound. The working request need not be a fitted plan.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:34–77,95–127. -/
def FramePolyCutRequestOriginAt (R O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    {Rout : PacketRequest m n k b}
    (T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant Rout) : Prop :=
  ∃ (hPO : (prepare (Q R)).Refines O) (hRO : R.Refines O)
    (E₀ : ∀ e x q, PacketEvaluation (Src ((SeedRecipe.withContext
      (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
      (framePolyCanonicalFamilyIndex index e)).source x)).core (S.family.test q))
    (hE₀ : ∀ e x q sign j, (E₀ e x q).lift sign j = (S.evaluation q).lift sign j)
    (H : FramePolyCutFamilyOrigin D Src prepare refines W L A index hindex p
      R (Q R) O hPO hRO S.family S.evaluation E₀ hE₀),
    Rout = R.frameOverlay O ∧ O.retainedJoins = R.retainedJoins ∧
    HEq T.family (S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) ∧
    HEq T.evaluation H.evaluation ∧ HEq T.bounds H.bounds ∧
    (∀ q, (T.history q).working = R ∧ (T.history q).context = S.history q) ∧
    S.ImageAlong (fun Hs : FramePolyRequestHistory D A p prepare Q g => Hs.context) T ∧
    ∀ q, (T.history q).state = {
      request := Rout
      family := T.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => T.evaluation q
      bounds := T.bounds.reindex (fun _ : Unit => q) }

/-- Certification retains the original certificate of the source family
and its whole common cut image at one actual finite working request.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:95–127,288–304. -/
def framePolyCutRequestCertifiedAt (Rout : PacketRequest m n k b)
    (T : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant Rout) : Prop :=
  ∃ (R O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O),
    D.uniform_forward_anchors.certified O S ∧
    FramePolyCutRequestOriginAt D hstates Src prepare refines W L prepareWords A index hindex p R O S T ∧
    T.LabelGrowth g

end Hilbert16.FramePolynomial
