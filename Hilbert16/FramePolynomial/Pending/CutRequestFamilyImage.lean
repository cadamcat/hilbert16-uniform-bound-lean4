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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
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
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutSelectedFamilyOrigin
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.RequestHistoryOfSelected
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAimedFamilies
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedAvailability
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

private theorem state_eq {C : PacketCore Tag F n b} {R' : PacketRequest m n k b}
    (W_fam S'_fam : ControlledPacketTests F b R' ℕ)
    (H_eval : ∀ i, PacketEvaluation C (W_fam.test i))
    (S'_eval : ∀ i, PacketEvaluation C (S'_fam.test i))
    (H_bounds : DifferentiatedPacketBounds W_fam H_eval)
    (S'_bounds : DifferentiatedPacketBounds S'_fam S'_eval)
    (hfam : HEq S'_fam W_fam)
    (heval : HEq S'_eval H_eval)
    (hbounds : HEq S'_bounds H_bounds)
    (q : ℕ) :
    ({ request := R',
       family := W_fam.reindex (fun _ : Unit => q),
       evaluation := fun _ => H_eval q,
       bounds := H_bounds.reindex (fun _ : Unit => q) } : PacketPathState C) =
    { request := R',
      family := S'_fam.reindex (fun _ : Unit => q),
      evaluation := fun _ => S'_eval q,
      bounds := S'_bounds.reindex (fun _ : Unit => q) } := by
  have h1 : S'_fam = W_fam := eq_of_heq hfam
  subst h1
  have h2 : S'_eval = H_eval := eq_of_heq heval
  subst h2
  have h3 : S'_bounds = H_bounds := eq_of_heq hbounds
  subst h3
  rfl

/- Select the cut common origin once on the supplied source family.
Copy its selected family to request histories, keeping the entire evaluation,
common bound and member states. Retain the actual selected history at each
index, its input K, and the exact original context history. Transport growth
using the whole-state identities and keep the original source certificate. -/
/-- A supplied source family has a whole request-history image retaining its
actual finite-cut common origin. Preparation and joins are supplied at its
actual source request; no further family or common bound is selected during
its conversion to request histories.
Source: 03-separation.tex:78–112,149–204,1335–1354;
04-calculus.tex:34–77,95–127,245–313. -/
theorem framePolyCutRequestFamilyImage_exists (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (hPO : (prepare (Q (framePolyControlPlan A p D K).working)).Refines O)
    (hjoins : O.retainedJoins = K.retainedJoins) :
    ∃ S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant
        ((framePolyControlPlan A p D K).working.frameOverlay O),
      FramePolyCutRequestFamilyOriginOn D hstates Src prepare refines W L prepareWords A index hindex p K O S S' ∧
      S'.Exact ∧ S'.GrowthAt K g ∧
      (D.uniform_forward_anchors.certified O S →
        framePolyCutRequestFamilyCertified D hstates Src prepare refines W L prepareWords A index hindex p
          ((framePolyControlPlan A p D K).working.frameOverlay O) S') := by
  obtain ⟨hRO, E₀, hE₀, H, T, hfam, heval, hbounds, hstates_eq, hexact, himage, hinput, hlifts, hgrowth⟩ :=
    framePolyCutSelectedFamilyOrigin_exists D hstates Src prepare refines W L prepareWords
      A index hindex p K O S hPO hjoins
  let S' := framePolyRequestFamilyOfSelected D hstates Src prepare refines W L
    A index hindex p Q g joint.2.1 joint.2.2.1
    (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
      L.contextGrowthBound prepareWords)
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (frameJointRequest_cutSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 T
  have properties := framePolyRequestFamilyOfSelected_properties D hstates Src prepare refines W L
    A index hindex p Q g joint.2.1 joint.2.2.1
    (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
      L.contextGrowthBound prepareWords)
    (frameJointRequest_cutPlannedSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (frameJointRequest_cutSourceGuard D A p prepare g
      (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2 T
  have h_state : ∀ q, (S'.history q).state = {
      request := (framePolyControlPlan A p D K).working.frameOverlay O
      family := S'.family.reindex (fun _ : Unit => q)
      evaluation := fun _ => S'.evaluation q
      bounds := S'.bounds.reindex (fun _ : Unit => q) } := fun q =>
    (properties.2.1 q).trans ((hstates_eq q).trans
      (state_eq (S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
        S'.family H.evaluation S'.evaluation H.bounds S'.bounds hfam heval hbounds q))
  have hworking : ∀ q, (S'.history q).working = (framePolyControlPlan A p D K).working := fun q =>
    (Classical.choose_spec (framePolyRequestHistoryOfSelected_exists (T.history q))).1.trans
      (congrArg (fun K' => (framePolyControlPlan A p D K').working) (hinput q))
  have hOriginOn : FramePolyCutRequestFamilyOriginOn D hstates Src prepare refines W L prepareWords
      A index hindex p K O S S' := by
    refine ⟨hPO, hRO, E₀, hE₀, H, rfl, hjoins, hfam, heval, hbounds,
      T.history, hinput, hworking, properties.1, properties.2.1, ?_, h_state⟩
    exact ⟨fun q => (properties.1 q).trans (himage.1 q), himage.2.1, himage.2.2⟩
  have hexact' : S'.Exact := fun q => ⟨S'.bounds.reindex (fun _ : Unit => q), h_state q⟩
  have hgrowthAt : S'.GrowthAt K g :=
    properties.2.2.2 K (fun J hJ => hgrowth J (frameOverlay_refines_of
      (hJ.refines.trans (framePolyControlPlan A p D K).refines) hRO))
  have hcert : D.uniform_forward_anchors.certified O S →
      framePolyCutRequestFamilyCertified D hstates Src prepare refines W L prepareWords A index hindex p
        ((framePolyControlPlan A p D K).working.frameOverlay O) S' := by
    intro hS_cert
    exact ⟨K, O, S, hS_cert, hOriginOn, fun J hJ => (hgrowth J hJ.refines).1⟩
  exact ⟨S', hOriginOn, hexact', hgrowthAt, hcert⟩

end Hilbert16.FramePolynomial
