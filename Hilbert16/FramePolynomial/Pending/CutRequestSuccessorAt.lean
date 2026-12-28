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
import Hilbert16.FramePolynomial.CutRequestOriginAt
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutRequestOriginAtGeometry
import Hilbert16.FramePolynomial.Pending.CutRequestOriginAtImage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayProperties
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Same-source polynomial successors at actual working requests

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

/-- The given source successor supplies one common cut polynomial image
which is a successor of the original given polynomial family. Keep the
same shift, source certification, exact states, expressions and growth.
Source: 03-separation.tex:91–112,1211–1287,1335–1354; 04-calculus.tex:34–77,95–127. -/
theorem framePolyCutRequestSuccessorAt_exists
    {O₀ Rout₀ : PacketRequest m n k b} (R₀ : PacketRequest m n k b)
    (S₀ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O₀)
    (T₀ : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant Rout₀)
    (horigin₀ : FramePolyCutRequestOriginAt D hstates Src prepare refines W L prepareWords
      A index hindex p R₀ O₀ S₀ T₀)
    (R₁ O₁ : PacketRequest m n k b)
    (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O₁)
    (zeros : ListsFixedZeros C R₁) (hPO : (prepare (Q R₁)).Refines O₁)
    (hjoins : O₁.retainedJoins = R₁.retainedJoins)
    (shift : ℝ) (hfloor : S₁.StartFloor) (hsucc : S₀.Successor shift S₁)
    (hexpr : ExpressionsKept S₀.family S₁.family)
    (hclock : ∃ t ∈ S₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (hphase : UniformHorizontalPhase S₁.family)
    (hcert : D.uniform_forward_anchors.certified O₁ S₁) :
    ∃ T₁ : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant (R₁.frameOverlay O₁),
      FramePolyCutRequestOriginAt D hstates Src prepare refines W L prepareWords A index hindex p
        R₁ O₁ S₁ T₁ ∧
      T₁.Exact ∧ T₁.StartFloor ∧ T₀.Successor shift T₁ ∧
      ExpressionsKept T₀.family T₁.family ∧
      (∃ t ∈ T₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase T₁.family ∧
      framePolyCutRequestCertifiedAt D hstates Src prepare refines W L prepareWords
        A index hindex p (R₁.frameOverlay O₁) T₁ ∧ T₁.GrowthAt R₁ g := by
  obtain ⟨T₁, horigin₁, hexact₁, _, _, hgrowth₁, hcert_prod⟩ :=
    framePolyCutRequestOriginAtImage_exists D hstates Src prepare refines W L prepareWords
      A index hindex p R₁ O₁ S₁ zeros hPO hjoins
  have horigin₀_copy := horigin₀
  obtain ⟨hPO₀, hRO₀, E₀₀, hE₀₀, H₀, hRout₀, hjoins₀,
    hfam₀_heq, heval₀_heq, hbounds₀_heq, hhistory₀, himage₀, hstate₀⟩ := horigin₀_copy
  subst hRout₀
  obtain ⟨hR₀O₀, hfam₀, hlift₀, _⟩ :=
    framePolyCutRequestOriginAt_geometry D hstates Src prepare refines W L prepareWords
      A index hindex p R₀ O₀ S₀ T₀ horigin₀
  obtain ⟨hR₁O₁, hfam₁, hlift₁, _⟩ :=
    framePolyCutRequestOriginAt_geometry D hstates Src prepare refines W L prepareWords
      A index hindex p R₁ O₁ S₁ T₁ horigin₁
  have geometry₀ (q : ℕ) :
      ((S₀.family.weaken (PacketRequest.frameOverlay_refines_right hR₀O₀) rfl).test q).geometry =
        (S₀.family.test q).geometry :=
    (S₀.family.test q).weaken_geometry_of_backstep
      (PacketRequest.frameOverlay_refines_right hR₀O₀) rfl
  have geometry₁ (q : ℕ) :
      ((S₁.family.weaken (PacketRequest.frameOverlay_refines_right hR₁O₁) rfl).test q).geometry =
        (S₁.family.test q).geometry :=
    (S₁.family.test q).weaken_geometry_of_backstep
      (PacketRequest.frameOverlay_refines_right hR₁O₁) rfl
  refine ⟨T₁, horigin₁, hexact₁, ?_, ?_, ?_, ?_, ?_, hcert_prod hcert, hgrowth₁⟩
  · unfold SelectedHistoryFamily.StartFloor at hfloor ⊢
    rw [hfam₁]
    filter_upwards [hfloor] with q bound
    rw [geometry₁ q]
    exact bound
  · intro q
    obtain ⟨hpath_base, hanchor_base, hlift_base, hjoins_base⟩ := hsucc q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfam₀, hfam₁]
      exact hpath_base
    · rw [hfam₀, hfam₁]
      exact hanchor_base
    · exact (hlift₁ q).trans (hlift_base.trans (hlift₀ q).symm)
    · intro sign j hj
      rw [hfam₀, hfam₁, geometry₀ q, geometry₁ q]
      exact hjoins_base sign j hj
  · rw [hfam₀, hfam₁]
    exact hexpr
  · rw [hfam₁]
    exact hclock
  · rw [hfam₁]
    obtain ⟨c, U, bound⟩ := hphase
    refine ⟨c, U, fun q sign j z hz hU => ?_⟩
    rw [geometry₁ q] at hz ⊢
    exact bound q sign j z hz hU

end Hilbert16.FramePolynomial
