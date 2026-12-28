import Hilbert16.Blueprint.Controls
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
import Hilbert16.FramePolynomial.Pending.CutRequestFamilyGeometry
import Hilbert16.FramePolynomial.Pending.CutRequestFamilyImage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayMemberData
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayProperties
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Aimed families on polynomial request histories with cut origins

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Follow the source aimed callback at the same prepared base/Tctx.
Apply cutRequestFamilyImage ONCE to its actual S/hPO/hjoins, then use the
origin geometry reader and generic overlay properties/member data.
Retain the callback's targets, subsequence, lead times, affine constraints
and slow profile; certify with that SAME S and its original certificate. -/
/-- Aimed polynomial families retain one cut common origin and the
original source's slow profiles and target subsequence.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:78–112,1288–1299;
04-calculus.tex:34–77,95–127,704–790. -/
theorem framePolyCutRequestAimed {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) :
    let G := fun e => L.growthBound (index e)
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G L.contextGrowthBound R)
    let g := framePolyGrowthBound A p G L.contextGrowthBound
    let joint := framePolyCanonicalCutJoint A p G
      (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
    let V := framePolyRequestAvailability D hstates Src prepare refines W L
      A index hindex p Q g joint.2.1 joint.2.2.1
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (frameJointRequest_cutSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) joint.2.2.2
    CertifiedAimedGrowthClause V D.uniform_forward_anchors.rateConstant g
      (framePolyCutRequestFamilyCertified D hstates Src prepare refines W L prepareWords A index hindex p) := by
  intro G Q g joint V d M K T hM
  let R := (framePolyControlPlan A p D K).working
  let base := framePolyBase prepare (Q R) K
  let O := (D.plan base).working
  let Tctx := framePolyTargetsToContext A p R O T
  obtain ⟨σ, lead, S, hσ, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
    hconstraint, hcert, _, hprofile⟩ :=
    D.uniform_forward_anchors.forward_families.aimed d M base Tctx hM
  have hPO : (prepare (Q R)).Refines O :=
    (framePolyBase_refines prepare (Q R) K).trans (D.plan base).refines
  have hjoins : O.retainedJoins = K.retainedJoins :=
    (D.availability.initial_joins base).trans
      ((L.prepare_joinControls (Q R)).1.trans
        (joint.2.2.1 R).1)
  obtain ⟨S', horigin, _, hgrowthAt, hcertS'⟩ :=
    framePolyCutRequestFamilyImage_exists D hstates Src prepare refines W L prepareWords
      A index hindex p K O S hPO hjoins
  obtain ⟨hRO, hfamily, hlifts, hgrowth⟩ :=
    framePolyCutRequestFamilyOriginOn_geometry D hstates Src prepare refines W L prepareWords
      A index hindex p K O S S' horigin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, himage, _⟩ := horigin
  have properties := frameSelectedFrameOverlay_properties D.uniform_forward_anchors
    _ g hRO S S' hfamily himage hgrowth
  have members := frameSelectedFrameOverlay_memberData hRO S S' hfamily hlifts
  have profile := (properties.2.2.2.2.2
    (fun q i => T.point (σ q) (Fin.castAdd k i))
    (fun q => (S.family.test q).workingAnchor + lead q)).2 hprofile
  have centers : (fun q => (S.family.test q).workingAnchor + lead q) =
      (fun q => (S'.family.test q).workingAnchor + lead q) :=
    funext fun q => congrArg (fun a : ℝ => a + lead q) (members q).2.1.symm
  rw [centers] at profile
  refine ⟨σ, lead, S', hσ, hlead, hleadTendsto, ?_, ?_, ?_,
    properties.2.2.2.1 hslow, ?_, hcertS' hcert, hgrowthAt, profile⟩
  · intro q
    rw [(members q).1, (members q).2.1]
    exact hanchor q
  · intro q
    exact (congrFun (members q).2.2.1 _).trans
      ((congrArg (fun a : ℝ => (S.family.test q).input ((a + lead q : ℝ) : ℂ))
        (members q).2.1).trans (hinput q))
  · intro q
    rw [(members q).2.2.2.2]
    exact hlift q
  · intro q z
    rw [(members q).2.2.2.1]
    exact hconstraint q z

end Hilbert16.FramePolynomial
