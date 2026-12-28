import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
/-!
# Prescribed probes on polynomial request histories with cut origins

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Follow the prescribed source probe callback at the same prepared base,
room and actual Z/Y/S. Apply cutRequestFamilyImage ONCE to that S, its hPO
and joins. The origin geometry reader gives overlay properties/member data.
Keep actual K1=K0.withRoom Z.ordinary and prove its original refinement
before reading growth there; retain the same targets, profile and regime. -/
/-- Prescribed-request polynomial probes retain the same actual source
family, cut common origin, ordinary profile and regime subsequence.
Source: 02-flags.tex:288–320; 03-separation.tex:91–112,1146–1166,1288–1299;
04-calculus.tex:34–77,95–127,288–304. -/
theorem framePolyCutRequestProbes {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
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
    CertifiedRequestProbeGrowthClause V D.uniform_forward_anchors.rateConstant g
      (framePolyCutRequestFamilyCertified D hstates Src prepare refines W L prepareWords A index hindex p) K := by
  intro G Q g joint V regime d M K₀ hK₀
  let R := (framePolyControlPlan A p D K₀).working
  let base := framePolyBase prepare (Q R) K₀
  have hbase_joins : base.retainedJoins = ∅ :=
    (L.prepare_joinControls (Q R)).1.trans
      ((joint.2.2.1 R).1.trans hK₀)
  let regime' : PacketRegimeWitness (polyOrdinaryTerminalCore A p) := { regime with }
  let sourceRegime := packetRestriction_source_regime
    (polyOrdinaryCentralOperation A p).restriction regime'
  obtain ⟨room, hopen, hb, hroom⟩ :=
    D.uniform_forward_anchors.forward_families.probes K hK hKb sourceRegime d M base hbase_joins
  refine ⟨room ∩ (framePolyCore A p).ordinaryDomain,
    hopen.inter (framePolyCore A p).ordinaryDomain_open,
    ⟨hb, (framePolyCore A p).ordinary_contains⟩, ?_⟩
  intro t ht hM
  obtain ⟨Z, Y, S, targets, lead, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      c13, c14, _c15, c16, sub, hsub, hfree⟩ := hroom t ht.1 hM
  have htarg : ∀ q, targets.point q ∈ (polyOrdinaryTerminalCore A p).realDomain := by
    intro q
    rw [(polyOrdinaryTerminalCore A p).real_domain_product]
    refine ⟨?_, ?_⟩
    · have hord : (fun j => targets.point q (Fin.castAdd k j)) = t := funext (c9 q)
      rw [hord]
      exact ht.2
    · have hW := regime.admissible (sub q)
      rw [(framePolyCore A p).real_domain_product] at hW
      rw [hfree q]
      exact hW.2
  let targets' : PacketTargets (framePolyCore A p) (R.frameOverlay Y) :=
    { (packetTargets_of_restriction_targets
        (polyOrdinaryCentralOperation A p).restriction targets htarg).withOverlayLeft R with }
  have hPO : (prepare (Q R)).Refines Y :=
    ((framePolyBase_refines prepare (Q R) K₀).trans c1.refines).trans c2
  have hjoins : Y.retainedJoins = K₀.retainedJoins := c3.trans hK₀.symm
  obtain ⟨S', horigin, _, _, hcert⟩ :=
    framePolyCutRequestFamilyImage_exists D hstates Src prepare refines W L prepareWords
      A index hindex p K₀ Y S hPO hjoins
  obtain ⟨hRO, hfamily, hlifts, hgrowth⟩ :=
    framePolyCutRequestFamilyOriginOn_geometry D hstates Src prepare refines W L prepareWords
      A index hindex p K₀ Y S S' horigin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, himage, _⟩ := horigin
  have hgrowthV : ∀ J : PacketRequest m n k b,
      J.Refines (R.frameOverlay Y) →
      PacketLabelGrowth S'.family S'.evaluation J (g J) ∧
        ∀ q, PacketLabelGrowth (V.state (S'.history q)).family
          (V.state (S'.history q)).evaluation J (g J) := by
    intro J hJ
    exact hgrowth J hJ
  have properties := frameSelectedFrameOverlay_properties D.uniform_forward_anchors
    (fun Hs : FramePolyRequestHistory D A p prepare Q g => Hs.context)
    g hRO S S' hfamily himage hgrowthV
  have members := frameSelectedFrameOverlay_memberData hRO S S' hfamily hlifts
  let K₁ := K₀.withRoom Z.ordinary
  have hK₀Z : K₀.Refines Z := (framePolyControlPlan A p D K₀).refines.trans
    (((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans
        ((joint.2.1 R).trans ((refines (Q R)).trans
          ((framePolyBase_refines prepare (Q R) K₀).trans c1.refines))))
  have hK₀Y : K₀.Refines Y := hK₀Z.trans c2
  have hK₀K₁ : K₀.GrowthExtension K₁ := by
    refine ⟨⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
      hK₀Z.2.2.2.2.2.2.2.2.2.2.2.1, hK₀Z.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h⟩,
      rfl, Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have href : K₁.Refines (R.frameOverlay Y) := by
    rcases hK₀Y with ⟨_, hj, _, _, hw, he, _, _, hjet, htay, hback, _, _, hreq⟩
    exact ⟨(framePolyControlPlan A p D K₀).refines.1, hj, Subset.rfl,
      (framePolyControlPlan A p D K₀).refines.2.2.2.1, hw, he,
      (framePolyControlPlan A p D K₀).refines.2.2.2.2.2.2.1, Subset.rfl,
      hjet, htay, hback, c2.2.2.2.2.2.2.2.2.2.2.2.1,
      c2.2.2.2.2.2.2.2.2.2.2.2.2.1, hreq⟩
  have centers : (fun q => (S.family.test q).workingAnchor + lead q) =
      (fun q => (S'.family.test q).workingAnchor + lead q) :=
    funext fun q => congrArg (fun a : ℝ => a + lead q) (members q).2.1.symm
  have c16' : S.ValueOffsetProfile (fun _ => t)
      (fun q => (S'.family.test q).workingAnchor + lead q) := by
    rw [← centers]
    exact c16
  have profile := (properties.2.2.2.2.2 (fun _ => t)
    (fun q => (S'.family.test q).workingAnchor + lead q)).1 c16'
  refine ⟨K₁, R.frameOverlay Y, S', targets', lead, hK₀K₁, href, c3, c4, c5, c6, c7,
    ?_, c9, ?_, ?_, ?_, ?_, hcert c14, properties.2.1 K₁ href,
    profile, sub, hsub, hfree⟩
  · intro q
    rw [(members q).1, (members q).2.1]
    exact c8 q
  · intro q
    exact (congrFun (members q).2.2.1 _).trans
      ((congrArg (fun a : ℝ => (S.family.test q).input ((a + lead q : ℝ) : ℂ))
        (members q).2.1).trans (c10 q))
  · intro q
    rw [(members q).2.2.2.2]
    exact c11 q
  · intro r ε hr hε
    filter_upwards [c12 r ε hr hε] with q hq
    intro z hz him
    rw [(members q).2.2.2.1]
    apply hq z
    · rw [← (members q).2.1]
      exact hz
    · exact him
  · intro q z
    rw [(members q).2.2.2.1]
    exact c13 q z

end Hilbert16.FramePolynomial
