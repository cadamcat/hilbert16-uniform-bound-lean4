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
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.CutCommonFamilyOrigin
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.HistoriesOnCommonFamily
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedFamilyImage
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Selected polynomial families at the finite source cut

Source: 03-separation.tex:78–112,149–204,1211–1287,1335–1354;
04-calculus.tex:34–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Fix literal Q/g and their existing refinement/control/product-rule proofs.
Use hstates at S.history 0 for plannedness. Obtain ONE canonical common-family
origin on S.family/S.evaluation using the actual histories and their links.
Use that cut origin's literal evaluation/bounds/growth in the selected-image
assembly, attaching exact members through framePolySelectedHistoryOfFamily.
Retain the origin and the whole family/evaluation/bounds HEq witnesses. -/
/-- A selected context family has a polynomial image retaining the actual
cut joint origin of its exact common evaluation and differentiated
bound. The original histories need only the existing request/test/lift links.
Source: 03-separation.tex:78–112,149–204,1211–1287,1335–1354;
04-calculus.tex:34–77,95–127,245–313. -/
theorem framePolyCutSelectedFamilyOrigin_exists
    {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (K O : PacketRequest m n k b)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant O)
    (hPO : (prepare (frameContextSourceRequest C
      (frameJointRequest A p (fun e => L.growthBound (index e))
        L.contextGrowthBound (framePolyControlPlan A p D K).working))).Refines O)
    (hjoins : O.retainedJoins = K.retainedJoins) :
    let G := fun e => L.growthBound (index e)
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p G L.contextGrowthBound R)
    let g := framePolyGrowthBound A p G L.contextGrowthBound
    let joint := framePolyCanonicalCutJoint A p G
      (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape
    let hQ := joint.2.1
    let hQjoin := joint.2.2.1
    let hrule := joint.2.2.2
    let V := framePolySelectedAvailability D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      (framePolyCanonicalCut_readsWords A p (fun e => L.growthBound (index e))
        L.contextGrowthBound prepareWords)
      (frameJointRequest_cutPlannedSourceGuard D A p prepare g
        (fun e => L.growthBound (index e)) L.contextGrowthBound) hrule
    let R := (framePolyControlPlan A p D K).working
    ∃ hRO : R.Refines O,
      ∃ E₀ : ∀ e x q, PacketEvaluation (Src ((SeedRecipe.withContext
          (SeedRecipe.context Src prepare refines L.contextSource) L.recipe
          (framePolyCanonicalFamilyIndex index e)).source x)).core (S.family.test q),
        ∃ hE₀ : ∀ e x q sign j, (E₀ e x q).lift sign j = (S.evaluation q).lift sign j,
          ∃ H : FramePolyCutFamilyOrigin D Src prepare refines W L
              A index hindex p R (Q R) O hPO hRO S.family S.evaluation E₀ hE₀,
            ∃ S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant (R.frameOverlay O),
              HEq S'.family
                (S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl) ∧
              HEq S'.evaluation H.evaluation ∧ HEq S'.bounds H.bounds ∧
              (∀ q, V.state (S'.history q) = {
                request := R.frameOverlay O
                family := (S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).reindex
                  (fun _ : Unit => q)
                evaluation := fun _ => H.evaluation q
                bounds := H.bounds.reindex (fun _ : Unit => q) }) ∧
              S'.Exact ∧ S.ImageAlong
                (fun Hs : FramePolySelectedHistory D A p prepare Q g => Hs.source.context) S' ∧
              (∀ q, (S'.history q).source.input = K) ∧
              (∀ q, (S'.evaluation q).lift = (S.evaluation q).lift) ∧
              ∀ J : PacketRequest m n k b, J.Refines (R.frameOverlay O) →
                PacketLabelGrowth S'.family S'.evaluation J (g J) ∧
                ∀ q, PacketLabelGrowth (V.state (S'.history q)).family
                  (V.state (S'.history q)).evaluation J (g J) := by
  intro G Q g joint hQ hQjoin hrule V R
  obtain ⟨base, hbase⟩ := hstates (S.history 0)
  have hplanned : ∃ R₀ : PacketRequest m n k b, O = (D.plan R₀).working :=
    ⟨base, (S.request 0).symm.trans hbase⟩
  obtain ⟨hRO, E₀, hE₀, ⟨H⟩⟩ :=
    framePolyCutCommonFamilyOrigin_exists D Src prepare refines W L
      A index hindex p R O hPO hplanned S.family S.evaluation S.history S.request S.tests S.lifts
  let T := S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
  obtain ⟨Hs, hHs⟩ := framePolyHistoriesOnCommonFamily_exists D hstates
    Src prepare refines W L A index hindex p Q g hQ hrule K O hRO hPO hjoins
      ℕ S.family S.evaluation S.history S.request S.tests S.lifts
  let selected := fun q => framePolySelectedHistoryOfFamily (Hs q) T H.evaluation H.bounds q
    (hHs q).2.2.1 (hHs q).2.2.2.1
    ((hHs q).2.2.2.2.trans (funext fun sign => funext fun j => (H.lifts q sign j).symm))
    (fun J hJ => framePolyLabelGrowth_reindex T H.evaluation (fun _ : Unit => q) J (g J)
      (H.growth J hJ))
  let S' : SelectedHistoryFamily V D.uniform_forward_anchors.rateConstant (R.frameOverlay O) := {
    family := T
    evaluation := H.evaluation
    bounds := H.bounds
    history := selected
    request := fun _ => rfl
    tests := fun _ => HEq.rfl
    lifts := fun _ => rfl
    forward := S.forward
    clock_split := S.clock_split
    controls := {
      start := S.controls.start
      start_bound := fun q => ((S.family.test q).weaken_commonStart_of_backstep
        (PacketRequest.frameOverlay_refines_right hRO) rfl).le.trans (S.controls.start_bound q)
      path_bound := S.controls.path_bound
      polylogPower := S.controls.polylogPower
      polylog_bound := S.controls.polylog_bound
      bufferPower := S.controls.bufferPower
      buffer_bound := S.controls.buffer_bound
      sideWeight := S.controls.sideWeight
      side_weight_bound := S.controls.side_weight_bound
      epsilon := S.controls.epsilon
      epsilon_positive := S.controls.epsilon_positive
      epsilon_fixed := S.controls.epsilon_fixed }
    anchors_far := S.anchors_far
    rate := fun q i u hu => S.rate q i u
      (((S.family.test q).commonStart_le_weakenCut (PacketRequest.frameOverlay_refines_right hRO)).trans_lt hu) }
  refine ⟨hRO, E₀, hE₀, H, S', HEq.rfl, HEq.rfl, HEq.rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨H.bounds.reindex (fun _ : Unit => q), rfl⟩
  · exact ⟨fun q => (hHs q).2.1,
      (fun e he => ⟨e, he, rfl⟩), fun e he => ⟨e, he, rfl⟩⟩
  · exact fun q => (hHs q).1
  · exact fun q => funext fun sign => funext fun j => H.lifts q sign j
  · intro J hJ
    exact ⟨H.growth J hJ, fun q => (selected q).growth J hJ⟩

end Hilbert16.FramePolynomial
