import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRoomsOfEvaluation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedBackground
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeForwardFamilies
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeSourceIngredients
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeStartRestrictions
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.Pending.RegimeTargets
import Hilbert16.RequestRooms.AngularRooms
/-! # Original chart packet data with retained source histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The response selected by the original chart on its admitted families.
Source: 04-calculus.tex:46–77,93–158. -/
def suppliedFreePlannedResponse (X : ChartDispersal A word array E) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (X.plan R).working ι),
      T.Covers (X.plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
      ∀ Ev : ∀ i, PacketFlagEvaluation X.core (T.test i), FlagPacketResponse T Ev :=
  fun R ι T hT hr Ev => (X.planned R ι T hT hr Ev).choose

/-- Choose the saturated free-state availability and its certificate when the
original packet datum is built, retaining restrictions and same-domain rebase
for that literal source. There is one set of constants per finite request;
return starts may depend on the individual member.
Source: 02-flags.tex:288–407; 03-separation.tex:78–112,1211–1299,1335–1374;
04-calculus.tex:34–77,93–158,704–794. -/
private theorem exists_packetData_with_certifiedSourceRetention (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    ∃ D : PacketData X.core, (D.plan = X.plan ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedPlannedFamilyRebaseWithMargins D ∧
      D.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq D.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧
      HEq D.planned_response (suppliedFreePlannedResponse X) ∧
      (∀ R ι A hA hr E, (D.planned_response R ι A hA hr E).KeepsJoins) ∧
      ∀ h, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos
        ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        ∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
      (∀ s : PacketPathState X.core,
        (∃ h : D.availability.History, D.availability.state h = s) ↔
          PlannedFreeStateWithRooms X s) ∧
      D.uniform_forward_anchors.rateConstant = 2 ∧
      ∀ (R : PacketRequest m n k b)
        (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R),
        D.uniform_forward_anchors.certified R S ↔
          S.LabelGrowth D.uniform_forward_anchors.growthBound ∧ ChartFamilyStarts E S.family.test := by
  classical
  let Good : PacketPathState X.core → Prop := PlannedFreeStateWithRooms X
  have hchart : ∀ s, Good s →
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (s.evaluation ()) ∧
      ChartTestRooms E (s.family.test ()) ∧ ∃ R₀, s.request = (X.plan R₀).working :=
    fun _ hs => ⟨hs.1.1.1.1, hs.2, hs.1.2⟩
  have _hfree : ∀ s, Good s → FollowsFreeRules (s.family.test ()).path :=
    fun _ hs => hs.1.1.2
  have hnext := suppliedFreeState_continue X
  let rate : ℝ := 2
  have hrate : 0 < rate := by norm_num [rate]
  have hsub := suppliedFree_anchorFamilies X
  have hanchors := fun (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) =>
    hsub 0 (fun e => Fin.elim0 e) R T (fun _ e => Fin.elim0 e)
  choose next hgood hrefines hcompat hjoins hpath hanchor hlifts hjoin hcollar hwindow using hnext
  -- A later request is continued at its raise to the chart's jet order (`growthJetOrder`), so every next state
  -- carries it; plan states carry it by `plan_growthJetOrder`.
  have hup : ∀ (s : PacketPathState X.core) (R' : PacketRequest m n k b),
      LaterRequestExtension s.request R' →
        LaterRequestExtension s.request (raiseRequestJetOrder R' X.growthJetOrder) :=
    fun _ _ hr => raiseRequestJetOrder_later hr _
  have hplanJet : ∀ R (s : PacketPathState X.core), s.request = (X.plan R).working →
      X.growthJetOrder ≤ s.request.jetOrder := fun R s hs => by
    rw [hs]; exact X.plan_growthJetOrder R
  have hplanSide : ∀ R (s : PacketPathState X.core), s.request = (X.plan R).working →
      X.growthSideWeight ≤ s.request.minimumSideWeight := fun R s hs => by
    rw [hs]; exact X.plan_growthSideWeight R
  have hnextSide : ∀ (s : PacketPathState X.core) (hs : Good s) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension s.request R'),
      X.growthSideWeight ≤
        (next s hs (raiseRequestJetOrder R' X.growthJetOrder) (hup s R' hr)).request.minimumSideWeight :=
    fun s hs R' hr => by
      obtain ⟨R₀, hR₀⟩ := (hchart _ (hgood s hs _ (hup s R' hr))).2.2
      exact hplanSide R₀ _ hR₀
  have hnextJet : ∀ (s : PacketPathState X.core) (hs : Good s) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension s.request R'),
      X.growthJetOrder ≤
        (next s hs (raiseRequestJetOrder R' X.growthJetOrder) (hup s R' hr)).request.jetOrder :=
    fun s hs R' hr => (raiseRequestJetOrder_jetOrder R' _).trans
      (refines_jetOrder_le (hrefines s hs _ (hup s R' hr)))
  have hnextReq : ∀ (s : PacketPathState X.core) (hs : Good s) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension s.request R'),
      R'.Refines (next s hs (raiseRequestJetOrder R' X.growthJetOrder) (hup s R' hr)).request :=
    fun s hs R' hr => packetRequest_refines_trans (raiseRequestJetOrder_refines R' _)
      (hrefines s hs _ (hup s R' hr))
  let V : PacketAvailability X.core X.plan :=
    { History := {s : PacketPathState X.core // Good s}
      state := fun h => h.1
      free_rules := fun h => _hfree h.1 h.2
      next := fun h R' hr _ => ⟨next h.1 h.2 (raiseRequestJetOrder R' X.growthJetOrder) (hup h.1 R' hr),
        hgood h.1 h.2 _ (hup h.1 R' hr)⟩
      requested := fun h R' hr _ => hnextReq h.1 h.2 R' hr
      compatible := fun h R' hr _ => hcompat h.1 h.2 _ (hup h.1 R' hr)
      initial_joins := X.plan_joins
      extension_joins := fun h R' hr _ => hjoins h.1 h.2 _ (hup h.1 R' hr)
      clock_expression := fun h =>
        h.1.family.logarithm_comparisons ⟨m - 1, by have := X.nodes_pos; omega⟩
      gap_expressions := fun h j l hjl => h.1.family.gap_comparisons j l hjl
      same_path := fun h R' hr _ => hpath h.1 h.2 _ (hup h.1 R' hr)
      anchor := fun h R' hr _ => hanchor h.1 h.2 _ (hup h.1 R' hr)
      lifts := fun h R' hr _ => hlifts h.1 h.2 _ (hup h.1 R' hr)
      joins := fun h R' hr _ => hjoin h.1 h.2 _ (hup h.1 R' hr)
      join_collars := fun h R' hr _ sign j hj _ => hcollar h.1 h.2 _ (hup h.1 R' hr) sign j hj
      collar_window := fun h R' hr _ => hwindow h.1 h.2 _ (hup h.1 R' hr)
      through_anchors := by
        intro R T
        obtain ⟨I, -, -, -, -, -, -, -, hs⟩ := hanchors R T
        choose s hs using hs
        exact ⟨I, fun q => ⟨s q, (hs q).1⟩, fun q => (hs q).2⟩ }
  let Cert : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rate R → Prop :=
    SuppliedFreeCertified X
  have hCert : ∀ R S, Cert R S → S.LabelGrowth X.growthBound := fun _ _ h => h.1
  have hFF : ForwardFamilyClauses V rate X.growthBound Cert :=
    suppliedFreeState_forwardFamilies X V (fun h => h.2) (fun s hs => ⟨⟨s, hs⟩, rfl⟩)
  let resp := suppliedFreePlannedResponse X
  have hresp := fun R ι A hA hr E => Classical.choose_spec (X.planned R ι A hA hr E)
  have closedRooms : ∀ h : V.History, closure (V.state h).request.ordinary.larger ⊆ E.domain := by
    intro h
    obtain ⟨R₀, same⟩ := (hchart _ h.2).2.2
    change closure h.1.request.ordinary.larger ⊆ E.domain
    rw [same]
    exact X.ordinary_chart_closure R₀
  let U : UniformForwardAnchorProduction X.core X.plan V :=
    { targets := fun R => nonempty_packetTargets X.core W (X.plan R).working
      growthBound := X.growthBound
      growthBound_sameShape := X.growthBound_sameShape
      rateConstant := rate
      rateConstant_positive := hrate
      certified := Cert
      certified_growth := hCert
      certified_background := certifiedBackground_of_closedRooms Cert
        (fun _ _ _ => Set.Subset.rfl) closedRooms
      certified_background_later := fun _ S _ Q later _ _ => backgroundLater_of_closedRooms
        (fun _ _ _ => Set.Subset.rfl) closedRooms S Q later
      forward_families := hFF
      produce := by
        intro R T
        obtain ⟨I, -, -, hIc, hB, hG, hF, hr, hs⟩ := hanchors R T
        choose s hs using hs
        exact ⟨I, hB, hG, hF, hr,
          fun L hL => X.growth _ _ I.family I.evaluation L (X.plan_growthJetOrder R)
            (X.plan_growthSideWeight R)
            (fun q => chartTestRooms_of_heq (hs q).2.1 (hs q).2.2.1 (hchart _ (hs q).1).2.1) hIc
            (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand
            (.of_full (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand I.coverage),
          fun q => ⟨s q, (hs q).1⟩, fun q => ⟨(hs q).2.1, (hs q).2.2.1, (hs q).2.2.2,
            fun L hL => X.growth _ _ (s q).family (s q).evaluation L (hplanJet R (s q) (hs q).2.1)
              (hplanSide R (s q) (hs q).2.1) (fun _ => (hchart _ (hs q).1).2.1)
              (fun _ => (hchart _ (hs q).1).1) (by
              rw [(hs q).2.1]
              exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
              (.of_full (by
                rw [(hs q).2.1]
                exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
                (.of_bounds (s q).bounds.toUniformPacketBounds))⟩⟩
      next_growth := fun h R' hr _ L hL => X.growth _ _ _ _ L
        (hnextJet h.1 h.2 R' hr) (hnextSide h.1 h.2 R' hr)
        (fun _ => (hchart _ (hgood h.1 h.2 _ (hup h.1 R' hr))).2.1)
        (fun _ => (hchart _ (hgood h.1 h.2 _ (hup h.1 R' hr))).1)
        (packetRequest_refines_trans hL.refines (hnextReq h.1 h.2 R' hr)).growthDemand
        (.of_full (packetRequest_refines_trans hL.refines (hnextReq h.1 h.2 R' hr)).growthDemand
          (.of_bounds (next h.1 h.2 (raiseRequestJetOrder R' X.growthJetOrder)
            (hup h.1 R' hr)).bounds.toUniformPacketBounds))
      subspace_produce := by
        intro p M R T hT
        obtain ⟨I, hProfile, hM, hIc, hB, hG, hF, hr, hs⟩ := hsub p M R T hT
        choose s hs using hs
        exact ⟨I, hProfile, hM, hB, hG, hF, hr,
          fun L hL => X.growth _ _ I.family I.evaluation L (X.plan_growthJetOrder R)
            (X.plan_growthSideWeight R)
            (fun q => chartTestRooms_of_heq (hs q).2.1 (hs q).2.2.1 (hchart _ (hs q).1).2.1) hIc
            (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand
            (.of_full (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand I.coverage),
          fun q => ⟨s q, (hs q).1⟩, fun q => ⟨(hs q).2.1, (hs q).2.2.1, (hs q).2.2.2,
            fun L hL => X.growth _ _ (s q).family (s q).evaluation L (hplanJet R (s q) (hs q).2.1)
              (hplanSide R (s q) (hs q).2.1) (fun _ => (hchart _ (hs q).1).2.1)
              (fun _ => (hchart _ (hs q).1).1) (by
              rw [(hs q).2.1]
              exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
              (.of_full (by
                rw [(hs q).2.1]
                exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
                (.of_bounds (s q).bounds.toUniformPacketBounds))⟩⟩ }
  refine ⟨{ regime := W
            plan := X.plan
            coherenceOrder := X.coherenceOrder
            coherence := X.coherence
            availability := V
            uniform_forward_anchors := U
            ordinary_room := X.ordinary_room
            independent_tests := fun R T => ⟨(hanchors R T).choose⟩
            familyRooms := fun R ι A => ∀ i, ChartTestRooms E (A.test i)
            planned_response := fun R ι A hA hr E => resp R ι A hA hr E
            planned_transition := fun R ι A hA hr E => (hresp R ι A hA hr E).1
            planned_background := fun R ι A hA hr E => (hresp R ι A hA hr E).2.1
            planned_growth := fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.1
            familyRooms_angular := fun _ _ _ admission Ev i => admission.1.elim fun _ h =>
              X.toFlagRawJet.chartTestRooms_of_evaluation X.nodes_pos (h.2 i) (Ev i) }, ⟨rfl,
    ?_, ?_, rfl, HEq.rfl, HEq.rfl, fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.2,
    fun h => hchart h.1 h.2⟩, ?_, rfl, fun _ _ => Iff.rfl⟩
  · exact suppliedFreeState_startRestrictions X V (fun h => h.2)
      (fun s hs => ⟨⟨s, hs⟩, rfl⟩)
  · intro R S certified R' later _ inside fits _
    exact suppliedFreeState_rebaseAtPlanWithMargins X V (fun h => h.2)
      (fun s hs => ⟨⟨s, hs⟩, rfl⟩) R S certified R' later inside fits

  · intro s
    constructor
    · rintro ⟨h, rfl⟩
      exact h.2
    · intro hs
      exact ⟨⟨s, hs⟩, rfl⟩


/-- The chart source retains its histories, restrictions, and same-domain
rebase with its planned responses. Source: 03-separation.tex:78–112;
04-calculus.tex:34–77,93–158. -/
theorem exists_packetData_with_completeSourceRetention (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    ∃ D : PacketData X.core, (D.plan = X.plan ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      D.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq D.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧
      HEq D.planned_response (suppliedFreePlannedResponse X) ∧
      (∀ R ι A hA hr E, (D.planned_response R ι A hA hr E).KeepsJoins) ∧
      ∀ h, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos
        ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        ∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
      ∀ s : PacketPathState X.core,
        (∃ h : D.availability.History, D.availability.state h = s) ↔
          PlannedFreeStateWithRooms X s := by
  obtain ⟨D, ⟨plan, start, rebase, metadata⟩, histories, _, _⟩ :=
    exists_packetData_with_certifiedSourceRetention X W
  exact ⟨D, ⟨plan, start, rebase.toPlannedRebase.sidePower.domains, metadata⟩, histories⟩


/-- Choose the saturated free-state availability and its certificate when the
original packet datum is built, retaining restrictions and same-domain rebase
for that literal source. There is one set of constants per finite request;
return starts may depend on the individual member.
Source: 02-flags.tex:288–407; 03-separation.tex:78–112,1211–1299,1335–1374;
04-calculus.tex:34–77,93–158,704–794. -/
theorem exists_packetData_with_sourceRetention (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    ∃ D : PacketData X.core, D.plan = X.plan ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      D.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq D.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧
      HEq D.planned_response (suppliedFreePlannedResponse X) ∧
      (∀ R ι A hA hr E, (D.planned_response R ι A hA hr E).KeepsJoins) ∧
      ∀ h, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos
        ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        ∃ R₀, (D.availability.state h).request = (X.plan R₀).working := by
  obtain ⟨D, retained, _⟩ := exists_packetData_with_completeSourceRetention X W
  exact ⟨D, retained⟩


/-- The selected original datum, before its source evidence is erased.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,93–158. -/
def suppliedFreePacketDataOf (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) : PacketData X.core :=
  (exists_packetData_with_certifiedSourceRetention X W).choose

/-- Both retained-source laws concern the production actually installed in
the selected datum. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem suppliedFreePacketDataOf_sourceRetention (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    CertifiedFamilyStartRestrictions (suppliedFreePacketDataOf X W).uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains (suppliedFreePacketDataOf X W).uniform_forward_anchors :=
  ⟨(exists_packetData_with_certifiedSourceRetention X W).choose_spec.1.2.1,
    (exists_packetData_with_certifiedSourceRetention X W).choose_spec.1.2.2.1.toPlannedRebase.sidePower.domains⟩

/-- The chart rebase with retained side powers is available for the
production installed in the selected packet datum.
Source: 03-separation.tex:91–112,413–433. -/
theorem suppliedFreePacketDataOf_rebaseSidePower (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    CertifiedFamilyRebaseSidePower (suppliedFreePacketDataOf X W).uniform_forward_anchors :=
  (exists_packetData_with_certifiedSourceRetention X W).choose_spec.1.2.2.1.toPlannedRebase.sidePower

/-- The installed production returns its successor at the later plan's
working request, with the hypotheses to call the installed response.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem suppliedFreePacketDataOf_plannedRebase (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    CertifiedPlannedFamilyRebase (suppliedFreePacketDataOf X W) :=
  (exists_packetData_with_certifiedSourceRetention X W).choose_spec.1.2.2.1.toPlannedRebase

/-- The installed chart production retains the side weight and cosine
margins on the same reply as the planned response.
Source: 02-flags.tex:581–633; 03-separation.tex:91–112,1065–1116. -/
theorem suppliedFreePacketDataOf_plannedRebaseWithMargins (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    CertifiedPlannedFamilyRebaseWithMargins (suppliedFreePacketDataOf X W) :=
  (exists_packetData_with_certifiedSourceRetention X W).choose_spec.1.2.2.1

/-- The same selected datum retains its chart plan, response rooms, actual
response and original growth constants through witness selection.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–158. -/
theorem suppliedFreePacketDataOf_chartMetadata (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    let D := suppliedFreePacketDataOf X W
    D.plan = X.plan ∧ D.uniform_forward_anchors.growthBound = X.growthBound ∧
      HEq D.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
        (T : ControlledPacketTests F b (X.plan R).working ι) =>
        ∀ i, ChartTestRooms E (T.test i)) ∧
      HEq D.planned_response (suppliedFreePlannedResponse X) ∧
      (∀ R ι A hA hr E, (D.planned_response R ι A hA hr E).KeepsJoins) ∧
      ∀ h, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos
        ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        ∃ R₀, (D.availability.state h).request = (X.plan R₀).working := by
  have h := (exists_packetData_with_certifiedSourceRetention X W).choose_spec.1
  exact ⟨h.1, h.2.2.2⟩


/-- A state belongs to the selected availability exactly when it has the
original chart source, free rules, planned request and chart rooms. This
property is retained by the same witness selection as the installed response.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,93–158. -/
theorem suppliedFreePacketDataOf_history_iff (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) (s : PacketPathState X.core) :
    (∃ h : (suppliedFreePacketDataOf X W).availability.History,
      (suppliedFreePacketDataOf X W).availability.state h = s) ↔
        PlannedFreeStateWithRooms X s :=
  (exists_packetData_with_certifiedSourceRetention X W).choose_spec.2.1 s

/-- The certificate of the installed forward production reads the growth
and later-order chart bounds of the given family at its own request.
Source: 03-separation.tex:91–112,1211–1299,1335–1374. -/
theorem suppliedFreePacketDataOf_forward_certificate (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    let D := suppliedFreePacketDataOf X W
    D.uniform_forward_anchors.rateConstant = 2 ∧
      ∀ (R : PacketRequest m n k b)
        (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R),
        D.uniform_forward_anchors.certified R S ↔
          S.LabelGrowth D.uniform_forward_anchors.growthBound ∧ ChartFamilyStarts E S.family.test :=
  (exists_packetData_with_certifiedSourceRetention X W).choose_spec.2.2

end Hilbert16.OneRateLayers.ChartDispersal
