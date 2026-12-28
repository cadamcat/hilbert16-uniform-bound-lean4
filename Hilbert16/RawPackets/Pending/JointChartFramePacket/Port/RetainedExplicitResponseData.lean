import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.JointFrameStateRegistration
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.CertifiedBackground
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.Pending.RegimeTargets
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.AvailabilityIngredients
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.RebaseDomains
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.StartRestrictions
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFreeForwardFamilies
import Hilbert16.Retest.FormalArray
/-! # Joint frame packet data with retained path-source laws -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Construct the datum jointly from the selected free-rule states and supplied
certified families. Preserve their same-member cut tests and member evaluations,
then their same-index rebase domains. Install exactly the supplied response.
The ordinary range and room-fit conditions remain those of the source laws;
starts may depend on each member and finite request. -/
/-- Choose the actual frame datum with its explicit response and all original
state witnesses, retaining certified angular cuts and same-index rebase domains
on that datum's own uniform forward production.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,141–158;
11-counting.tex:864–871. -/
theorem exists_packetData_of_regime_with_stateRegistration (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core)
    (resp : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (X.plan R).working ι),
      A.Covers (X.plan R).comparisons → X.familyRooms R ι A →
      ∀ Ev : ∀ i, PacketFlagEvaluation X.core (A.test i), FlagPacketResponse A Ev)
    (hresp : ∀ R ι A hA hr Ev,
      (∀ t ht, ((resp R ι A hA hr Ev).bounds.transition t ht).truncation =
        (X.plan R).truncation t ht) ∧
      (∀ l sign j t ht hmt,
        ((resp R ι A hA hr Ev).bounds.background_transition l sign j t ht hmt).truncation =
          (X.plan R).backgroundTruncation l sign j t ht hmt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A hA hr Ev).family
          (resp R ι A hA hr Ev).evaluation L (X.growthBound L)) ∧
      (resp R ι A hA hr Ev).KeepsJoins) :
    ∃ D : PacketData X.core, D.plan = X.plan ∧ HEq D.familyRooms X.familyRooms ∧
      HEq D.planned_response resp ∧
      (∀ R ι A hA hr Ev, (D.planned_response R ι A hA hr Ev).KeepsJoins) ∧ (∀ h,
      ChartFrameBackgroundEvaluation E X.regular ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        (∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
        ∀ c, ∃ Ev : PacketEvaluation (X.member c) ((D.availability.state h).family.test ()),
          Ev.lift = ((D.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E X.regular Ev) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound ∧
      Hilbert16.EliminationCenterPackages.JointFrameStateRegistration X D := by
  classical
  let Good : PacketPathState X.core → Prop := JointGood X
  have hchart : ∀ s, Good s → ChartFrameBackgroundEvaluation E X.regular (s.evaluation ()) ∧
      ChartTestRooms E (s.family.test ()) ∧ ∃ R₀, s.request = (X.plan R₀).working :=
    fun _ hs => ⟨hs.1.1.1.1.1, hs.1.2, hs.1.1.2⟩
  have hmembers := fun s (hs : Good s) c => JointGood.memberEvaluation X hs c
  have _hfree := fun s (hs : Good s) => hs.1.1.1.2
  have hnext := retainedFrame_next X
  let rate : ℝ := 2
  have hrate : 0 < rate := by norm_num [rate]
  have hsub := retainedFrame_anchorFamilies X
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
        (fun l sign ν => by rw [X.backgroundAtlas_frame]; exact Set.Subset.rfl) closedRooms
      certified_background_later := fun _ S _ Q later _ _ => backgroundLater_of_closedRooms
        (fun l sign ν => by rw [X.backgroundAtlas_frame]; exact Set.Subset.rfl) closedRooms S Q later
      forward_families := hFF
      produce := by
        intro R T
        obtain ⟨I, -, -, hIc, hB, hG, hF, hr, hs⟩ := hanchors R T
        choose s hs using hs
        exact ⟨I, hB, hG, hF, hr,
          fun L hL => X.growth _ _ I.family I.evaluation L (X.plan_growthJetOrder R)
            (X.plan_growthSideWeight R) (X.plan_coverageBox R)
            (fun q => ChartDispersal.chartTestRooms_of_heq (hs q).2.1 (hs q).2.2.1 (hchart _ (hs q).1).2.1) hIc
            (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand
            (.of_full (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand I.coverage),
          fun q => ⟨s q, (hs q).1⟩, fun q => ⟨(hs q).2.1, (hs q).2.2.1, (hs q).2.2.2,
            fun L hL => X.growth _ _ (s q).family (s q).evaluation L (hplanJet R (s q) (hs q).2.1)
              (hplanSide R (s q) (hs q).2.1) (X.request_in_coverageBox (hs q).2.1)
              (fun _ => (hchart _ (hs q).1).2.1)
              (fun _ => (hchart _ (hs q).1).1) (by
              rw [(hs q).2.1]
              exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
              (.of_full (by
                rw [(hs q).2.1]
                exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
                (.of_bounds (s q).bounds.toUniformPacketBounds))⟩⟩
      next_growth := fun h R' hr _ L hL => X.growth _ _ _ _ L
        (hnextJet h.1 h.2 R' hr) (hnextSide h.1 h.2 R' hr)
        (by
          obtain ⟨R₀, request⟩ := (hchart _ (hgood h.1 h.2 _ (hup h.1 R' hr))).2.2
          exact X.request_in_coverageBox request)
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
            (X.plan_growthSideWeight R) (X.plan_coverageBox R)
            (fun q => ChartDispersal.chartTestRooms_of_heq (hs q).2.1 (hs q).2.2.1 (hchart _ (hs q).1).2.1) hIc
            (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand
            (.of_full (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand I.coverage),
          fun q => ⟨s q, (hs q).1⟩, fun q => ⟨(hs q).2.1, (hs q).2.2.1, (hs q).2.2.2,
            fun L hL => X.growth _ _ (s q).family (s q).evaluation L (hplanJet R (s q) (hs q).2.1)
              (hplanSide R (s q) (hs q).2.1) (X.request_in_coverageBox (hs q).2.1)
              (fun _ => (hchart _ (hs q).1).2.1)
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
            familyRooms := X.familyRooms
            carrier := X.carrier
            familyReserve := X.familyReserve
            familyReserve_nonnegative := X.familyReserve_nonnegative
            familyRooms_angular := X.familyRooms_angular
            planned_response := fun R ι A hA hr E => resp R ι A hA hr E
            planned_transition := fun R ι A hA hr E => (hresp R ι A hA hr E).1
            planned_background := fun R ι A hA hr E => (hresp R ι A hA hr E).2.1
            planned_growth := fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.1 }, rfl, HEq.rfl, HEq.rfl,
    (fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.2),
    (fun h => ⟨(hchart h.1 h.2).1, (hchart h.1 h.2).2.1, (hchart h.1 h.2).2.2,
      hmembers h.1 h.2⟩), ?_, ?_, ?_, ?_⟩
  · exact retainedFrame_startRestrictions X V (fun h => h.2)
      (fun s hs => ⟨⟨s, hs⟩, rfl⟩)
  · intro R S certified R' later _ inside fits _
    exact retainedFrame_rebaseWithDomains X V (fun h => h.2)
      (fun s hs => ⟨⟨s, hs⟩, rfl⟩) R S certified R' later inside fits

  · intro h L hL
    obtain ⟨R₀, hR₀⟩ := (hchart h.1 h.2).2.2
    exact X.growth _ Unit h.1.family h.1.evaluation L
      (hplanJet R₀ h.1 hR₀) (hplanSide R₀ h.1 hR₀) (X.request_in_coverageBox hR₀)
      (fun _ => (hchart h.1 h.2).2.1) (fun _ => (hchart h.1 h.2).1)
      hL.growthDemand (.of_full hL.growthDemand (.of_bounds h.1.bounds.toUniformPacketBounds))
  · intro s
    constructor
    · rintro ⟨h, rfl⟩
      exact h.2
    · intro hs
      exact ⟨⟨s, hs⟩, rfl⟩

/-- Keep the selected explicit response and growth bound together with all
history growth estimates and both original source laws.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,141–158. -/
theorem exists_packetData_of_regime_with_response_and_sourceRetention_and_historyGrowth (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core)
    (resp : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (X.plan R).working ι),
      A.Covers (X.plan R).comparisons → X.familyRooms R ι A →
      ∀ Ev : ∀ i, PacketFlagEvaluation X.core (A.test i), FlagPacketResponse A Ev)
    (hresp : ∀ R ι A hA hr Ev,
      (∀ t ht, ((resp R ι A hA hr Ev).bounds.transition t ht).truncation =
        (X.plan R).truncation t ht) ∧
      (∀ l sign j t ht hmt,
        ((resp R ι A hA hr Ev).bounds.background_transition l sign j t ht hmt).truncation =
          (X.plan R).backgroundTruncation l sign j t ht hmt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A hA hr Ev).family
          (resp R ι A hA hr Ev).evaluation L (X.growthBound L)) ∧
      (resp R ι A hA hr Ev).KeepsJoins) :
    ∃ D : PacketData X.core, D.plan = X.plan ∧ HEq D.familyRooms X.familyRooms ∧
      HEq D.planned_response resp ∧
      (∀ R ι A hA hr Ev, (D.planned_response R ι A hA hr Ev).KeepsJoins) ∧ (∀ h,
      ChartFrameBackgroundEvaluation E X.regular ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        (∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
        ∀ c, ∃ Ev : PacketEvaluation (X.member c) ((D.availability.state h).family.test ()),
          Ev.lift = ((D.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E X.regular Ev) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      D.uniform_forward_anchors.growthBound = X.growthBound ∧
      ∀ (h : D.availability.History) (L : PacketRequest m n k b),
        L.Refines (D.availability.state h).request →
          PacketLabelGrowth (D.availability.state h).family
            (D.availability.state h).evaluation L (D.uniform_forward_anchors.growthBound L) := by
  classical
  let Good : PacketPathState X.core → Prop := JointGood X
  have hchart : ∀ s, Good s → ChartFrameBackgroundEvaluation E X.regular (s.evaluation ()) ∧
      ChartTestRooms E (s.family.test ()) ∧ ∃ R₀, s.request = (X.plan R₀).working :=
    fun _ hs => ⟨hs.1.1.1.1.1, hs.1.2, hs.1.1.2⟩
  have hmembers := fun s (hs : Good s) c => JointGood.memberEvaluation X hs c
  have _hfree := fun s (hs : Good s) => hs.1.1.1.2
  have hnext := retainedFrame_next X
  let rate : ℝ := 2
  have hrate : 0 < rate := by norm_num [rate]
  have hsub := retainedFrame_anchorFamilies X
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
        (fun l sign ν => by rw [X.backgroundAtlas_frame]; exact Set.Subset.rfl) closedRooms
      certified_background_later := fun _ S _ Q later _ _ => backgroundLater_of_closedRooms
        (fun l sign ν => by rw [X.backgroundAtlas_frame]; exact Set.Subset.rfl) closedRooms S Q later
      forward_families := hFF
      produce := by
        intro R T
        obtain ⟨I, -, -, hIc, hB, hG, hF, hr, hs⟩ := hanchors R T
        choose s hs using hs
        exact ⟨I, hB, hG, hF, hr,
          fun L hL => X.growth _ _ I.family I.evaluation L (X.plan_growthJetOrder R)
            (X.plan_growthSideWeight R) (X.plan_coverageBox R)
            (fun q => ChartDispersal.chartTestRooms_of_heq (hs q).2.1 (hs q).2.2.1 (hchart _ (hs q).1).2.1) hIc
            (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand
            (.of_full (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand I.coverage),
          fun q => ⟨s q, (hs q).1⟩, fun q => ⟨(hs q).2.1, (hs q).2.2.1, (hs q).2.2.2,
            fun L hL => X.growth _ _ (s q).family (s q).evaluation L (hplanJet R (s q) (hs q).2.1)
              (hplanSide R (s q) (hs q).2.1) (X.request_in_coverageBox (hs q).2.1)
              (fun _ => (hchart _ (hs q).1).2.1)
              (fun _ => (hchart _ (hs q).1).1) (by
              rw [(hs q).2.1]
              exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
              (.of_full (by
                rw [(hs q).2.1]
                exact (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand)
                (.of_bounds (s q).bounds.toUniformPacketBounds))⟩⟩
      next_growth := fun h R' hr _ L hL => X.growth _ _ _ _ L
        (hnextJet h.1 h.2 R' hr) (hnextSide h.1 h.2 R' hr)
        (by
          obtain ⟨R₀, request⟩ := (hchart _ (hgood h.1 h.2 _ (hup h.1 R' hr))).2.2
          exact X.request_in_coverageBox request)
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
            (X.plan_growthSideWeight R) (X.plan_coverageBox R)
            (fun q => ChartDispersal.chartTestRooms_of_heq (hs q).2.1 (hs q).2.2.1 (hchart _ (hs q).1).2.1) hIc
            (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand
            (.of_full (packetRequest_refines_trans hL.refines (X.plan R).refines).growthDemand I.coverage),
          fun q => ⟨s q, (hs q).1⟩, fun q => ⟨(hs q).2.1, (hs q).2.2.1, (hs q).2.2.2,
            fun L hL => X.growth _ _ (s q).family (s q).evaluation L (hplanJet R (s q) (hs q).2.1)
              (hplanSide R (s q) (hs q).2.1) (X.request_in_coverageBox (hs q).2.1)
              (fun _ => (hchart _ (hs q).1).2.1)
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
            familyRooms := X.familyRooms
            carrier := X.carrier
            familyReserve := X.familyReserve
            familyReserve_nonnegative := X.familyReserve_nonnegative
            familyRooms_angular := X.familyRooms_angular
            planned_response := fun R ι A hA hr E => resp R ι A hA hr E
            planned_transition := fun R ι A hA hr E => (hresp R ι A hA hr E).1
            planned_background := fun R ι A hA hr E => (hresp R ι A hA hr E).2.1
            planned_growth := fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.1 }, rfl, HEq.rfl, HEq.rfl,
    (fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.2),
    (fun h => ⟨(hchart h.1 h.2).1, (hchart h.1 h.2).2.1, (hchart h.1 h.2).2.2,
      hmembers h.1 h.2⟩), ?_, ?_, rfl, ?_⟩
  · exact retainedFrame_startRestrictions X V (fun h => h.2)
      (fun s hs => ⟨⟨s, hs⟩, rfl⟩)
  · intro R S certified R' later _ inside fits _
    exact retainedFrame_rebaseWithDomains X V (fun h => h.2)
      (fun s hs => ⟨⟨s, hs⟩, rfl⟩) R S certified R' later inside fits
  · intro h L hL
    change PacketLabelGrowth h.1.family h.1.evaluation L (X.growthBound L)
    obtain ⟨hbg, hrooms, R₀, hR₀⟩ := hchart h.1 h.2
    exact X.growth _ _ h.1.family h.1.evaluation L
      (hplanJet R₀ _ hR₀) (hplanSide R₀ _ hR₀) (X.request_in_coverageBox hR₀)
      (fun _ => hrooms) (fun _ => hbg) hL.growthDemand (.of_full hL.growthDemand (.of_bounds h.1.bounds.toUniformPacketBounds))

/-- Retain growth while projecting the complete registration receipt.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–158. -/
theorem exists_packetData_of_regime_with_response_and_growthRetention (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core)
    (resp : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (X.plan R).working ι),
      A.Covers (X.plan R).comparisons → X.familyRooms R ι A →
      ∀ Ev : ∀ i, PacketFlagEvaluation X.core (A.test i), FlagPacketResponse A Ev)
    (hresp : ∀ R ι A hA hr Ev,
      (∀ t ht, ((resp R ι A hA hr Ev).bounds.transition t ht).truncation =
        (X.plan R).truncation t ht) ∧
      (∀ l sign j t ht hmt,
        ((resp R ι A hA hr Ev).bounds.background_transition l sign j t ht hmt).truncation =
          (X.plan R).backgroundTruncation l sign j t ht hmt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A hA hr Ev).family
          (resp R ι A hA hr Ev).evaluation L (X.growthBound L)) ∧
      (resp R ι A hA hr Ev).KeepsJoins) :
    ∃ D : PacketData X.core, D.plan = X.plan ∧ HEq D.familyRooms X.familyRooms ∧
      HEq D.planned_response resp ∧
      (∀ R ι A hA hr Ev, (D.planned_response R ι A hA hr Ev).KeepsJoins) ∧ (∀ h,
      ChartFrameBackgroundEvaluation E X.regular ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        (∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
        ∀ c, ∃ Ev : PacketEvaluation (X.member c) ((D.availability.state h).family.test ()),
          Ev.lift = ((D.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E X.regular Ev) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound := by
  obtain ⟨D, plan, rooms, response, keeps, states, cuts, rebase, growth, _⟩ :=
    exists_packetData_of_regime_with_stateRegistration X W resp hresp
  exact ⟨D, plan, rooms, response, keeps, states, cuts, rebase, growth⟩

/-- Retain the original source laws while forgetting the state growth receipt.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–304. -/
theorem exists_packetData_of_regime_with_response_and_sourceRetention (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core)
    (resp : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (X.plan R).working ι),
      A.Covers (X.plan R).comparisons → X.familyRooms R ι A →
      ∀ Ev : ∀ i, PacketFlagEvaluation X.core (A.test i), FlagPacketResponse A Ev)
    (hresp : ∀ R ι A hA hr Ev,
      (∀ t ht, ((resp R ι A hA hr Ev).bounds.transition t ht).truncation =
        (X.plan R).truncation t ht) ∧
      (∀ l sign j t ht hmt,
        ((resp R ι A hA hr Ev).bounds.background_transition l sign j t ht hmt).truncation =
          (X.plan R).backgroundTruncation l sign j t ht hmt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth (resp R ι A hA hr Ev).family
          (resp R ι A hA hr Ev).evaluation L (X.growthBound L)) ∧
      (resp R ι A hA hr Ev).KeepsJoins) :
    ∃ D : PacketData X.core, D.plan = X.plan ∧ HEq D.familyRooms X.familyRooms ∧
      HEq D.planned_response resp ∧
      (∀ R ι A hA hr Ev, (D.planned_response R ι A hA hr Ev).KeepsJoins) ∧ (∀ h,
      ChartFrameBackgroundEvaluation E X.regular ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        (∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
        ∀ c, ∃ Ev : PacketEvaluation (X.member c) ((D.availability.state h).family.test ()),
          Ev.lift = ((D.availability.state h).evaluation ()).lift ∧
            ChartFrameBackgroundEvaluation E X.regular Ev) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors := by
  obtain ⟨D, plan, rooms, response, keeps, states, cuts, rebase, _⟩ :=
    exists_packetData_of_regime_with_response_and_growthRetention X W resp hresp
  exact ⟨D, plan, rooms, response, keeps, states, cuts, rebase⟩

end Hilbert16.RawPackets.FrameDispersal
