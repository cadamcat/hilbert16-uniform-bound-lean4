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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRoomsOfEvaluation
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedBackground
import Hilbert16.OneRateLayers.PathSupply.Pending.PathSupplyFreeRules
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.Pending.RegimeTargets
import Hilbert16.RequestRooms.AngularRooms
/-! # Packet constructions from the chart path supply -/

noncomputable section
namespace Hilbert16.OneRateLayers
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

namespace ChartDispersal

/-- Path supply of a chart dispersal: a class of selected finite states
(chart background evaluations on tests with the chart rooms, at planned
requests) closed under continuation to later requests on the same path, with the old lifts and
joins and an anchor moved to the right, and, through every saturated target
sequence of every planned request, controlled independent tests with
differentiated bounds on that same family, common angular controls, uniform
forward thresholds and selected states. The tests are the explicit flag paths
through the anchors with ordinary interpolants, their angular geometry and the
chart determinations (frozen path, estimate and contour packages of
`Blueprint/FlagCalculus/Paths.lean`), evaluated by the coverage and narrowed by
the anchored responses. Every availability whose states are exactly the selected
states has, at the rate constant, controlled successor families for later
requests keeping the ordinary room (for every common shift of the working
anchors, the successor threshold listing the anchor clock), exponential ordinary
probes with a receding lead, and aimed slow families through the targets of
planned requests: explicit flag paths anchored `Λ_q` before the target time
`τ_q`, with the free-rule coefficients (uncapped gap, cap calibration `x₀`,
tower remainder) equal to their values at `τ_q` times `e^{−Λ_q}`, so that the
path passes through the target scales at `τ_q`; `Λ_q → ∞` slowly enough that
`τ_q − Λ_q → ∞` and the cap conditions at `τ_q − Λ_q − B` hold, with ordinary
interpolants centred at `τ_q` whose scale `δ_q` has `δ_q Λ_q → 0`. These family clauses are asked
along the families that a certificate chosen with them names (its families' labels grow at
`X.growthBound`): the supply certifies the families it produces and continues, whose members have
the later-order path controls of their paths from common starts (`03-separation.tex:1211–1218,
1277–1284`).
Source: `02-flags.tex:288–774`;
`03-separation.tex:78–112,1148–1166,1211–1287,1335–1374`; `04-calculus.tex:34–77,704–794`. -/
theorem exists_pathSupply (X : ChartDispersal A word array E) :
    ∃ Good : PacketPathState X.core → Prop,
      (∀ s, Good s → ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (s.evaluation ()) ∧
        ChartTestRooms E (s.family.test ()) ∧ ∃ R₀, s.request = (X.plan R₀).working) ∧
      (∀ s, Good s → FollowsFreeRules (s.family.test ()).path) ∧
      (∀ s, Good s → ∀ (R' : PacketRequest m n k b) (_ : LaterRequestExtension s.request R'),
        ∃ s', Good s' ∧ R'.Refines s'.request ∧ LaterRequestExtension s.request s'.request ∧
          s'.request.retainedJoins = R'.retainedJoins ∧
          SamePacketPath (s.family.test ()) (s'.family.test ()) ∧
          (s.family.test ()).workingAnchor ≤ (s'.family.test ()).workingAnchor ∧
          (s'.evaluation ()).lift = (s.evaluation ()).lift ∧
          (∀ sign j, j ∈ s.request.retainedJoins →
            (s'.family.test ()).geometry.epsilon j = (s.family.test ()).geometry.epsilon j ∧
            ∀ u, ((s'.family.test ()).geometry.room sign j).start < u →
              ((s.family.test ()).geometry.room sign j).start < u →
              ((s'.family.test ()).geometry.room sign j).good u =
                ((s.family.test ()).geometry.room sign j).good u) ∧
          (∀ sign j, j ∈ s.request.retainedJoins →
            ∀ z ∈ ((s'.family.test ()).geometry.room sign j).collar,
              ((s.family.test ()).geometry.room sign j).start < z.re →
                z ∈ ((s.family.test ()).geometry.room sign j).collar) ∧
          R'.collarWindowConstant ≤ s'.request.collarWindowConstant) ∧
      ∃ rateConstant : ℝ, 0 < rateConstant ∧
      (∀ V : PacketAvailability X.core X.plan, (∀ h, Good (V.state h)) →
        (∀ s, Good s → ∃ h, V.state h = s) →
          ∃ Certified : ∀ R : PacketRequest m n k b, SelectedHistoryFamily V rateConstant R → Prop,
            (∀ R S, Certified R S → S.LabelGrowth X.growthBound) ∧
            ForwardFamilyClauses V rateConstant X.growthBound Certified) ∧
      ∀ (p : ℕ) (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
        (T : PacketTargets X.core (X.plan R).working),
        (∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) →
        ∃ I : IndependentAnchorTests T (X.plan R).comparisons,
          Nonempty (OrdinaryAnchorProfileData I) ∧
          (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
          (∀ q, ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (I.evaluation q)) ∧
          Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
          Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
          (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
            (I.family.test q).path.referenceLog i u ≤
              rateConstant * (I.family.test q).path.rate i u) ∧
          ∀ q, ∃ s, Good s ∧ s.request = (X.plan R).working ∧
            HEq (s.family.test ()) (I.family.test q) ∧ (s.evaluation ()).lift = (I.evaluation q).lift := by
  exact exists_pathSupply_freeRules X

/-- Chart rooms of a test transported along an equality of requests. -/
theorem chartTestRooms_of_heq {R R' : PacketRequest m n k b} (hR : R = R')
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} (h : HEq T T') (hT : ChartTestRooms E T) :
    ChartTestRooms E T' := by
  subst hR
  cases h
  exact hT

/-- Full packet data of a chart dispersal with its plans, from a regime
witness and the path supply. Its availability states are the selected states:
chart background evaluations on tests with the chart rooms, at planned requests.
Source: `03-separation.tex:78–112`; `04-calculus.tex:141–158`. -/
theorem exists_packetData_of_regime (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) :
    ∃ D : PacketData X.core, D.plan = X.plan ∧ (∀ h,
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos ((D.availability.state h).evaluation ()) ∧
        ChartTestRooms E ((D.availability.state h).family.test ()) ∧
        ∃ R₀, (D.availability.state h).request = (X.plan R₀).working) ∧
      ∀ R ι A hA hr E, (D.planned_response R ι A hA hr E).KeepsJoins := by
  classical
  obtain ⟨Good, hchart, _hfree, hnext, rate, hrate, hfam, hsub⟩ := X.exists_pathSupply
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
  obtain ⟨Cert, hCert, hFF⟩ := hfam V (fun h => h.2) (fun s hs => ⟨⟨s, hs⟩, rfl⟩)
  let resp := fun R ι A hA hr E => Classical.choose (X.planned R ι A hA hr E)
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
              X.toFlagRawJet.chartTestRooms_of_evaluation X.nodes_pos (h.2 i) (Ev i) }, rfl,
    fun h => hchart h.1 h.2, fun R ι A hA hr E => (hresp R ι A hA hr E).2.2.2⟩

/-- A chart dispersal gives a primitive packet construction with its original array. -/
theorem exists_construction (X : ChartDispersal A word array E) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = array := by
  let Y := X.toFlagRawJet.toAtlas X.nodes_pos
  obtain ⟨W⟩ := Y.nonempty_regime
  obtain ⟨D, hD, -, -⟩ := X.exists_packetData_of_regime W
  refine ⟨{ Tag := FlagLift F
            core := X.core
            data := D
            chart_domain := Y.chart_domain
            scale_identity := Y.scale_identity
            background_identity := Y.background_identity
            reference_covered := Y.reference_covered
            actual_jet := Y.actual_jet }, X.tree_array⟩

/-- A chart dispersal gives a primitive packet construction with its array in
which every admissible column is safe. -/
theorem exists_construction_of_safe (X : ChartDispersal A word array E)
    (h : SafeResponses X.core X.plan) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = array ∧ EveryColumnSafe P := by
  let Y := X.toFlagRawJet.toAtlas X.nodes_pos
  obtain ⟨W⟩ := Y.nonempty_regime
  obtain ⟨D, hD, -, -⟩ := X.exists_packetData_of_regime W
  refine ⟨{ Tag := FlagLift F
            core := X.core
            data := D
            chart_domain := Y.chart_domain
            scale_identity := Y.scale_identity
            background_identity := Y.background_identity
            reference_covered := Y.reference_covered
            actual_jet := Y.actual_jet }, X.tree_array, ?_⟩
  change SafeResponses X.core D.plan
  rw [hD]
  exact h

end ChartDispersal

end Hilbert16.OneRateLayers
