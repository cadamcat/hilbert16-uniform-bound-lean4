import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Sources.CoupledGrowthPropagation
import Hilbert16.Blueprint.FlagCalculus.Sources.CoupledHolomorphicProxies
import Hilbert16.Blueprint.FlagCalculus.Sources.SeparationSourceEnvelope
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ControlledTerminalAssembly
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFold
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateIsolation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinatePaths
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateRooms
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeRootFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalPieces
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalRecordGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalRecords
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalScalar
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProbeAssembly
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RootRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalComparisonGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalControl
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalGeometryFields
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalMemberCosts
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalNormalizedBound
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalNormalizedCollar
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalNormalizedCorrection
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalNormalizedSources
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalWindowPlacement
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.RateDefects
/-!
# Common ordinary probes along finite first-leaf chains

The actual finite histories are selected jointly with common bounds for the
fixed calculation and individual later returns to smaller ordinary rooms.
Source: 03-separation.tex:1128–1166,1198–1209,1288–1299,1335–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem separation_first_leaf_probe_families_proof (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν) :
    ∃ V : PacketPathSupply C D, Nonempty (FirstLeafProbeSupply V ν) := by
  obtain ⟨r, hr, coefficient_room, earlier_room, background_room⟩ :=
    exists_terminal_coefficient_room C ν first
  obtain ⟨ρ, hρ, hρr, item_room⟩ :=
    first_leaf_item_radius C (exponentCoordinates m ν) r hr
  let K : Set (ComplexSpace n) := Metric.closedBall (fun j => (b j : ℂ)) ρ
  refine first_leaf_probe_supply_of_controlled_chains D ν K (isCompact_closedBall _ _)
    (Metric.closedBall_mem_nhds _ hρ) ?_
  intro R S certified no_joins anchored lead lead_far room
  have items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν),
      closure R.ordinary.larger ⊆ U := fun U hU =>
    (closure_minimal room Metric.isClosed_closedBall).trans (item_room U hU)
  obtain ⟨R', shift, S', G, Q, shift_nonnegative, root_refines, extension,
    fits, joins, window, exact_states, floor, successor, expressions, clock,
    phase, certificate, growth, offset, next_items⟩ :=
    probe_native_root_family C D ν R S certified no_joins anchored items
  obtain ⟨P, common_controls⟩ := probe_selected_coupled_family S' exact_states G Q (by
    intro j hj
    rw [joins] at hj
    simp at hj)
  let initial : ProbeCoordinateFamily D ν C.firstBand :=
    ⟨R', S', G, Q, P, shift, certificate, exact_states, floor, phase,
      (by intro j hj; rw [joins] at hj; simp at hj), window,
      next_items, (fun _ h => root_refines.1 (Finset.mem_union_right _ h)), clock, offset, fun q =>
        ⟨(common_controls q).1, (common_controls q).2.1, (common_controls q).2.2.1⟩⟩
  obtain ⟨coordinateFamilies, coordinateRoot, coordinateSteps⟩ :=
    exists_probe_coordinate_chain ν first initial
  have coordinateExtension : LaterRequestExtension R (coordinateFamilies C.firstBand).request := by
    rw [coordinateRoot]
    exact extension
  have coordinateLinks : ∀ q,
      SamePacketPath (S.family.test q) ((coordinateFamilies C.firstBand).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((coordinateFamilies C.firstBand).family.family.test q).workingAnchor ∧
      ((coordinateFamilies C.firstBand).family.evaluation q).lift = (S.evaluation q).lift := by
    intro q
    rw [coordinateRoot]
    change SamePacketPath (S.family.test q) (S'.family.test q) ∧
      (S.family.test q).workingAnchor ≤ (S'.family.test q).workingAnchor ∧
      (S'.evaluation q).lift = (S.evaluation q).lift
    refine ⟨(successor q).1, ?_, (successor q).2.2.1⟩
    rw [(successor q).2.1]
    exact le_add_of_nonneg_right shift_nonnegative
  have coordinateRoom : (coordinateFamilies C.firstBand).request.ordinary.larger ⊆ K := by
    rw [coordinateRoot]
    change R'.ordinary.larger ⊆ K
    rcases extension.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
    exact hlarge.trans room
  have coordinateRooms := probe_coordinate_room_subset coordinateFamilies coordinateSteps coordinateRoom
  rcases (coordinateFamilies (packetLastBand C)).valid with
    ⟨lastCertificate, _, _, _, lastJoins, _, lastItems, lastAnnounced, lastClock, lastAnchor, lastSelected⟩
  obtain ⟨terminalR, terminalShift, terminalS, terminalShift_nonnegative,
    terminalRefines, terminalExtension, terminalFits, terminalJoins, terminalWindow,
    terminalExact, terminalFloor, terminalSuccessor, terminalExpressions,
    terminalClock, terminalPhase, terminalCertificate, terminalGrowth,
    terminalAnchor, terminalItems, terminalPieces, terminalRegular, terminalCentral,
    terminalSourceThreshold, terminalSourceGate, terminalSourceAbove,
    terminalSourceConstant, terminalSourceConstant_positive, terminalSources⟩ :=
    probe_native_terminal_pieces C D (exponentCoordinates m ν)
    (coordinateFamilies (packetLastBand C)).family lastCertificate (packetLastBand C)
    (exponentCoordinates m ν (packetLastBand C))
    lastJoins (Or.inl rfl)
    (coordinateFamilies (packetLastBand C)).control lastItems lastAnnounced
    (coordinateFamilies (packetLastBand C)).offset lastAnchor
  obtain ⟨terminalG, terminalQ, terminalP, terminalConstant, terminalFar,
      terminalSelected, terminalLoss, terminalPieceIdentity⟩ :=
    probe_terminal_control (coordinateFamilies (packetLastBand C)).family terminalS
      (coordinateFamilies (packetLastBand C)).control terminalExact terminalFloor
      terminalRefines terminalExtension lastJoins terminalJoins terminalWindow terminalShift
      terminalShift_nonnegative terminalSuccessor terminalExpressions terminalPhase
      terminalClock ((coordinateFamilies (packetLastBand C)).offset + terminalShift)
      terminalAnchor terminalPieces
  have terminalRoom : terminalR.ordinary.larger ⊆
      Metric.closedBall (fun j => (b j : ℂ)) r := by
    rcases terminalExtension.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
    exact hlarge.trans ((coordinateRooms (packetLastBand C)).trans
      (Metric.closedBall_subset_closedBall hρr))
  obtain ⟨terminalEvaluation, terminalEvaluationScalar, terminalIsolationThreshold,
      terminalIsolationGate, terminalPacketReady, terminalIsolationConstant, terminalIsolationPrecision,
      terminalIsolationConstant_positive, terminalIsolationPrecision_positive,
      terminalIsolationEstimate⟩ :=
    probe_native_terminal_scalar terminalS terminalG.bounds (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)
      (fun sign => terminalQ.raw_labels sign (packetLastBand C) le_rfl)
      (fun sign => terminalRefines.2.2.2.1 _
        (probeTerminalRequest_contains C (exponentCoordinates m ν)
          (coordinateFamilies (packetLastBand C)).request (packetLastBand C)
          (exponentCoordinates m ν (packetLastBand C)) sign).2.1)
      (fun sign => terminalRefines.2.2.2.2.2.2.1 _
        (probeTerminalRequest_contains C (exponentCoordinates m ν)
          (coordinateFamilies (packetLastBand C)).request (packetLastBand C)
          (exponentCoordinates m ν (packetLastBand C)) sign).2.2)
      (Metric.closedBall (fun j => (b j : ℂ)) r) (isCompact_closedBall _ _)
      terminalRoom coefficient_room earlier_room
  obtain ⟨terminalLastFree, terminalLastFree_eq⟩ :=
    Hilbert16.PackageProofs.TerminalIsolation.terminalLevel_free F (packetLastBand C) (packetLastBand_last C)
  have terminalCoefficientDomains : ∀ sign,
      Metric.closedBall (fun j => (b j : ℂ)) r ⊆
        (C.coefficient sign (Function.update (exponentCoordinates m ν) (packetLastBand C)
          (exponentCoordinates m ν (packetLastBand C)))).domain := by
    intro sign
    have hupper := le_max_right (0 : ℝ) (childBudget (exponentCoordinates m ν (packetLastBand C)))
    dsimp [childBudget] at hupper
    exact coefficient_room sign _ (Or.inl rfl) (by
      dsimp [childBudget]
      linarith [le_max_left (exponentCoordinates m ν (packetLastBand C)) 0])
  obtain ⟨terminalCollarBound, terminalCollarBound_positive, terminalCollarEstimate⟩ :=
    probe_terminal_normalized_collar terminalG
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) terminalLastFree_eq
      terminalEvaluation terminalEvaluationScalar
      (Metric.closedBall (fun j => (b j : ℂ)) r) (isCompact_closedBall _ _)
      terminalRoom terminalCoefficientDomains terminalIsolationThreshold terminalIsolationConstant
      terminalIsolationPrecision terminalIsolationConstant_positive terminalIsolationPrecision_positive terminalPacketReady
      (fun q sign z hz hready => terminalIsolationEstimate q sign z hz hready [] terminalQ.zeroth)
  let terminalRestrictedG := Hilbert16.PackageProofs.TerminalIsolation.coupledFamilySourceRestriction terminalG
  let terminalRestrictedQ := Hilbert16.PackageProofs.TerminalIsolation.coupledControlSourceRestriction terminalQ
  let terminalRestrictedP := probeSelectedFamilySourceRestriction terminalP
  obtain ⟨terminalNormalizedFar, terminalEnvelope, terminalSourceOffset,
      terminalEnvelope_positive, terminalSourceOffset_nonnegative, terminalNormalizedReady,
      terminalNormalizedBaseReady, terminalNormalizedSource, terminalNormalizedProduct,
      terminalNormalizedSourceData, terminalNormalizedSourceBounds, terminalNormalizedDefect,
      terminalNormalizedEnvelope⟩ :=
    probe_terminal_normalized_sources terminalS terminalFloor terminalG terminalQ
      (packetLastBand_last C) terminalLastFree_eq (exponentCoordinates m ν (packetLastBand C))
  obtain ⟨terminalCorrectionConstant, terminalCorrectionFloor,
      terminalCorrectionConstant_positive, terminalCorrections⟩ :=
    probe_terminal_normalized_correction terminalRestrictedG terminalRestrictedQ terminalLastFree
      (exponentCoordinates m ν (packetLastBand C)) terminalNormalizedFar terminalEnvelope
      terminalSourceOffset terminalEnvelope_positive terminalSourceOffset_nonnegative
      terminalNormalizedReady terminalNormalizedEnvelope
  obtain ⟨terminalSourceEnvelope⟩ :=
    Packages.separation_source_envelope terminalRestrictedG terminalRestrictedQ
  obtain ⟨terminalProxy⟩ :=
    coupled_holomorphic_proxies terminalRestrictedG terminalRestrictedQ terminalSourceEnvelope
  obtain ⟨terminalRaw⟩ :=
    (coupled_growth_propagation terminalRestrictedG terminalRestrictedQ terminalProxy).1
  obtain ⟨terminalDomainBound, terminalDomainOffset, terminalDomainFloor,
      terminalDomainBound_positive, terminalDomainOffset_nonnegative, terminalDomainEstimates⟩ :=
    probe_terminal_normalized_bound terminalS terminalFloor terminalRestrictedG terminalRestrictedQ
      terminalRaw (packetLastBand_last C) terminalLastFree terminalLastFree_eq
      (exponentCoordinates m ν (packetLastBand C)) terminalIsolationThreshold terminalIsolationGate
      terminalCollarBound terminalSourceOffset terminalCorrectionFloor
      terminalCollarBound_positive terminalSourceOffset_nonnegative terminalCollarEstimate
      (fun q cut hcut hfloor hw =>
        ⟨(terminalCorrections q cut hcut hfloor hw).2.2.1,
          (terminalCorrections q cut hcut hfloor hw).2.2.2.2.1⟩)
  let terminalEarlier := fun q => probe_first_terminal_earlier_zero first
    ((coordinateFamilies (packetLastBand C)).selected.selected q)
  obtain ⟨terminalRecordP, terminalRecords, terminalRecordConstant, terminalRecordPrecision,
      terminalRecordOffset, terminalRecordFloor, terminalRecordConstant_positive,
      terminalRecordPrecision_positive, terminalRecordOffset_nonnegative, terminalRecordCompleteData⟩ :=
    probe_native_terminal_records_with_geometry (coordinateFamilies (packetLastBand C)).family terminalS
      (coordinateFamilies (packetLastBand C)).selected terminalRestrictedG terminalRestrictedQ
      terminalExact terminalFloor terminalShift terminalShift_nonnegative terminalSuccessor
      terminalExtension (by intro j hj; rw [terminalJoins] at hj; exact lastJoins j hj)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) terminalEarlier
      terminalLastFree terminalLastFree_eq
      (fun sign => terminalRoom.trans (terminalCoefficientDomains sign))
      (fun t ht sign z hz => earlier_room t ht sign z (terminalRoom hz))
      terminalIsolationThreshold terminalIsolationGate terminalIsolationConstant terminalIsolationPrecision
      terminalIsolationConstant_positive terminalIsolationPrecision_positive terminalEvaluation terminalIsolationEstimate
      terminalNormalizedFar terminalSourceOffset terminalNormalizedReady terminalNormalizedSource
      terminalNormalizedProduct (fun q sign j => (terminalNormalizedSourceData q sign j).1)
      (fun q sign j => (terminalNormalizedSourceData q sign j).2.1)
      (fun q sign j => ⟨(terminalNormalizedSourceBounds q sign j).1,
        (terminalNormalizedSourceBounds q sign j).2.2⟩) terminalNormalizedDefect
      terminalDomainBound terminalDomainOffset terminalDomainFloor terminalDomainOffset_nonnegative
      (fun q sign z hz hu => (terminalDomainEstimates q).2.2 sign z hz hu)
  have terminalRecordData := fun q => (terminalRecordCompleteData q).1
  have terminalRecordNarrowing := fun q => (terminalRecordCompleteData q).2.1
  have terminalRecordRequest (q : ℕ) : (terminalRecords q).next.request = terminalR := by
    rw [(terminalRecordData q).1]
    exact terminalRecordP.request q
  have terminalRecordTests (q : ℕ) : HEq (terminalRecords q).next.test (terminalS.family.test q) := by
    rw [(terminalRecordData q).1]
    exact terminalRecordP.tests q
  have terminalGeometryFields (q : ℕ) :=
    probe_terminal_geometry_fields (terminalRecords q).next.test (terminalS.family.test q)
      (terminalRecordRequest q) (terminalRecordTests q) (packetLastBand C) (packetLastBand_last C)
      (terminalRecords q).narrowing (terminalRecordNarrowing q)
  have terminalMemberCosts (q : ℕ) :=
    probe_terminal_member_costs terminalS terminalExact terminalRestrictedG terminalSourceEnvelope q
      (terminalRecords q).next
      (by rw [(terminalRecordData q).1]; exact (terminalRecordData q).2.2.2.2.1)
      (by rw [(terminalRecordData q).1]; exact (terminalRecordData q).2.2.2.2.2.1)
  obtain ⟨controlledChains, controlledNodes, controlledTerminal, controlledConstants⟩ :=
    probe_coordinate_chain_isolations_with_terminal first S coordinateFamilies coordinateSteps
      coordinateExtension coordinateLinks terminalEarlier terminalRecords
      (fun q => (terminalRecordCompleteData q).2.2)
  have terminalSeedLinks := probe_coordinate_family_links S coordinateFamilies coordinateSteps coordinateLinks
  have terminalSeedSame : ∀ q, SamePacketPath (S.family.test q) (terminalS.family.test q) :=
    fun q => probe_same_path_trans (terminalSeedLinks (packetLastBand C) q).1
      (terminalSuccessor q).1
  have terminalPathAnchor : ∀ q,
      (terminalS.family.test q).path.anchor = (S.family.test q).workingAnchor :=
    fun q => (terminalSeedSame q).2.2.2.2.1.symm.trans (anchored q)
  obtain ⟨terminalCostOffset, terminalCostOffset_nonnegative, terminalCostReady⟩ :=
    probe_selected_forward_ready terminalS terminalFloor
      terminalSourceEnvelope.far.threshold terminalSourceEnvelope.far.expressions
  obtain ⟨comparisonTail, comparisonAnchorsFar, comparisonPlacement⟩ :=
    probe_selected_window_placement terminalS (fun q => (S.family.test q).workingAnchor)
      S.anchors_far terminalPathAnchor
      ((coordinateFamilies (packetLastBand C)).offset + terminalShift) terminalAnchor lead lead_far
      (max terminalRecordOffset terminalCostOffset) terminalRecordFloor 3
  let comparisonAnchor := fun q =>
    (S.family.test (q + comparisonTail)).workingAnchor + lead (q + comparisonTail)
  let comparisonLeft := fun q => comparisonAnchor q - 3
  have comparisonRecordLeft : ∀ q, (terminalRecords (q + comparisonTail)).left < comparisonLeft q := by
    intro q
    rw [(terminalRecordData (q + comparisonTail)).2.2.2.1]
    exact (max_le_max (add_le_add le_rfl (le_max_left terminalRecordOffset terminalCostOffset))
      le_rfl).trans_lt (comparisonPlacement q)
  have comparisonSourceReady : ∀ q u, comparisonLeft q < u →
      terminalSourceEnvelope.far.threshold.Ready (terminalS.family.test (q + comparisonTail)).path u := by
    intro q u hu
    apply terminalCostReady (q + comparisonTail) u
    have hcost := (add_le_add (le_refl (terminalS.family.test (q + comparisonTail)).geometry.commonStart)
      (le_max_right terminalRecordOffset terminalCostOffset)).trans (le_max_left _ terminalRecordFloor)
    exact (hcost.trans_lt (comparisonPlacement q)).le.trans hu.le
  have comparisonWindowRoom : ∀ q, comparisonLeft q + 2 ≤ comparisonAnchor q := by
    intro q
    dsimp [comparisonLeft]
    linarith
  have terminalCompactRoom : terminalR.ordinary.larger ⊆ K := by
    rcases terminalExtension.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
    exact hlarge.trans (coordinateRooms (packetLastBand C))
  let comparisonFamily := probeControlledTerminalFamily terminalS terminalExact terminalRestrictedG
    terminalSourceEnvelope terminalRecordP
    (fun q => (coordinateFamilies (packetLastBand C)).selected.selected q)
    terminalEarlier terminalRecords (fun q => (terminalRecordData q).1)
    (fun q => (terminalRecordData q).2.2.2.2.1)
    (fun q => (terminalRecordData q).2.2.2.2.2.1) terminalRecordNarrowing
    terminalRecordConstant terminalRecordPrecision terminalRecordConstant_positive terminalRecordPrecision_positive
    (fun q => (terminalRecordData q).2.1) (fun q => (terminalRecordData q).2.2.1)
    (fun q => q + comparisonTail) comparisonAnchor comparisonAnchorsFar
    comparisonRecordLeft comparisonSourceReady K (isCompact_closedBall _ _) terminalCompactRoom
    (fun sign => (Metric.closedBall_subset_closedBall hρr).trans (terminalCoefficientDomains sign))
  refine ⟨comparisonTail, (fun q => controlledChains (q + comparisonTail)), comparisonFamily,
    ?_, ?_, (fun _ => rfl), rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    exact (controlledNodes (q + comparisonTail) (packetLastBand C)).symm
  · intro q
    exact (controlledTerminal (q + comparisonTail)).symm
  · intro q
    change SamePacketPath (S.family.test (q + comparisonTail)) (terminalRecords (q + comparisonTail)).next.test
    exact probe_same_path_trans (terminalSeedSame (q + comparisonTail))
      (probe_same_path_symm (probe_same_path_of_heq (terminalRecordRequest (q + comparisonTail))
        (terminalRecordTests (q + comparisonTail))))
  · intro q
    change ((terminalRecords (q + comparisonTail)).next.evaluation ()).lift = (S.evaluation (q + comparisonTail)).lift
    rw [(terminalRecordData (q + comparisonTail)).1]
    exact (terminalRecordP.lifts (q + comparisonTail)).trans
      ((terminalSuccessor (q + comparisonTail)).2.2.1.trans
        (terminalSeedLinks (packetLastBand C) (q + comparisonTail)).2.2)
  · intro q
    change (comparisonAnchor q : ℂ) ∈ coupledInterior (terminalRecords (q + comparisonTail)).next.test.geometry
      true C.firstBand (packetLastBand C)
    apply probe_root_ray_mem_interior _ _ _ C.firstBand_zero true
    rw [(terminalGeometryFields (q + comparisonTail)).2.1]
    have hleft := comparisonRecordLeft q
    have hstart : (terminalS.family.test (q + comparisonTail)).geometry.commonStart ≤
        (terminalRecords (q + comparisonTail)).left := by
      rw [(terminalRecordData (q + comparisonTail)).2.2.2.1]
      exact (le_add_of_nonneg_right terminalRecordOffset_nonnegative).trans (le_max_left _ _)
    dsimp [comparisonLeft] at hleft
    linarith
  · intro q
    change (comparisonAnchor q : ℂ) ∈ terminalCoupledDomain
      (terminalRecords (q + comparisonTail)).narrowing.geometry true (packetLastBand C)
    apply (terminalRecords (q + comparisonTail)).ray_covered true
    have hleft := comparisonRecordLeft q
    dsimp [comparisonLeft] at hleft
    linarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
