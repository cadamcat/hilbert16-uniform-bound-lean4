import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RootRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ControlledTerminalFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactMemberEstimates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeAfterFirstMatchedCoupling
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeMatchedFirstContinuation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeRootFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedChain
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeTerminalSuccessor
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NormalizedSourceEnvelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NormalizedTerminalDomain
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NormalizedTerminalRecords
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PreparationRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RecedingProxyTargets
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RequestExtensionTrans
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootCouplingControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainCompletion
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainIsolations
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SourceRestrictedEstimates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TargetPaidIsolationAlternative
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalCouplingOnSuccessor
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalEarlierZero
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalFiniteData
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalMemberBounds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalPreparedRoot
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalWindowPlacement
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.UniformNormalizedTerminalMembers
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.CoupledGrowthPropagation
/-!
# Common terminal isolations for certified finite requests
The finite labels, ordinary room and collar choices precede the family.
Each controlled family is then continued jointly through the finite first-leaf
calculation. Later returns used only for preliminary estimates stay individual.
Source: 03-separation.tex:1128–1166,1288–1299,1335–1427.
-/
noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
/-- Jointly construct the finite chains and their terminal family from the
certified history family, preserving actual paths, lifts and target anchors.
The pointwise isolation constructor alone asserts no common constants.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427. -/
theorem first_leaf_common_terminal_families (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (construct : FirstLeafIsolationConstruction C D ν) :
    ∃ (R₀ : PacketRequest m n k b) (K : Set (ComplexSpace n)),
      (D.plan R₀).working.retainedJoins = ∅ ∧ IsCompact K ∧
      (D.plan R₀).working.ordinary.larger ⊆ K ∧
      K ⊆ (C.coefficient true (exponentCoordinates m ν)).domain ∧
      ∀ (S : SelectedHistoryFamily D.pathSupply D.uniform_forward_anchors.rateConstant
        (D.plan R₀).working),
      D.uniform_forward_anchors.certified (D.plan R₀).working S →
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
      ∀ (lead : ℕ → ℝ), (∀ q, 0 ≤ lead q) → Tendsto lead atTop atTop →
      ∃ (N : ℕ) (chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history (q + N)))
        (A : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
          (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)),
        (∀ q, A.selected q = (chain q).node (packetLastBand C)) ∧
        (∀ q, HEq (A.isolated q) (chain q).terminal) ∧
        (∀ q, A.anchor q = (S.family.test (q + N)).workingAnchor + lead (q + N)) ∧
        A.ordinaryCompact = K ∧
        (∀ q, SamePacketPath (S.family.test (q + N)) (A.isolated q).next.test) ∧
        (∀ q, ((A.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift) ∧
        (∀ q, ((A.anchor q : ℝ) : ℂ) ∈ coupledInterior (A.isolated q).next.test.geometry true
          C.firstBand (packetLastBand C)) ∧
        (∀ q, ((A.anchor q : ℝ) : ℂ) ∈
          terminalCoupledDomain (A.isolated q).narrowing.geometry true (packetLastBand C)) := by
  classical
  obtain ⟨R₀, K, hjoins, hK, hKgerm, hroom, hcoefficient, terminal_coefficients,
      earlier_coefficients, background_coefficients, item_room⟩ :=
    exists_first_leaf_preparation_room C D ν first
  refine ⟨R₀, K, hjoins, hK, hroom, hcoefficient, ?_⟩
  intro S certified anchored lead lead_nonnegative lead_far
  have items : ∀ U ∈ firstLeafItemDomains C (exponentCoordinates m ν),
      closure (D.plan R₀).working.ordinary.larger ⊆ U := fun U hU =>
    (closure_minimal hroom hK.isClosed).trans (item_room U hU)
  obtain ⟨R', shift, S', G, Q, shift_nonnegative, root_refines, extension,
      fits, joins, window, exact_states, floor, successor, expressions, clock,
      phase, certificate, growth, offset, next_items, announced⟩ :=
    first_leaf_native_root_family C D ν (D.plan R₀).working S certified hjoins anchored items
  have root_room : R'.ordinary.larger ⊆ K :=
    extension.1.2.2.2.2.2.2.2.2.2.2.2.2.1 |>.trans hroom
  obtain ⟨R'', terminal_shift, S'', terminal_shift_nonnegative, terminal_refines,
      terminal_extension, terminal_fits, terminal_joins, terminal_window,
      terminal_exact, terminal_floor, terminal_successor, terminal_expressions,
      terminal_clock, terminal_phase, terminal_certificate, terminal_growth,
      terminal_offset, terminal_room, terminal_items, coefficient_room,
      earlier_room, terminal_uses, terminal_transitions⟩ :=
    first_leaf_native_terminal_successor C D ν R' S' certificate
      (by intro j hj; rw [joins] at hj; simp at hj) shift offset K hK root_room
      terminal_coefficients earlier_coefficients ⟨next_items, announced⟩
  obtain ⟨G'', Q'', P'', histories, common_controls, common_parameters, common_sources⟩ :=
    root_coupling_with_controls (D.plan R₀).working R'' (exponentCoordinates m ν) S''
      (leaf_request_refines_trans root_refines terminal_extension.1) terminal_exact
      (terminal_joins.trans joins) terminal_clock (shift + terminal_shift) terminal_offset
  let center : ℕ → ℝ := fun q => (S.family.test q).workingAnchor + lead q
  obtain ⟨selected_chain, selected_root, selected_links⟩ :=
    leaf_native_selected_chain ν first S'' G'' Q'' P'' (shift + terminal_shift)
      ⟨terminal_exact, terminal_floor, terminal_certificate, terminal_phase, histories, common_controls,
        (by intro j hj; rw [terminal_joins, joins] at hj; simp at hj), terminal_items,
        terminal_clock, terminal_offset, terminal_window⟩
  obtain ⟨selected_earlier, selected_steps, selected_K, selected_c, selected_K_positive,
      selected_c_positive, selected_matching⟩ :=
    leaf_selected_chain_isolations ν selected_chain selected_links
  have selected_node_geometry := leaf_selected_chain_node_geometry ν selected_chain selected_links
  have selected_root_node (q : ℕ) :
      leafChainNode (selected_chain C.firstBand) q = P''.selected q :=
    congrArg (fun X => leafChainNode X q) selected_root
  have selected_root_request : leafChainRequest (selected_chain C.firstBand) = R'' :=
    congrArg (fun X => leafChainRequest X) selected_root
  have selected_root_extension (q : ℕ) :
      LaterRequestExtension (D.pathSupply.state (S.history q)).request
        (leafChainNode (selected_chain C.firstBand) q).request := by
    rw [S.request q, selected_root_node q, P''.request q]
    exact leaf_request_extension_trans extension terminal_extension
  have selected_root_path (q : ℕ) :
      SamePacketPath ((D.pathSupply.state (S.history q)).family.test ())
        (leafChainNode (selected_chain C.firstBand) q).test := by
    rw [selected_root_node q]
    exact leaf_same_path_trans (leaf_same_path_of_heq (S.request q) (S.tests q))
      (leaf_same_path_trans (successor q).1
        (leaf_same_path_trans (terminal_successor q).1
          (leaf_same_path_symm (leaf_same_path_of_heq (P''.request q) (P''.tests q)))))
  have selected_root_anchor (q : ℕ) :
      ((D.pathSupply.state (S.history q)).family.test ()).workingAnchor ≤
        (leafChainNode (selected_chain C.firstBand) q).test.workingAnchor := by
    rw [selected_root_node q, leaf_test_anchor_of_heq (S.request q) (S.tests q),
      leaf_test_anchor_of_heq (P''.request q) (P''.tests q)]
    linarith [(successor q).2.1, (terminal_successor q).2.1]
  have selected_root_lifts (q : ℕ) :
      ((leafChainNode (selected_chain C.firstBand) q).evaluation ()).lift =
        ((D.pathSupply.state (S.history q)).evaluation ()).lift := by
    rw [selected_root_node q]
    exact (P''.lifts q).trans ((terminal_successor q).2.2.1.trans
      ((successor q).2.2.1.trans (S.lifts q).symm))
  have selected_rooms := leaf_selected_chain_room ν selected_chain selected_links K
    (by rw [selected_root_request]; exact terminal_room)
  let last_state := selected_chain (packetLastBand C)
  obtain ⟨last_exact, last_floor, last_certificate, last_phase, last_histories, last_far,
      last_joins, last_items, last_clock, last_offset, last_window⟩ := leaf_chain_controls last_state
  have selected_terminal_successor := first_leaf_native_terminal_successor C D ν
    (leafChainRequest last_state) (leafChainFamily last_state) last_certificate
    last_joins (leafChainOffset last_state) last_offset K hK (selected_rooms.1 (packetLastBand C))
    terminal_coefficients earlier_coefficients last_items
  obtain ⟨last_R, last_shift, last_S, last_shift_nonnegative, last_refines, last_extension,
      last_fits, last_keptjoins, last_window', last_exact', last_floor', last_successor,
      last_kept, last_clock', last_phase', last_certificate', last_growth', last_bound,
      last_room, last_items', last_coefficients, last_zeros, last_uses, last_transitions⟩ :=
    selected_terminal_successor
  obtain ⟨last_G, last_Q, last_P, last_constant, last_threshold, last_selected,
      last_loss, last_piece_values, last_member_controls⟩ := leaf_terminal_coupling_on_successor
    (leafChainFamily last_state) last_S (leafChainCoupling last_state) (leafChainControl last_state)
    (exponentCoordinates m ν (packetLastBand C)) last_refines last_joins last_keptjoins
    last_window' last_exact' last_floor' last_phase' last_shift last_successor last_kept
    last_clock last_clock' (leafChainOffset last_state) last_offset
  have last_original_path (q : ℕ) :
      SamePacketPath (S.family.test q) (last_S.family.test q) :=
    leaf_same_path_trans (leaf_same_path_symm (leaf_same_path_of_heq (S.request q) (S.tests q)))
      (leaf_same_path_trans (selected_root_path q)
        (leaf_same_path_trans (selected_node_geometry (packetLastBand C) q).1
          (leaf_same_path_trans
            (leaf_same_path_of_heq ((leafChainSelected last_state).request q)
              ((leafChainSelected last_state).tests q)) (last_successor q).1)))
  have last_center_receding :
      Tendsto (fun q => center q - (last_S.family.test q).workingAnchor) atTop atTop := by
    rw [tendsto_atTop]
    intro x
    filter_upwards [lead_far.eventually_ge_atTop (x + leafChainOffset last_state + last_shift)] with q hq
    have hoffset := last_bound q
    have hpath := (last_original_path q).2.2.2.2.1
    rw [← hpath, anchored q] at hoffset
    dsimp [center]
    linarith
  obtain ⟨last_free, last_free_band⟩ := Hilbert16.PackageProofs.TerminalIsolation.terminalLevel_free
    F (packetLastBand C) (packetLastBand_last C)
  obtain ⟨normalized_P, normalized_far, normalized_stronger, normalized_members⟩ :=
    leaf_uniform_normalized_terminal_members last_S last_exact' last_G last_Q
      (fun j hj => last_joins j (last_keptjoins ▸ hj)) (packetLastBand_last C)
      last_free last_free_band (exponentCoordinates m ν (packetLastBand C))
  obtain ⟨last_global_envelope⟩ := Packages.separation_source_envelope last_G last_Q
  obtain ⟨last_global_growth⟩ := Hilbert16.Separation.exists_coupled_raw_growth last_G last_Q
  let restricted_growth := leaf_growth_source_restriction last_global_growth
  let restricted_envelope := leaf_envelope_source_restriction last_global_envelope
  choose normalized_growth normalized_envelope normalized_growth_constant normalized_growth_backstep
    normalized_growth_threshold normalized_envelope_cost normalized_envelope_amplitude
    normalized_envelope_threshold using fun q =>
      leaf_exact_member_estimates last_S last_exact'
        (Hilbert16.PackageProofs.TerminalIsolation.coupledFamilySourceRestriction last_G)
        restricted_growth restricted_envelope q (normalized_P.selected q)
        (normalized_members q).1 (normalized_members q).2.1
  choose normalized_source_far normalized_source_threshold normalized_sources
    normalized_source_values normalized_source_data normalized_source_bounds normalized_defect
    using fun q => (normalized_members q).2.2.2.2.2.2
  have normalized_source_estimates (q : ℕ) :=
    leaf_normalized_source_envelope (normalized_P.selected q).coupled
      (normalized_envelope q) (normalized_source_far q) (fun | () => normalized_sources q)
      (by
        intro i; cases i
        intro sign j z hnz hzero
        apply hnz
        rw [normalized_source_values q sign j z, hzero, zero_mul])
      (by intro i; cases i; exact fun sign j => (normalized_source_data q sign j).2.1)
      (by
        intro i; cases i; intro sign j
        rw [(normalized_members q).2.2.2.2.1]
        exact (normalized_source_bounds q sign j).1)
      (by
        intro i; cases i; intro sign j
        rw [(normalized_members q).2.2.2.1]
        exact (normalized_source_bounds q sign j).2.2)
  obtain ⟨terminal_budget, terminal_compact, terminal_children, terminal_bound, terminal_gap,
      terminal_bound_nonnegative, terminal_gap_positive, terminal_data⟩ :=
    leaf_common_terminal_finite_data (p := packetLastBand C) (ell := exponentCoordinates m ν)
      C last_R (exponentCoordinates m ν (packetLastBand C)) last_transitions
  have normalized_terminal_bounds := leaf_terminal_member_bounds last_S last_exact' last_floor'
    last_G last_Q normalized_P (fun q => (normalized_members q).1)
    (fun q => (normalized_members q).2.1) (exponentCoordinates m ν (packetLastBand C))
    (packetLastBand_last C) last_free last_free_band last_uses terminal_budget terminal_compact terminal_children terminal_bound terminal_gap terminal_bound_nonnegative terminal_gap_positive
    terminal_data last_zeros
  have normalized_terminal_domain := leaf_normalized_terminal_domain_bounds last_S last_exact'
    last_floor' (Hilbert16.PackageProofs.TerminalIsolation.coupledFamilySourceRestriction last_G)
    (Hilbert16.PackageProofs.TerminalIsolation.coupledControlSourceRestriction last_Q) restricted_growth
    normalized_P (fun q => (normalized_members q).1) (fun q => (normalized_members q).2.1)
    last_free (exponentCoordinates m ν (packetLastBand C)) normalized_far restricted_envelope
    normalized_source_far normalized_source_threshold normalized_sources normalized_source_values
    (by
      intro q sign z hz hnorm henv
      have hs : (normalized_source_far q).threshold.Ready (normalized_P.selected q).test.path z.re := by
        rw [normalized_source_threshold q]
        exact hnorm
      have he : (normalized_envelope q).far.threshold.Ready (normalized_P.selected q).test.path z.re := by
        rw [normalized_envelope_threshold q]
        exact henv
      simpa only [(normalized_members q).2.2.2.1, (normalized_members q).2.2.2.2.2.1,
        normalized_envelope_amplitude q, restricted_envelope, leaf_envelope_source_restriction,
        Hilbert16.PackageProofs.TerminalIsolation.coupledFamilySourceRestriction, mul_assoc] using
          (normalized_source_estimates q () sign z hz hs he).2.2)
    (packetLastBand_last C) last_free_band last_clock' (leafChainOffset last_state + last_shift)
    last_bound normalized_terminal_bounds
  have normalized_terminal_records := leaf_normalized_terminal_records
    (leafChainFamily last_state) last_S last_floor' (leafChainSelected last_state) normalized_P
    last_shift last_shift_nonnegative last_successor last_extension
    (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)
    (fun q => leaf_first_terminal_earlier_zero ν first (leafChainNode last_state q)) last_free last_free_band
    (by intro sign; rw [Function.update_eq_self]; exact last_coefficients sign) last_zeros normalized_far
    normalized_source_far normalized_source_threshold normalized_sources normalized_source_values
    (fun q sign j => (normalized_source_data q sign j).1)
    (fun q sign j => (normalized_source_data q sign j).2.1) (last_G.sourcePrecision / 2) last_G.commonBound
    (by positivity [last_G.sourcePrecision_positive])
    (fun q sign j => ⟨(normalized_source_bounds q sign j).1, (normalized_source_bounds q sign j).2.2⟩)
    normalized_defect normalized_terminal_bounds
    (by obtain ⟨B, off, floor, hB, hoff, _, bounds⟩ := normalized_terminal_domain
        exact ⟨B, off, floor, hB, hoff, bounds⟩)
  obtain ⟨terminal_records, record_K, record_c, record_offset, record_floor, record_K_positive,
    record_c_positive, record_offset_nonnegative, record_data⟩ := normalized_terminal_records
  obtain ⟨window_margin, window_placement⟩ := leaf_terminal_window_placement last_S last_floor' normalized_P
    (leafChainNode last_state) (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C)
    (fun q => leaf_first_terminal_earlier_zero ν first (leafChainNode last_state q)) terminal_records
    (fun q => (record_data q).1) record_offset record_floor record_offset_nonnegative
    (fun q => (record_data q).2.2.2.1) restricted_envelope.far.threshold restricted_envelope.far.expressions
  have normalized_terminal_windows := window_placement center
    (tendsto_atTop_mono (fun q => le_add_of_nonneg_right (lead_nonnegative q)) S.anchors_far)
    ((last_center_receding.eventually_gt_atTop window_margin).mono fun q h => by linarith)
  obtain ⟨N, center_far, windows⟩ := normalized_terminal_windows
  let zero := fun q => leaf_first_terminal_earlier_zero ν first (leafChainNode last_state q)
  have compact_coefficient (sign : Bool) : K ⊆
      (C.coefficient sign (Function.update (exponentCoordinates m ν) (packetLastBand C)
        (exponentCoordinates m ν (packetLastBand C)))).domain :=
    terminal_coefficients sign _ (Or.inl rfl) (by
      unfold childBudget
      linarith [le_max_left (exponentCoordinates m ν (packetLastBand C)) 0,
        le_max_right 0 (max (exponentCoordinates m ν (packetLastBand C)) 0 + 1)])
  let A := leaf_controlled_terminal_family last_S normalized_P (leafChainNode last_state)
    (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) zero terminal_records
    (fun q => (record_data q).1) (fun q => (record_data q).2.2.2.2.2.2.2)
    normalized_envelope restricted_envelope.costConstant restricted_envelope.costConstant_positive
    restricted_envelope.far.threshold normalized_envelope_cost normalized_envelope_threshold
    record_K record_c record_K_positive record_c_positive
    (fun q => (record_data q).2.1) (fun q => (record_data q).2.2.1) last_G.sourceCount
    (fun q sign => ((normalized_P.selected q).coupled.source_count () sign).trans (by
      simpa only [(normalized_members q).2.2.2.2.2.1,
        Hilbert16.PackageProofs.TerminalIsolation.coupledFamilySourceRestriction]
        using le_refl last_G.sourceCount)) K hK compact_coefficient last_room center N center_far
    (fun q => ⟨(windows q).1, (windows q).2.1⟩)
  have terminalWindow (q : ℕ) :=
    leaf_terminal_chain_window (terminal_records q) (normalized_P.selected q) (record_data q).1
      (record_data q).2.2.2.2.2.2.2 (by
        rw [leaf_test_anchor_of_heq (normalized_P.request q) (normalized_P.tests q),
          (record_data q).2.2.2.1]
        exact (le_add_of_nonneg_right record_offset_nonnegative).trans (le_max_left _ _))
  let chain := fun q => leaf_selected_chain_member ν selected_chain selected_links selected_earlier
    selected_steps (fun p hp i => (selected_matching p hp i).1) (q + N) (S.history (q + N))
    (selected_root_extension (q + N)) (selected_root_path (q + N))
    (selected_root_anchor (q + N)) (selected_root_lifts (q + N)) (zero (q + N))
    (terminal_records (q + N)) (terminalWindow (q + N))
  refine ⟨N, chain, A, fun _ => rfl, fun _ => HEq.rfl, fun _ => rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    change SamePacketPath (S.family.test (q + N)) (terminal_records (q + N)).next.test
    rw [(record_data (q + N)).1]
    exact leaf_same_path_trans (last_original_path (q + N))
      (leaf_same_path_symm (leaf_same_path_of_heq (normalized_P.request (q + N)) (normalized_P.tests (q + N))))
  · intro q
    change ((terminal_records (q + N)).next.evaluation ()).lift = (S.evaluation (q + N)).lift
    rw [(record_data (q + N)).1]
    exact (normalized_P.lifts (q + N)).trans ((last_successor (q + N)).2.2.1.trans
      (((leafChainSelected last_state).lifts (q + N)).symm.trans
        ((selected_node_geometry (packetLastBand C) (q + N)).2.2.trans
          ((selected_root_lifts (q + N)).trans (S.lifts (q + N))))))
  · intro q; exact (windows q).2.2.1 true (center (q + N)) (by linarith)
  · intro q; exact (windows q).2.2.2 true (center (q + N)) (by linarith)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
