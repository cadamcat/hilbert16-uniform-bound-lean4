import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.WeightedCurves.FastColumnSweeps
import Hilbert16.CleanRoom.WeightedCurves.SmallColumnSweeps
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastCentralDefs
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastChartConstruction
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastPreChartLeaves
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeEventCountLeFastDegree
import Hilbert16.MixedLayers.Pending.TreeWeightScaleMixedTreeWeightScale
import Hilbert16.MixedLayers.Pending.UnbalancedMechanism
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.RetainedMeromorphic
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualComponents
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualNormal
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallChargeFunctions
import Hilbert16.MixedLayers.SmallChartConstruction
import Hilbert16.MixedLayers.SmallCoefficientBounds
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallCostGeometry
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalConvergence
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.SmallResidues
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.CostControl
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastArrayBefore
import Hilbert16.MixedLayers.Weighted.Pending.FastBinChildBall
import Hilbert16.MixedLayers.Weighted.Pending.FastBinIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralData
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeSlot
import Hilbert16.MixedLayers.Weighted.Pending.FastClockLead
import Hilbert16.MixedLayers.Weighted.Pending.FastConstantsExist
import Hilbert16.MixedLayers.Weighted.Pending.FastExponentBefore
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalAgree
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalBinSnoc
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalZeroSectionBound
import Hilbert16.MixedLayers.Weighted.Pending.FastLeadChild
import Hilbert16.MixedLayers.Weighted.Pending.FastMonoidFinite
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCoefficients
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCoefficientsReal
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCollar
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleComplexShift
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCrossing
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleDetuning
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFactorsReal
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFamily
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseValue
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleUnitNeZero
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioInitial
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastStageClose
import Hilbert16.MixedLayers.Weighted.Pending.FastTerminalLeaf
import Hilbert16.MixedLayers.Weighted.Pending.FastValueZero
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallArrayBefore
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinChildBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinIndependent
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralData
import Hilbert16.MixedLayers.Weighted.Pending.SmallChargeSlot
import Hilbert16.MixedLayers.Weighted.Pending.SmallClockLead
import Hilbert16.MixedLayers.Weighted.Pending.SmallConstantsExist
import Hilbert16.MixedLayers.Weighted.Pending.SmallExponentBefore
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalAgree
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalBinSnoc
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalLaterBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalZeroSectionBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallLeadChild
import Hilbert16.MixedLayers.Weighted.Pending.SmallMonoidFinite
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleCoefficients
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleCoefficientsReal
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleCollar
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleComplexShift
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleCrossing
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleDetuning
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleFactorsReal
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleFamily
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseValue
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleUnitNeZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioInitial
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose
import Hilbert16.MixedLayers.Weighted.Pending.SmallTerminalLeaf
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SourceCosineClock
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SweepColumnDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The pole sweeps of a weighted chart along real columns, and the two constructions

`MixedWeightedChart.ColumnSweeps X` is `pole_sweeps` of the weighted chart read along real columns: for every band
after the lead up to the bin node and every jet bound, polylogarithmic power and error modulus of a column, one
curvature constant, and for all value and speed floors one chart comparison threshold, such that along every real
column controlled on an open window by the chart extension and box, on every closed interval of the window where the
threshold is ready, each positive multiple of the real retained ratio agrees with a twice differentiable sweep with
these floors and that curvature. It is a predicate on the chart, not a field: the small and the fast constructions
give it (`exists_mixedSmallWeightedChart_over_geometry_columns`, `exists_mixedFastWeightedChart_over_geometry_columns`,
the constructions of `SmallChartConstruction` and `FastChartConstruction` with this conjunct added).
Source: `08-mixed.tex:611–631,1285–1297,1510–1528`; `02-flags.tex:879–899`; `04-calculus.tex:101–127`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The pre-chart of the producer: every field of the weighted chart except the four pole margins,
with the shape of the retained ratio, the regularity of its formula and the source-cost control.
Source: `08-mixed.tex:519–770,771–1137,1138–1225`. -/
theorem exists_mixedSmallWeightedPreChart_from_meromorphic_control_with_passage_columns {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus)
    (H : MixedSmallRateData S) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G (64 * mixedContourBase (mixedRoomData S)))
    (V : MixedSmallChargeFunctions G (64 * mixedContourBase (mixedRoomData S)))
    (W : MixedSmallRegularComponents S)
    (AData : MixedSmallNormalActual G (64 * mixedContourBase (mixedRoomData S)))
    (O : MixedSmallOptimalReplacement G (64 * mixedContourBase (mixedRoomData S)))
    (MC : MixedRetainedMeromorphicControl S) :
    ∃ X : MixedWeightedPreChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism ∧
      X.toChart.ColumnSweeps ∧ ∃ (κ : MixedSmallConstants g G) (P : MixedSmallPassage G),
      X.freeDomain = smallFreeDomain P κ := by
  classical
  let I : MixedSmallInputs G := ⟨R, H, J, P, Z, N, V, W, AData, O, MC⟩
  obtain ⟨κ⟩ := exists_mixedSmallConstants G I hC g
  obtain ⟨Zc, passage, free⟩ := exists_mixedSmallCentralData_with_passage G Q I hC word g κ
  have hball2 : Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ⊆ (fastExtension D).domain := fun w hw =>
    (κ.ball_inside (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hw)).1.1.1
  exact ⟨{
    baseExtension := fastExtension D
    baseData := fastChartData A
    radius := κ.radius
    radius_pos := κ.radius_pos
    ball_inside := κ.ball_inside
    centralDomain := Zc.centralDomain
    centralDomain_open := Zc.centralDomain_open
    centralValue := Zc.centralValue
    central_analytic := Zc.central_analytic
    central_ordinary := Zc.central_ordinary
    freeDomain := Zc.freeDomain
    freeDomain_open := Zc.freeDomain_open
    freeDomain_inside := Zc.freeDomain_inside
    reference := Zc.reference
    real_central := Zc.real_central
    central_real := Zc.central_real
    nodes_pos := Fin.pos g.ratioNode
    lead := g.leadingNode 0
    leadCoeff := g.leadingCoeff 0
    leadCoeff_pos := g.leading_pos 0
    clock_lead := smallPreChart_clock_lead g
    central_independent := Zc.central_independent
    binNode := g.ratioNode
    lead_lt_binNode := g.leading_lt_ratio
    binLimit := g.retirementNode.val + 1
    binNode_lt_binLimit := Nat.lt_succ_of_lt g.ratio_lt_retirement
    binLimit_le := g.retirementNode.isLt
    bin_dependent := g.ratio_dependent
    bin_row_later := fun l hl => g.retirement_before l (Nat.lt_of_succ_lt_succ hl)
    bin_independent := smallPreChart_bin_independent g
    finalBin := fun α => fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α
    finalBin_snoc := smallPreChart_finalBin_snoc g G I κ
    chargeSet := smallChargeSet S
    basePres := fun ν hν => smallBasePres g (fastChartData A) ν hν
    basePres_ordinary := fun _ _ => rfl
    room := fun ν _ s p => smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν s p
    room_open := fun ν _ s p => smallPresRoom_isOpen G g (fastChartData A) _ _ ν s p
    value := fun ν _ s p => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν s p
    value_analytic := fun ν _ s p => (smallValue_analytic_wide G g I κ word ν s p).mono
      (smallPresRoom_sub_wide G g (fastChartData A) _ _ ν s p)
    monoid_finite := smallPreChart_monoid_finite g
    exponent_before := smallPreChart_exponent_before g
    charge_slot := smallPreChart_charge_slot g
    value_zero := smallPreChart_value_zero g G I κ word
    poleDominant := 0
    poleRatio := fun _ _ => fastPoleRatio g (fastExtension D)
    poleLattices := fun ν _ _ => smallPoleLattices S ν
    poleInverseRadius := fun ν _ => smallPoleInverseRadius S ν
    poleInverseRadius_positive := fun ν _ => div_pos MC.radius_positive (by positivity)
    detuning := fun ν hν j x => smallDetuning ν hν j x
    pole_coefficients := smallPreChart_pole_coefficients g
    pole_unit_ne_zero := smallPreChart_pole_unit_ne_zero g
    pole_coefficients_real := smallPreChart_pole_coefficients_real g
    pole_factors_real := smallPreChart_pole_factors_real g
    pole_inverse_late := smallPreChart_pole_inverse_late g
    pole_inverse_first := smallPreChart_pole_inverse_first g
    pole_inverse_value := smallPreChart_pole_inverse_value g
    pole_ratio_initial := fun ν hν _ x hx hR =>
      smallPoleRatio_value_initial g (fastChartData A) ν hν x hx.1 hR
    boxRoom := κ.box
    boxRoom_open := κ.box_open
    germ_mem_boxRoom := κ.germ_mem_box
    boxRoom_sub := κ.box_sub
    extraWeight := fastExtraWeight g + smallSlopeWeight g
    extraWeight_nonneg := add_nonneg (fastExtraWeight_nonneg g) (smallSlopeWeight_nonneg g)
    central_ball := Zc.central_ball
    prefix_ball := smallPreChart_prefix_ball g G I κ word
    prefix_pole_ball := smallPreChart_prefix_pole_ball g G I κ word
    final_ball := smallPreChart_final_ball g G I κ word
    extract_small := smallPreChart_extract_small g G I κ word
    pole_detuning := fun ν hν j h₁ h₂ W hW =>
      smallPreChart_pole_detuning g G I κ ν hν j h₁ h₂ W hW
    pole_family := smallPreChart_pole_family g G I κ word
    pole_sweeps := fun ν hν j h₁ h₂ W hW hJ =>
      smallPreChart_pole_sweeps g G I κ ν hν j h₁ h₂ W (by linarith [smallSlopeWeight_nonneg g]) hJ
    pole_complex_shift := fun ν hν j h₁ h₂ W hW =>
      smallPreChart_pole_complex_shift g G I κ word ν hν j h₁ h₂ W hW
    pole_collar := fun ν hν j h₁ h₂ W hW =>
      smallPreChart_pole_collar g G I κ ν hν j h₁ h₂ W (by linarith [smallSlopeWeight_nonneg g])
    final_small := smallPreChart_final_small g G I κ word
    central_cover := Zc.central_cover
    lead_child := smallPreChart_lead_child g G I κ word
    expansionDomain := Zc.expansionDomain
    expansionDomain_sub := Zc.expansionDomain_sub
    expansion := Zc.expansion
    expansion_cover := fun N ε hε => by
      obtain ⟨C₀, ε₀, h₁, h₂, h⟩ := Zc.expansion_cover N ε hε
      exact ⟨C₀, ε₀, h₁, h₂, fun W hW => h W hW⟩
    wideRoom := fun ν _ s p => smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν s p
    wideRoom_open := fun ν _ s p => smallPresWideRoom_isOpen G g (fastChartData A) _ _ ν s p
    room_sub_wide := fun ν _ s p => smallPresRoom_sub_wide G g (fastChartData A) _ _ ν s p
    wide_analytic := fun ν _ s p => smallValue_analytic_wide G g I κ word ν s p
    bin_transition_estimate := smallPreChart_bin_transition_estimate g G I κ word
    bin_child_ball := smallPreChart_bin_child_ball g G I κ word
    final_later_bound := smallPreChart_final_later_bound g G I κ word
    final_zero_section_bound := smallPreChart_final_zero_section_bound g G I κ word
    final_agree := smallPreChart_final_agree g G I κ word
    pole_crossing := smallPreChart_pole_crossing g G I κ word
    stage_close := smallPreChart_stage_close g G I κ word
    sourceMechanism := g.sourceMechanism
    sourceMechanism_spec := g.sourceMechanism_spec
    source_cos_clock := by
      intro j node l h
      obtain ⟨p, hp, hpos, hbefore, hres⟩ := g.source_cos_clock j node l h
      exact ⟨p, hp, hpos, hbefore,
        hres.trans (le_add_of_nonneg_right (smallSlopeWeight_nonneg g))⟩
    neighbour_close := fun ν hν j α w Kr hKr h₁ h₂ => by
      obtain ⟨p₀, Kc, ac, N, hac, hcl⟩ := smallPreChart_neighbour_close g G I κ word ν hν j α w Kr hKr h₁ h₂
      exact ⟨p₀, Kc, ac, N, hac, fun p hp W δ x hW hδ hδ₁ hr hbox hx hx' hbin hsh hsc hcmp =>
        hcl p hp W δ x hW hδ hδ₁ hr hbox hx hx' hbin hsh hsc hcmp⟩
    array := mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A
    array_before := smallPreChart_array_before word g
    leaf := smallPreChart_leaf word g G I κ
    ratio_shape := smallPreChart_ratio_shape g G I κ
    ratio_regular := fun ν hν j h₁ h₂ W hW =>
      smallPreChart_ratio_regular g G I κ word ν hν j h₁ h₂ W (by linarith [smallSlopeWeight_nonneg g])
    cost_control := fun j _ hjk node cos hsrc =>
      g.enteringSpeedCostControl_restrict (fastExtension D) κ.radius_pos hball2 j hjk node cos hsrc },
    rfl, rfl, rfl, rfl, rfl, rfl,
    fun ν hν j h₁ h₂ M pw εm => smallColumn_pole_sweeps g G κ ν hν j h₁ h₂ M pw εm, κ, passage, free⟩

/-- Assemble the retained scalar residue calculus before constructing the charge presentations.
Source: `08-mixed.tex:529–565,707–768,1138–1225`. -/
theorem exists_mixedSmallWeightedChart_over_geometry_with_passage_columns {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism ∧
      X.ColumnSweeps ∧ ∃ (κ : MixedSmallConstants g G) (P : MixedSmallPassage G),
      X.freeDomain = smallFreeDomain P κ := by
  let R := mixedSmallResidueCalculus
  let H := mixedSmall_rateData_of_geometry g
  let J := mixedSmallCostControl H
  let P := mixedSmallDiskControl R J
  let Z := mixedSmallCoefficientBounds J P
  let contour := 64 * mixedContourBase (mixedRoomData S)
  have hcontour : 64 ≤ contour := by
    dsimp only [contour]
    nlinarith [one_le_mixedContourBase (mixedRoomData S)]
  let N := mixedSmallNormalCoefficients G contour hcontour R J P Z
    mixedTree_weight_scale mixedTree_eventCount_le_fastDegree
  let V := mixedSmallChargeFunctions G contour J P Z N
  let W := mixedSmallRegularComponents R J P Z
  let actual := mixedSmallNormalActual G contour R P Z N V W
    (mixedTree_weight_small_room_bound G contour N.factor_large
      mixedTree_weight_scale mixedTree_eventCount_le_fastDegree)
  let optimal := mixedSmallOptimalReplacement G contour P actual
  let meromorphic := mixedRetainedMeromorphicControl R J
  obtain ⟨X, h1, h2, h3, h4, h5, h6, cols, room⟩ :=
    exists_mixedSmallWeightedPreChart_from_meromorphic_control_with_passage_columns G Q C hC word reg hreg A hA g
      R H J P Z N V W actual optimal meromorphic
  exact ⟨X.toChart, h1, h2, h3, h4, h5, h6, cols, room⟩

/-- Project the weighted chart and its shape from the selected passage. -/
theorem exists_mixedSmallWeightedChart_over_geometry_columns {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism ∧
      X.ColumnSweeps := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, cols, _⟩ :=
    exists_mixedSmallWeightedChart_over_geometry_with_passage_columns G Q C hC word reg hreg A hA g
  exact ⟨X, h1, h2, h3, h4, h5, h6, cols⟩

/-- The pre-chart of the producer: every field of the weighted chart except the four pole margins,
with the shape of the retained ratio, the regularity of its formula and the source-cost control.
Source: `08-mixed.tex:519–770,771–1137,1138–1225`. -/
theorem exists_mixedFastWeightedPreChart_over_geometry_with_passage_columns {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedPreChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism ∧
      X.toChart.ColumnSweeps ∧ ∃ (κ : MixedFastConstants g Φ) (P : MixedFastPassage S),
      X.freeDomain = fastFreeDomain P κ := by
  classical
  obtain ⟨κ⟩ := exists_mixedFastConstants h G Φ hC g
  obtain ⟨Z, passage, free⟩ := exists_mixedFastCentralData_with_passage h G Q Φ hC word g κ
  have hball2 : Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ⊆ (fastExtension D).domain := fun w hw =>
    (κ.ball_inside (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hw)).1.1.1
  exact ⟨{
    baseExtension := fastExtension D
    baseData := fastChartData A
    radius := κ.radius
    radius_pos := κ.radius_pos
    ball_inside := κ.ball_inside
    centralDomain := Z.centralDomain
    centralDomain_open := Z.centralDomain_open
    centralValue := Z.centralValue
    central_analytic := Z.central_analytic
    central_ordinary := Z.central_ordinary
    freeDomain := Z.freeDomain
    freeDomain_open := Z.freeDomain_open
    freeDomain_inside := Z.freeDomain_inside
    reference := Z.reference
    real_central := Z.real_central
    central_real := Z.central_real
    nodes_pos := Fin.pos g.ratioNode
    lead := g.leadingNode 1
    leadCoeff := g.leadingCoeff 1
    leadCoeff_pos := g.leading_pos 1
    clock_lead := fastPreChart_clock_lead g
    central_independent := Z.central_independent
    binNode := g.ratioNode
    lead_lt_binNode := g.leading_lt_ratio
    binLimit := g.retirementNode.val + 1
    binNode_lt_binLimit := Nat.lt_succ_of_lt g.ratio_lt_retirement
    binLimit_le := g.retirementNode.isLt
    bin_dependent := g.ratio_dependent
    bin_row_later := fun l hl => g.retirement_before l (Nat.lt_of_succ_lt_succ hl)
    bin_independent := fastPreChart_bin_independent g
    finalBin := fun α => fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α
    finalBin_snoc := fastPreChart_finalBin_snoc g Φ κ
    chargeSet := fastChargeSet
    basePres := fun ν hν => fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
    basePres_ordinary := fun _ _ => rfl
    room := fun ν _ s p => fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p
    room_open := fun ν _ s p => fastPresRoom_isOpen g (fastChartData A) Φ _ _ _ _ _ ν s p
    value := fun ν _ s p => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν s p
    value_analytic := fun ν _ s p => (fastValue_analytic_wide g Φ κ word ν s p).mono
      (fastPresRoom_sub_wide g (fastChartData A) Φ _ _ _ _ _ ν s p)
    monoid_finite := fastPreChart_monoid_finite g
    exponent_before := fastPreChart_exponent_before g
    charge_slot := fastPreChart_charge_slot g
    value_zero := fastPreChart_value_zero g Φ κ word
    poleDominant := 1
    poleRatio := fun _ _ => fastPoleRatio g (fastExtension D)
    poleLattices := fun ν _ _ => fastPoleLattices S ν
    poleInverseRadius := fun _ _ => 1 / 256
    poleInverseRadius_positive := fun _ _ => by norm_num
    detuning := fun ν hν j x => fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x
    pole_coefficients := fastPreChart_pole_coefficients g
    pole_unit_ne_zero := fastPreChart_pole_unit_ne_zero g
    pole_coefficients_real := fastPreChart_pole_coefficients_real g
    pole_factors_real := fastPreChart_pole_factors_real g
    pole_inverse_late := fastPreChart_pole_inverse_late g
    pole_inverse_first := fastPreChart_pole_inverse_first g
    pole_inverse_value := fastPreChart_pole_inverse_value g
    pole_ratio_initial := fun ν hν _ x hx hR =>
      fastPoleRatio_value_initial g (fastChartData A) (fastOmega_pos S) ν hν x hx.1 hR
    boxRoom := κ.box
    boxRoom_open := κ.box_open
    germ_mem_boxRoom := κ.germ_mem_box
    boxRoom_sub := κ.box_sub
    extraWeight := fastExtraWeight g
    extraWeight_nonneg := fastExtraWeight_nonneg g
    central_ball := Z.central_ball
    prefix_ball := fastPreChart_prefix_ball h g Φ κ word
    prefix_pole_ball := fastPreChart_prefix_pole_ball h g Φ κ word
    final_ball := fastPreChart_final_ball h g Φ κ word
    extract_small := fastPreChart_extract_small h g Φ κ word
    pole_detuning := fastPreChart_pole_detuning h g Φ κ
    pole_family := fastPreChart_pole_family h g Φ κ word
    pole_sweeps := fastPreChart_pole_sweeps h g Φ κ
    pole_complex_shift := fastPreChart_pole_complex_shift h g Φ κ word
    pole_collar := fastPreChart_pole_collar h g Φ κ
    final_small := fastPreChart_final_small h g Φ κ word
    central_cover := Z.central_cover
    lead_child := fastPreChart_lead_child h g Φ κ word
    expansionDomain := Z.expansionDomain
    expansionDomain_sub := Z.expansionDomain_sub
    expansion := Z.expansion
    expansion_cover := Z.expansion_cover
    wideRoom := fun ν _ s p =>
      fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p
    wideRoom_open := fun ν _ s p => fastPresWideRoom_isOpen g (fastChartData A) Φ _ _ _ _ _ ν s p
    room_sub_wide := fun ν _ s p => fastPresRoom_sub_wide g (fastChartData A) Φ _ _ _ _ _ ν s p
    wide_analytic := fun ν _ s p => fastValue_analytic_wide g Φ κ word ν s p
    bin_transition_estimate := fastPreChart_bin_transition_estimate h g Φ κ word
    bin_child_ball := fastPreChart_bin_child_ball h g Φ κ word
    final_later_bound := fastPreChart_final_later_bound h g Φ κ word
    final_zero_section_bound := fastPreChart_final_zero_section_bound g Φ κ word
    final_agree := fastPreChart_final_agree h g Φ κ word
    pole_crossing := fastPreChart_pole_crossing h g Φ κ word
    stage_close := fastPreChart_stage_close h g Φ κ word
    sourceMechanism := g.sourceMechanism
    sourceMechanism_spec := g.sourceMechanism_spec
    source_cos_clock := g.source_cos_clock
    neighbour_close := fastPreChart_neighbour_close h g Φ κ word
    array := mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A
    array_before := fastPreChart_array_before word g
    leaf := fastPreChart_leaf h word g Φ κ
    ratio_shape := fastPreChart_ratio_shape h g Φ κ
    ratio_regular := fastPreChart_ratio_regular h g Φ κ word
    cost_control := fun j _ hjk node cos hsrc =>
      g.enteringSpeedCostControl_restrict (fastExtension D) κ.radius_pos hball2 j hjk node cos hsrc },
    rfl, rfl, rfl, rfl, rfl, rfl,
    fun ν hν j h₁ h₂ M pw εm => by
      obtain ⟨Cs, hCs, rest⟩ := fastColumn_pole_sweeps h g Φ κ ν hν j h₁ h₂ M pw εm
      exact ⟨Cs, hCs, fun Xv V => by
        obtain ⟨H, hH, sweeps⟩ := rest Xv V
        exact ⟨H, hH, fun O T hT _ => sweeps O T hT⟩⟩, κ, passage, free⟩

/-- The fast-damping producer for a weighted chart with the canonical full-chart array.
Source: `08-mixed.tex:791–815,918–1137,1138–1225`.

Use charge cutoff `N_p <= epsilon 2^p` with `epsilon < 1/256`, keeping the domain's margin
`64(N_p+1) < |c|`; use separate small arguments `D` and `LD`. The ratio-fringe replacement is
made before dispersing these arguments when their first index equals the ratio node. -/
theorem exists_mixedFastWeightedChart_over_geometry_with_passage_columns {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism ∧
      X.ColumnSweeps ∧ ∃ (κ : MixedFastConstants g Φ) (P : MixedFastPassage S),
      X.freeDomain = fastFreeDomain P κ := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, cols, room⟩ :=
    exists_mixedFastWeightedPreChart_over_geometry_with_passage_columns h G Q Φ C hC word reg hreg A hA g
  exact ⟨X.toChart, h1, h2, h3, h4, h5, h6, cols, room⟩

/-- Project the weighted chart and its shape from the selected passage. -/
theorem exists_mixedFastWeightedChart_over_geometry_columns {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism ∧
      X.ColumnSweeps := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, cols, _⟩ :=
    exists_mixedFastWeightedChart_over_geometry_with_passage_columns h G Q Φ C hC word reg hreg A hA g
  exact ⟨X, h1, h2, h3, h4, h5, h6, cols⟩

#print axioms exists_mixedSmallWeightedChart_over_geometry_columns
#print axioms exists_mixedFastWeightedChart_over_geometry_columns

end Hilbert16.MixedLayers
