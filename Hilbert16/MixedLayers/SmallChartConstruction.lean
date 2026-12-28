import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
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
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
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
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.CostControl
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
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
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/- Construction note. Take `extraWeight := fastExtraWeight g + smallSlopeWeight g` (with
`g : MixedUnbalancedGeometry A 0`). The first term is the fast producer's (`FastChartConstruction.lean:118`): its charge
slot has exponent `clockRow 0`, so `fastExtraWeight g ≥ 4 ∑_l |clockRow 0 l| / A_L`, and the depth-scaled side-weight
premise of the leading transition (`max 1 (N / ε) * (2 + extraWeight) ≤ minimumSideWeight`) then covers the conversion to
the clock `L`. The second is the slope weight of the continued small-slope passage (`Re W` small against `Re L` on the
far rooms up to the leading band, `SmallCentralDefs.lean`); the fields stated with `fastExtraWeight g` alone follow.
Source: `08-mixed.tex:918–928`; `02-flags.tex:602–618`. -/
/-- The pre-chart of the producer: every field of the weighted chart except the four pole margins,
with the shape of the retained ratio, the regularity of its formula and the source-cost control.
Source: `08-mixed.tex:519–770,771–1137,1138–1225`. -/
theorem exists_mixedSmallWeightedPreChart_from_meromorphic_control_with_passage {S : MixedSpec} (G : MixedTreeCoefficients S)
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
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism
    ∧ ∃ (κ : MixedSmallConstants g G) (P : MixedSmallPassage G),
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
    rfl, rfl, rfl, rfl, rfl, rfl, κ, passage, free⟩

/-- Project the chart data of the same selected passage. -/
theorem exists_mixedSmallWeightedPreChart_from_meromorphic_control {S : MixedSpec} (G : MixedTreeCoefficients S)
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
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, _⟩ :=
    exists_mixedSmallWeightedPreChart_from_meromorphic_control_with_passage G Q C hC word reg hreg A hA g
      R H J P Z N V W AData O MC
  exact ⟨X, h1, h2, h3, h4, h5, h6⟩

/-- The small-slope producer for a weighted chart with the prescribed residue array.
Source: `08-mixed.tex:525–553,677–770,1138–1225`.

The chart's leading node is that of `L`; its bin node is that of the logarithm of `L/W`.
Before the first of the damping and ratio transitions the source cost is
`exp(Re f_i) cos(Im f_n)`; after the ratio transition it is `exp(Re f_k)`.
The C-infinity partition is the dyadic partition of the ratio modulus. -/
theorem exists_mixedSmallWeightedChart_from_meromorphic_control {S : MixedSpec} (G : MixedTreeCoefficients S)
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
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := exists_mixedSmallWeightedPreChart_from_meromorphic_control G Q C hC word reg hreg A hA g R H J P Z N V W AData O MC
  exact ⟨X.toChart, h1, h2, h3, h4, h5, h6⟩
/-- Supply the retained meromorphic scalar bounds with explicit angular or safe-column pole margins.
Source: `08-mixed.tex:529–675,1138–1183`. -/
theorem exists_mixedSmallWeightedChart_from_optimal_replacement {S : MixedSpec} (G : MixedTreeCoefficients S)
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
    (O : MixedSmallOptimalReplacement G (64 * mixedContourBase (mixedRoomData S))) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  exact exists_mixedSmallWeightedChart_from_meromorphic_control G Q C hC word reg hreg A hA g R H J P Z N V W AData O
    (mixedRetainedMeromorphicControl R J)
/-- Supply the uniform optimal Gevrey replacement before the flag dispersal.
Source: `08-mixed.tex:755–768,1138–1183`. -/
theorem exists_mixedSmallWeightedChart_from_normal_actual {S : MixedSpec} (G : MixedTreeCoefficients S)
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
    (AData : MixedSmallNormalActual G (64 * mixedContourBase (mixedRoomData S))) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  exact exists_mixedSmallWeightedChart_from_optimal_replacement G Q C hC word reg hreg A hA g R H J P Z N V W AData
    (mixedSmallOptimalReplacement G (64 * mixedContourBase (mixedRoomData S)) P AData)
/-- Supply the actual normal sum and its unchanged fixed formal coefficients before the optimal
Gevrey replacement. Source: `08-mixed.tex:691–705,724–768,1138–1225`. -/
theorem exists_mixedSmallWeightedChart_from_regular_components {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus)
    (H : MixedSmallRateData S) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G (64 * mixedContourBase (mixedRoomData S)))
    (V : MixedSmallChargeFunctions G (64 * mixedContourBase (mixedRoomData S)))
    (W : MixedSmallRegularComponents S) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  exact exists_mixedSmallWeightedChart_from_normal_actual G Q C hC word reg hreg A hA g R H J P Z N V W
    (mixedSmallNormalActual G (64 * mixedContourBase (mixedRoomData S)) R P Z N V W
      (mixedTree_weight_small_room_bound G (64 * mixedContourBase (mixedRoomData S)) N.factor_large
        mixedTree_weight_scale mixedTree_eventCount_le_fastDegree))
/-- Supply the actual regularized scalar components and their original Taylor coefficients before
constructing their normal sums. Source: `08-mixed.tex:529–565,724–768,1138–1225`. -/
theorem exists_mixedSmallWeightedChart_from_charge_functions {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus)
    (H : MixedSmallRateData S) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G (64 * mixedContourBase (mixedRoomData S)))
    (V : MixedSmallChargeFunctions G (64 * mixedContourBase (mixedRoomData S))) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  exact exists_mixedSmallWeightedChart_from_regular_components G Q C hC word reg hreg A hA g R H J P Z N V
    (mixedSmallRegularComponents R J P Z)
/-- Supply the actual slow-exponential series and finite inverse-ratio polynomials before constructing
the weighted chart. Source: `08-mixed.tex:691–705,737–768,1138–1225`. -/
theorem exists_mixedSmallWeightedChart_from_normal_coefficients {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus)
    (H : MixedSmallRateData S) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (Z : MixedSmallCoefficientBounds S)
    (N : MixedSmallNormalCoefficients G (64 * mixedContourBase (mixedRoomData S))) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  exact exists_mixedSmallWeightedChart_from_charge_functions G Q C hC word reg hreg A hA g R H J P Z N
    (mixedSmallChargeFunctions G (64 * mixedContourBase (mixedRoomData S)) J P Z N)
/-- Supply normal convergence and analyticity of the unchanged separated coefficient array before
constructing its retained/full charge presentations. Source: `08-mixed.tex:737–768,1138–1225`. -/
theorem exists_mixedSmallWeightedChart_from_coefficient_bounds {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus)
    (H : MixedSmallRateData S) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S)
    (Z : MixedSmallCoefficientBounds S) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  have hlam : 64 ≤ 64 * mixedContourBase (mixedRoomData S) := by
    nlinarith [one_le_mixedContourBase (mixedRoomData S)]
  have N := mixedSmallNormalCoefficients G (64 * mixedContourBase (mixedRoomData S)) hlam R J P Z
    mixedTree_weight_scale mixedTree_eventCount_le_fastDegree
  exact exists_mixedSmallWeightedChart_from_normal_coefficients G Q C hC word reg hreg A hA g R H J P Z N
/-- Supply the scalar factorial estimate and its explicit event base before summing the analytic
weights and forming the retained/full presentations. Source: `08-mixed.tex:546–565,737–768`. -/
theorem exists_mixedSmallWeightedChart_from_cost_geometry {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus)
    (H : MixedSmallRateData S) (J : MixedSmallCostControl S) (P : MixedSmallDiskControl S) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  exact exists_mixedSmallWeightedChart_from_coefficient_bounds G Q C hC word reg hreg A hA g R H J P
    (mixedSmallCoefficientBounds J P)
/-- Supply the source's lattice, fast-gap and shrinking-disk estimates before constructing the
retained and full charge presentations. Source: `08-mixed.tex:349–358,529–565,737–768`. -/
theorem exists_mixedSmallWeightedChart_from_residues {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) (R : MixedSmallResidueCalculus) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  let H := mixedSmall_rateData_of_geometry g
  let J := mixedSmallCostControl H
  exact exists_mixedSmallWeightedChart_from_cost_geometry G Q C hC word reg hreg A hA g R H J
    (mixedSmallDiskControl R J)

/-- Assemble the retained scalar residue calculus before constructing the charge presentations.
Source: `08-mixed.tex:529–565,707–768,1138–1225`. -/
theorem exists_mixedSmallWeightedChart_over_geometry_with_passage {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism
    ∧ ∃ (κ : MixedSmallConstants g G) (P : MixedSmallPassage G),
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
  obtain ⟨X, h1, h2, h3, h4, h5, h6, room⟩ :=
    exists_mixedSmallWeightedPreChart_from_meromorphic_control_with_passage G Q C hC word reg hreg A hA g
      R H J P Z N V W actual optimal meromorphic
  exact ⟨X.toChart, h1, h2, h3, h4, h5, h6, room⟩

/-- Project the weighted chart and its shape from the selected passage. -/
theorem exists_mixedSmallWeightedChart_over_geometry {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 0) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A ∧
      X.lead = g.leadingNode 0 ∧ X.leadCoeff = g.leadingCoeff 0 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, _⟩ :=
    exists_mixedSmallWeightedChart_over_geometry_with_passage G Q C hC word reg hreg A hA g
  exact ⟨X, h1, h2, h3, h4, h5, h6⟩

#print axioms exists_mixedSmallWeightedChart_over_geometry_with_passage

end Hilbert16.MixedLayers
