import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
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
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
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
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.SmallResidues
import Hilbert16.MixedLayers.TerminalRecipe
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
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralCover
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralIndependent
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralReal
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralReference
import Hilbert16.MixedLayers.Weighted.Pending.SmallChargeSlot
import Hilbert16.MixedLayers.Weighted.Pending.SmallClockLead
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
import Hilbert16.MixedLayers.Weighted.Pending.SmallPassageBox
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
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SourceCosineClock
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The small-slope chart as a formula of its constants

The weighted chart of small slope is a definite record: it is computed
from the primary geometry, the tree coefficients, the constants of the
cutoffs and one continued passage. A retest reads these formulas again.
Source: `08-mixed.tex:519–770,1138–1225,1366–1423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
  {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}

private theorem small_inner_ball (κ : MixedSmallConstants g G) :
    Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ⊆ (fastExtension D).domain := fun _ hw =>
  (κ.ball_inside (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hw)).1.1.1

/-- The analytic inputs of the small-slope chart. They depend on the tree
coefficients and on the signs of the rates, not on the flag.
Source: `08-mixed.tex:349–358,519–770`. -/
theorem smallSourceInputs (H : MixedSmallRateData S) (G : MixedTreeCoefficients S) : MixedSmallInputs G :=
  let R := mixedSmallResidueCalculus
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
  ⟨R, H, J, P, Z, N, V, W, actual, optimal, mixedRetainedMeromorphicControl R J⟩

/-- The central data computed from one continued passage.
Source: `08-mixed.tex:209–305,677–690,1140–1151`. -/
def smallCentralData (P : MixedSmallPassage G) (g : MixedUnbalancedGeometry A 0)
    (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (compatible : (mixedTreeSize G).Compatible C) : MixedSmallCentralData word g G I κ where
  centralDomain := smallCentralDomain P κ
  centralDomain_open := isOpen_smallCentralDomain P κ
  centralValue := smallCentralValue G A word
  central_analytic := analyticOnNhd_smallCentralValue P κ word (smallConstants_passage_box κ)
  central_ordinary := fun _ hx => hx.1
  freeDomain := smallFreeDomain P κ
  freeDomain_open := isOpen_interior
  freeDomain_inside := fun _ hs => (interior_subset hs).1
  reference := smallCentral_reference P g κ
  real_central := smallCentral_real_mem P κ
  central_real := smallCentral_real P κ word compatible (smallConstants_passage_box κ)
  central_independent := smallCentral_independent P g κ word
  central_ball := smallCentral_ball P g κ word (smallConstants_passage_box κ)
  central_cover := smallCentral_cover P g κ
  expansionDomain := smallExpansionDomain P g I κ word
  expansionDomain_sub := fun N ε p => smallExpansionDomain_sub P g I κ word N ε p
  expansion := fun N ε _ => ⟨smallExpansionConstant P g I κ word N ε, smallExpansionDomain_bound P g I κ word N ε⟩
  expansion_cover := fun N ε hε => by
    obtain ⟨C₀, ε₀, h₁, h₂, hb⟩ :=
      smallTransitionBalls_constant P g I κ word N ε (smallCentral_transition P g I κ word (smallConstants_passage_box κ) N ε hε)
    refine ⟨C₀, ε₀, h₁, h₂, fun W hW M pw εm => ?_⟩
    obtain ⟨H, hH, hT⟩ := hb W hW M pw εm
    exact ⟨H, hH, fun T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx =>
      hT T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx⟩

/-- The pre-chart of small slope at the given constants and passage.
Source: `08-mixed.tex:519–770,1138–1225`. -/
def smallSourcePreChart (P : MixedSmallPassage G) (g : MixedUnbalancedGeometry A 0)
    (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (compatible : (mixedTreeSize G).Compatible C) : MixedWeightedPreChart word A where
  baseExtension := fastExtension D
  baseData := fastChartData A
  radius := κ.radius
  radius_pos := κ.radius_pos
  ball_inside := κ.ball_inside
  centralDomain := (smallCentralData P g I κ word compatible).centralDomain
  centralDomain_open := (smallCentralData P g I κ word compatible).centralDomain_open
  centralValue := (smallCentralData P g I κ word compatible).centralValue
  central_analytic := (smallCentralData P g I κ word compatible).central_analytic
  central_ordinary := (smallCentralData P g I κ word compatible).central_ordinary
  freeDomain := (smallCentralData P g I κ word compatible).freeDomain
  freeDomain_open := (smallCentralData P g I κ word compatible).freeDomain_open
  freeDomain_inside := (smallCentralData P g I κ word compatible).freeDomain_inside
  reference := (smallCentralData P g I κ word compatible).reference
  real_central := (smallCentralData P g I κ word compatible).real_central
  central_real := (smallCentralData P g I κ word compatible).central_real
  nodes_pos := Fin.pos g.ratioNode
  lead := g.leadingNode 0
  leadCoeff := g.leadingCoeff 0
  leadCoeff_pos := g.leading_pos 0
  clock_lead := smallPreChart_clock_lead g
  central_independent := (smallCentralData P g I κ word compatible).central_independent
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
  poleInverseRadius_positive := fun ν _ => div_pos I.meromorphic.radius_positive (by positivity)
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
  central_ball := (smallCentralData P g I κ word compatible).central_ball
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
  central_cover := (smallCentralData P g I κ word compatible).central_cover
  lead_child := smallPreChart_lead_child g G I κ word
  expansionDomain := (smallCentralData P g I κ word compatible).expansionDomain
  expansionDomain_sub := (smallCentralData P g I κ word compatible).expansionDomain_sub
  expansion := (smallCentralData P g I κ word compatible).expansion
  expansion_cover := fun N ε hε => by
    obtain ⟨C₀, ε₀, h₁, h₂, h⟩ := (smallCentralData P g I κ word compatible).expansion_cover N ε hε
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
    g.enteringSpeedCostControl_restrict (fastExtension D) κ.radius_pos (small_inner_ball κ) j hjk node cos hsrc

/-- The weighted chart of small slope at the given constants and passage. -/
def smallSourceChart (P : MixedSmallPassage G) (g : MixedUnbalancedGeometry A 0)
    (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (compatible : (mixedTreeSize G).Compatible C) : MixedWeightedChart word A :=
  (smallSourcePreChart P g I κ word compatible).toChart

#print axioms smallSourceChart
end Hilbert16.MixedLayers
