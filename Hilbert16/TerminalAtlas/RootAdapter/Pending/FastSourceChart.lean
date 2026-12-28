import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralDefs
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastChartConstruction
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastPreChartLeaves
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.UnbalancedMechanism
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.CostControl
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastArrayBefore
import Hilbert16.MixedLayers.Weighted.Pending.FastBinChildBall
import Hilbert16.MixedLayers.Weighted.Pending.FastBinIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastBinTransitionEstimate
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralBall
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralCover
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralReal
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralReference
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeSlot
import Hilbert16.MixedLayers.Weighted.Pending.FastClockLead
import Hilbert16.MixedLayers.Weighted.Pending.FastExponentBefore
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalAgree
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalBinSnoc
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalZeroSectionBound
import Hilbert16.MixedLayers.Weighted.Pending.FastLeadChild
import Hilbert16.MixedLayers.Weighted.Pending.FastMonoidFinite
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose
import Hilbert16.MixedLayers.Weighted.Pending.FastPassageBox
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
import Hilbert16.MixedLayers.Weighted.Pending.FastTransition
import Hilbert16.MixedLayers.Weighted.Pending.FastValueZero
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SourceCosineClock
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The fast chart as a formula of its constants

The weighted chart of fast damping is a definite record: it is computed
from the primary geometry, the compatible charts, the constants of the
cutoffs and one continued passage. A retest reads these formulas again.
Source: `08-mixed.tex:771–815,918–1225,1366–1423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
  {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}

private theorem fast_inner_ball (κ : MixedFastConstants g Φ) :
    Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) ⊆ (fastExtension D).domain := fun _ hw =>
  (κ.ball_inside (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hw)).1.1.1

/-- The central data computed from one continued passage.
Source: `08-mixed.tex:209–305,918–1006,1140–1151`. -/
def fastCentralData (h : S.damped = true) (P : MixedFastPassage S) (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    MixedFastCentralData word g Φ κ where
  centralDomain := fastCentralDomain P κ
  centralDomain_open := isOpen_fastCentralDomain P κ
  centralValue := fastCentralValue P A word
  central_analytic := analyticOnNhd_fastCentralValue P κ word (fastConstants_passage_box h κ)
  central_ordinary := fun _ hx => hx.1
  freeDomain := fastFreeDomain P κ
  freeDomain_open := isOpen_interior
  freeDomain_inside := fun _ hs => (interior_subset hs).1
  reference := fastCentral_reference P g κ
  real_central := fastCentral_real_mem P κ
  central_real := fastCentral_real P κ word (fastConstants_passage_box h κ)
  central_independent := fastCentral_independent P g κ word
  central_ball := fastCentral_ball P g κ word (fastConstants_passage_box h κ)
  central_cover := fastCentral_cover P g κ
  expansionDomain := fastExpansionDomain P g Φ κ word
  expansionDomain_sub := fun N ε p => fastExpansionDomain_sub P g Φ κ word N ε p
  expansion := fun N ε _ => ⟨fastExpansionConstant P g Φ κ word N ε, fastExpansionDomain_bound P g Φ κ word N ε⟩
  expansion_cover := fun N ε hε => by
    obtain ⟨C₀, ε₀, h₁, h₂, hb⟩ :=
      fastTransitionBalls_constant P g Φ κ word N ε (fastCentral_transition h P g Φ κ word (fastConstants_passage_box h κ) N ε hε)
    refine ⟨C₀, ε₀, h₁, h₂, fun W hW M pw εm => ?_⟩
    obtain ⟨H, hH, hT⟩ := hb W hW M pw εm
    exact ⟨H, hH, fun T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx =>
      hT T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx⟩

/-- The pre-chart of fast damping at the given constants and passage.
Source: `08-mixed.tex:771–815,918–1225`. -/
def fastSourcePreChart (h : S.damped = true) (P : MixedFastPassage S) (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    MixedWeightedPreChart word A where
  baseExtension := fastExtension D
  baseData := fastChartData A
  radius := κ.radius
  radius_pos := κ.radius_pos
  ball_inside := κ.ball_inside
  centralDomain := (fastCentralData h P g Φ κ word).centralDomain
  centralDomain_open := (fastCentralData h P g Φ κ word).centralDomain_open
  centralValue := (fastCentralData h P g Φ κ word).centralValue
  central_analytic := (fastCentralData h P g Φ κ word).central_analytic
  central_ordinary := (fastCentralData h P g Φ κ word).central_ordinary
  freeDomain := (fastCentralData h P g Φ κ word).freeDomain
  freeDomain_open := (fastCentralData h P g Φ κ word).freeDomain_open
  freeDomain_inside := (fastCentralData h P g Φ κ word).freeDomain_inside
  reference := (fastCentralData h P g Φ κ word).reference
  real_central := (fastCentralData h P g Φ κ word).real_central
  central_real := (fastCentralData h P g Φ κ word).central_real
  nodes_pos := Fin.pos g.ratioNode
  lead := g.leadingNode 1
  leadCoeff := g.leadingCoeff 1
  leadCoeff_pos := g.leading_pos 1
  clock_lead := fastPreChart_clock_lead g
  central_independent := (fastCentralData h P g Φ κ word).central_independent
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
  central_ball := (fastCentralData h P g Φ κ word).central_ball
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
  central_cover := (fastCentralData h P g Φ κ word).central_cover
  lead_child := fastPreChart_lead_child h g Φ κ word
  expansionDomain := (fastCentralData h P g Φ κ word).expansionDomain
  expansionDomain_sub := (fastCentralData h P g Φ κ word).expansionDomain_sub
  expansion := (fastCentralData h P g Φ κ word).expansion
  expansion_cover := (fastCentralData h P g Φ κ word).expansion_cover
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
    g.enteringSpeedCostControl_restrict (fastExtension D) κ.radius_pos (fast_inner_ball κ) j hjk node cos hsrc

/-- The weighted chart of fast damping at the given constants and passage. -/
def fastSourceChart (h : S.damped = true) (P : MixedFastPassage S) (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    MixedWeightedChart word A := (fastSourcePreChart h P g Φ κ word).toChart

#print axioms fastSourceChart
end Hilbert16.MixedLayers
