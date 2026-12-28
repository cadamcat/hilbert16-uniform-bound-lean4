import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralDefs
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastPreChartLeaves
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.UnbalancedMechanism
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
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
import Hilbert16.MixedLayers.Weighted.Pending.SourceCosineClock
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The pre-chart of the producer: every field of the weighted chart except the four pole margins,
with the shape of the retained ratio, the regularity of its formula and the source-cost control.
Source: `08-mixed.tex:519–770,771–1137,1138–1225`. -/
theorem exists_mixedFastWeightedPreChart_over_geometry_with_passage {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedPreChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism
    ∧ ∃ (κ : MixedFastConstants g Φ) (P : MixedFastPassage S),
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
    rfl, rfl, rfl, rfl, rfl, rfl, κ, passage, free⟩

/-- Project the chart data of the same selected passage. -/
theorem exists_mixedFastWeightedPreChart_over_geometry {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedPreChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, _⟩ :=
    exists_mixedFastWeightedPreChart_over_geometry_with_passage h G Q Φ C hC word reg hreg A hA g
  exact ⟨X, h1, h2, h3, h4, h5, h6⟩

/-- The fast-damping producer for a weighted chart with the canonical full-chart array.
Source: `08-mixed.tex:791–815,918–1137,1138–1225`.

Use charge cutoff `N_p <= epsilon 2^p` with `epsilon < 1/256`, keeping the domain's margin
`64(N_p+1) < |c|`; use separate small arguments `D` and `LD`. The ratio-fringe replacement is
made before dispersing these arguments when their first index equals the ratio node. -/
theorem exists_mixedFastWeightedChart_over_geometry_with_passage {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism
    ∧ ∃ (κ : MixedFastConstants g Φ) (P : MixedFastPassage S),
      X.freeDomain = fastFreeDomain P κ := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, room⟩ :=
    exists_mixedFastWeightedPreChart_over_geometry_with_passage h G Q Φ C hC word reg hreg A hA g
  exact ⟨X.toChart, h1, h2, h3, h4, h5, h6, room⟩

/-- Project the weighted chart and its shape from the selected passage. -/
theorem exists_mixedFastWeightedChart_over_geometry {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (g : MixedUnbalancedGeometry A 1) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A ∧
      X.lead = g.leadingNode 1 ∧ X.leadCoeff = g.leadingCoeff 1 ∧ X.binNode = g.ratioNode ∧
      X.binLimit = g.retirementNode.val + 1 ∧ X.sourceMechanism = g.sourceMechanism := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, _⟩ :=
    exists_mixedFastWeightedChart_over_geometry_with_passage h G Q Φ C hC word reg hreg A hA g
  exact ⟨X, h1, h2, h3, h4, h5, h6⟩


#print axioms exists_mixedFastWeightedChart_over_geometry_with_passage

end Hilbert16.MixedLayers
