import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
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
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralCover
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralIndependent
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralReal
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralReference
import Hilbert16.MixedLayers.Weighted.Pending.SmallPassageBox
import Hilbert16.MixedLayers.Weighted.Pending.SmallPassageExists
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallZeroRates
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Existence of the central data of the small-damping pre-chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. The central value is the jet of the tree output `mixedSmallTreeOutput G` (free term plus the sum
of the ordered trees), which converges to a holomorphic bounded function on the small-slope clocks and the outer box
(`exists_mixedSmallPassage`, `lem:mixed-actual` for `c → 0`; the rates satisfy the zero-slope conditions by
`mixedSmall_zeroRates`), at the complex passage point, on the points of the inner chart ball with inner clocks
(`SmallCentralPassage/Defs.lean`); at real points it is the actual transfer by the real tree expansion
(`mixedSmall_tree_real`). The expansion domain carries the constant supplied by the leading transition of the retained
low-charge sum on balls about far fringe points (`smallCentral_transition`), so `expansion` holds by definition and
`expansion_cover` is that transition. -/
/-- The continued passage through the leading band and its finite expansion in the retained low-charge residues
exist for the small-damping presentations (`lem:mixed-actual`, the leading transition of the retained sum).
Source: `08-mixed.tex:209–305,677–690,1140–1151`. -/
theorem exists_mixedSmallCentralData_with_passage (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    (I : MixedSmallInputs G) (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) :
    ∃ Z : MixedSmallCentralData word g G I κ, ∃ P : MixedSmallPassage G, Z.freeDomain = smallFreeDomain P κ := by
  obtain ⟨P⟩ := exists_mixedSmallPassage G (mixedSmall_zeroRates g)
  have hbox := smallConstants_passage_box κ
  exact ⟨{
    centralDomain := smallCentralDomain P κ
    centralDomain_open := isOpen_smallCentralDomain P κ
    centralValue := smallCentralValue G A word
    central_analytic := analyticOnNhd_smallCentralValue P κ word hbox
    central_ordinary := fun _ hx => hx.1
    freeDomain := smallFreeDomain P κ
    freeDomain_open := isOpen_interior
    freeDomain_inside := fun _ hs => (interior_subset hs).1
    reference := smallCentral_reference P g κ
    real_central := smallCentral_real_mem P κ
    central_real := smallCentral_real P κ word hC hbox
    central_independent := smallCentral_independent P g κ word
    central_ball := smallCentral_ball P g κ word hbox
    central_cover := smallCentral_cover P g κ
    expansionDomain := smallExpansionDomain P g I κ word
    expansionDomain_sub := fun N ε p => smallExpansionDomain_sub P g I κ word N ε p
    expansion := fun N ε _ => ⟨smallExpansionConstant P g I κ word N ε, smallExpansionDomain_bound P g I κ word N ε⟩
    expansion_cover := fun N ε hε => by
      obtain ⟨C₀, ε₀, h₁, h₂, hb⟩ :=
        smallTransitionBalls_constant P g I κ word N ε (smallCentral_transition P g I κ word hbox N ε hε)
      refine ⟨C₀, ε₀, h₁, h₂, fun W hW M pw εm => ?_⟩
      obtain ⟨H, hH, hT⟩ := hb W hW M pw εm
      exact ⟨H, hH, fun T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx =>
        hT T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx⟩ }, P, rfl⟩

/-- Project the chart data of the same selected passage. -/
theorem exists_mixedSmallCentralData (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    (I : MixedSmallInputs G) (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a))
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) :
    Nonempty (MixedSmallCentralData word g G I κ) := by
  obtain ⟨Z, _⟩ := exists_mixedSmallCentralData_with_passage G Q I hC word g κ
  exact ⟨Z⟩

#print axioms exists_mixedSmallCentralData_with_passage

end Hilbert16.MixedLayers
