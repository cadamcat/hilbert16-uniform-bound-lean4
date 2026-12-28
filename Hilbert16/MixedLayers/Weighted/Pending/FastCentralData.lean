import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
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
import Hilbert16.MixedLayers.FastCentralDefs
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralBall
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralCover
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralReal
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralRealMem
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralReference
import Hilbert16.MixedLayers.Weighted.Pending.FastPassageBox
import Hilbert16.MixedLayers.Weighted.Pending.FastPassageExists
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTransition
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Existence of the central data of the fast-damping pre-chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. The central value is the jet of the continued passage `exists_mixedFastPassage` (holomorphic on the outer
clocks and coefficient box, `lem:mixed-actual`) at the complex passage point, on the points of the inner chart ball with inner
clocks (`FastCentralPassage/Defs.lean`). The expansion domain carries the constant supplied by the leading transition on balls
about far fringe points (`fastCentral_transition`, `lem:mixed-fast-transition`), so `expansion` holds by definition and
`expansion_cover` is that transition. -/
/-- The continued passage through the leading band and its finite fast-damping expansion exist for the
fast-damping presentations (`lem:mixed-actual`, `lem:mixed-fast-transition`).
Source: `08-mixed.tex:209–305,918–1006,1140–1151`. -/
theorem exists_mixedFastCentralData_with_passage (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S) (hC : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (κ : MixedFastConstants g Φ) : ∃ Z : MixedFastCentralData word g Φ κ, ∃ P : MixedFastPassage S, Z.freeDomain = fastFreeDomain P κ := by
  obtain ⟨P⟩ := exists_mixedFastPassage h
  have hbox := fastConstants_passage_box h κ
  exact ⟨{
    centralDomain := fastCentralDomain P κ
    centralDomain_open := isOpen_fastCentralDomain P κ
    centralValue := fastCentralValue P A word
    central_analytic := analyticOnNhd_fastCentralValue P κ word hbox
    central_ordinary := fun _ hx => hx.1
    freeDomain := fastFreeDomain P κ
    freeDomain_open := isOpen_interior
    freeDomain_inside := fun _ hs => (interior_subset hs).1
    reference := fastCentral_reference P g κ
    real_central := fastCentral_real_mem P κ
    central_real := fastCentral_real P κ word hbox
    central_independent := fastCentral_independent P g κ word
    central_ball := fastCentral_ball P g κ word hbox
    central_cover := fastCentral_cover P g κ
    expansionDomain := fastExpansionDomain P g Φ κ word
    expansionDomain_sub := fun N ε p => fastExpansionDomain_sub P g Φ κ word N ε p
    expansion := fun N ε _ => ⟨fastExpansionConstant P g Φ κ word N ε, fastExpansionDomain_bound P g Φ κ word N ε⟩
    expansion_cover := fun N ε hε => by
      obtain ⟨C₀, ε₀, h₁, h₂, hb⟩ :=
        fastTransitionBalls_constant P g Φ κ word N ε (fastCentral_transition h P g Φ κ word hbox N ε hε)
      refine ⟨C₀, ε₀, h₁, h₂, fun W hW M pw εm => ?_⟩
      obtain ⟨H, hH, hT⟩ := hb W hW M pw εm
      exact ⟨H, hH, fun T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx =>
        hT T t₁ t₂ t₃ t₄ t₅ t₆ sign z hz hR p Wb hWb hbin hsc x hx⟩ }, P, rfl⟩

/-- Project the chart data of the same selected passage. -/
theorem exists_mixedFastCentralData (h : S.damped = true) (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S) (hC : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (κ : MixedFastConstants g Φ) : Nonempty (MixedFastCentralData word g Φ κ) := by
  obtain ⟨Z, _⟩ := exists_mixedFastCentralData_with_passage h G Q Φ hC word g κ
  exact ⟨Z⟩

#print axioms exists_mixedFastCentralData_with_passage

end Hilbert16.MixedLayers
