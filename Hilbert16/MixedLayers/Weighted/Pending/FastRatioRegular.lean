import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# Regularity of the retained ratio on the meromorphic bands (fast charts)

At the ready room points of the meromorphic bands the retained formula of the fast-damping data is regular.
Source: `08-mixed.tex:120–126,544–548,1170–1175`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


/-- The retained formula is regular at the ready room points of the meromorphic bands. Source: `08-mixed.tex:120–126,544–548,1170–1175`. -/
theorem fastPreChart_ratio_regular (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 1 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
          ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
            ∃ (H : RateThreshold m),
              (∀ e ∈ H.comparisons, ChartComparison e) ∧
                ∀ (T : PacketTest F n b W),
                  ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
                      ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
                    ∀ (sign : Bool),
                      ∀ z ∈ (T.geometry.room sign j).domain,
                        H.Ready T.path z.re →
                          (ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T ∨
                            ∃ p : ℤ, T.input z ∈
                              ((fastStagePres g Φ κ word ν hν false p).restrictBall κ.radius κ.radius_pos).extractDomain
                                j.val) →
                          (fastPoleRatio g (fastExtension D)).Regular
                            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val (T.input z)) := by
  classical
  intro ν hν j _ hjk W hW M pw εm
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  obtain ⟨K₁, hK₁⟩ := fastFactor_bound_restrict g Φ κ ν hν
  have hW' : ∀ t (ht : flagFirstIndex (B.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (B.exponent t), ht⟩ then 0
        else B.exponent t l / B.exponent t ⟨flagFirstIndex (B.exponent t), ht⟩| ≤ W.minimumSideWeight := by
    intro t ht
    have := fastExtraWeight_bound g ν hν t ht
    linarith
  obtain ⟨H, hH, hsmall⟩ := presentation_argument_small_box B
    ((fastExtension D).restrict κ.radius κ.radius_pos).domain W K₁ hK₁ hW' M pw εm κ.slot_pos
  refine ⟨H, hH, ?_⟩
  intro T hT sign z hz hready hroom
  rcases hroom with hCR | ⟨p, hp⟩
  · obtain ⟨hbox, -, -, -, -, -, -, hc, hbuf, hpoly, herr, -, -⟩ := hT
    have harg := hsmall T hCR hbox hc hbuf hpoly herr sign j z hz hready
    have hslot : ∀ t, ‖(B.pointAt j.val (T.input z)).1 t‖ ≤ 2 * κ.slot := by
      intro t
      by_cases he : B.Early j.val t
      · have h0 : (B.pointAt j.val (T.input z)).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]; linarith [κ.slot_pos]
      · have h1 : (B.pointAt j.val (T.input z)).1 t = B.argument t (T.input z) := by
          simp [FlagPresentation.pointAt, he]
        rw [h1]; linarith [harg t he, κ.slot_pos]
    exact (fastRatio_norm_bounds g Φ κ ν hν j.val (T.input z) hjk hslot).1
  · obtain ⟨-, -, -, -, -, -, hst, -⟩ := hp.2.1
    exact (hst rfl).1

end Hilbert16.MixedLayers
