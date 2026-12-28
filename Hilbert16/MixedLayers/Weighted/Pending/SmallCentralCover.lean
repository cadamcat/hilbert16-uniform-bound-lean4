import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralCover.Angles
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralCover.Clocks
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralCover.Slope
import Hilbert16.OneRateLayers.ChartRestriction
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. The rate threshold joins those of `smallCentral_cover_clocks` (large real parts, polygon offset room),
`smallCentral_cover_slope` (small slope `W / L` in modulus and real part) and `smallCentral_cover_angles` (polygon angle and
damping conditions) at the passage's threshold and offset. -/
/-- The far rooms up to the leading band map into the central domain. Source: `08-mixed.tex:100–305,1140–1151`. -/
theorem smallCentral_cover {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) :
    ∀ (W : PacketRequest m n k b),
      2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 0 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  T.input z ∈ smallCentralDomain P κ := by
  intro W hW M p ε
  have hW₀ : 2 + fastExtraWeight g ≤ W.minimumSideWeight := by
    have := smallSlopeWeight_nonneg g
    linarith
  obtain ⟨H₁, hH₁, h₁⟩ := smallCentral_cover_clocks g κ P.threshold P.offset W hW₀ M p ε
  obtain ⟨H₂, hH₂, h₂⟩ := smallCentral_cover_slope g κ W hW M p ε
  obtain ⟨H₃, hH₃, h₃⟩ := smallCentral_cover_angles g κ P.offset W hW₀ M p ε
  refine ⟨⟨H₁.comparisons ++ (H₂.comparisons ++ H₃.comparisons)⟩, fun e he => ?_,
    fun T hbox hrooms hM hb hp hε sign j z hj hz hR => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact hH₁ e he
    · rcases List.mem_append.1 he with he | he
      · exact hH₂ e he
      · exact hH₃ e he
  · have hR₁ : H₁.Ready T.path z.re := fun e he => hR e (List.mem_append_left _ he)
    have hR₂ : H₂.Ready T.path z.re := fun e he =>
      hR e (List.mem_append_right _ (List.mem_append_left _ he))
    have hR₃ : H₃.Ready T.path z.re := fun e he =>
      hR e (List.mem_append_right _ (List.mem_append_right _ he))
    obtain ⟨hord, hL, hWr, hK⟩ := h₁ T hbox hrooms hM hb hp hε sign j z hj hz hR₁
    obtain ⟨hn, hr⟩ := h₂ T hbox hrooms hM hb hp hε sign j z hj hz hR₂
    obtain ⟨hd, he⟩ := h₃ T hbox hrooms hM hb hp hε sign j z hj hz hR₃
    refine ⟨hord, ⟨hL, hWr, hK, hd, he⟩, ?_, ?_⟩
    · rw [one_mul]
      exact hn
    · rw [one_mul]
      exact hr

end Hilbert16.MixedLayers
