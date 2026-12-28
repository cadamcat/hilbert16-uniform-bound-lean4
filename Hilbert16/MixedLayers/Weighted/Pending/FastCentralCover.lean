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
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastCoverAngles
import Hilbert16.MixedLayers.Weighted.Pending.FastCoverClocks
import Hilbert16.OneRateLayers.ChartRestriction
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. The rate threshold joins those of `fastCentral_cover_clocks` (large real parts, polygon offset room) and
`fastCentral_cover_angles` (straight clocks, or the polygon angle and damping conditions) at the passage's threshold and offset. -/
/-- The far rooms up to the leading band map into the central domain. Source: `08-mixed.tex:100–305,1140–1151`. -/
theorem fastCentral_cover (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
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
                              j ≤ g.leadingNode 1 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  T.input z ∈ fastCentralDomain P κ := by
  intro W hW M p ε
  obtain ⟨H₁, hH₁, h₁⟩ := fastCentral_cover_clocks g κ P.threshold P.offset W hW M p ε
  obtain ⟨H₂, hH₂, h₂⟩ := fastCentral_cover_angles g κ P.offset W hW M p ε
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, fun e he => ?_,
    fun T hbox hrooms hM hb hp hε sign j z hj hz hR => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact hH₁ e he
    · exact hH₂ e he
  · have hR₁ : H₁.Ready T.path z.re := fun e he => hR e (List.mem_append_left _ he)
    have hR₂ : H₂.Ready T.path z.re := fun e he => hR e (List.mem_append_right _ he)
    obtain ⟨hord, hL, hWr, hK⟩ := h₁ T hbox hrooms hM hb hp (fun u _ => hε u) sign j z hj hz hR₁
    refine ⟨hord, ?_⟩
    rcases h₂ T hbox hrooms hM hb hp hε sign j z hj hz hR₂ with hs | ⟨hd, he⟩
    · exact Or.inl ⟨hL, hs, hWr⟩
    · exact Or.inr ⟨hL, hWr, hK, hd, he⟩

end Hilbert16.MixedLayers
