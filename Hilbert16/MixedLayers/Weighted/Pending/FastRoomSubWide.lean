import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem mixedFastChartDomain_sub_double_parameterRadius
    {S : MixedSpec} {N M : ℕ} {ρ : ℝ} {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N M ρ) :
    x ∈ mixedFastChartDomain S N M (2 * ρ) := by
  rcases hx with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨h₁, h₂, h₃, ?_, h₅, h₆⟩
  have hnorm : 0 ≤ ‖x.2.2 - complexify S.parameterCenter‖ := norm_nonneg _
  linarith

/-- The rooms lie in the wide rooms. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem fastPresRoom_sub_wide {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S)
    (ε r ra rs rp ν : ℝ) (s : Bool) (p : ℤ) :
    fastPresRoom g Y Φ ε r ra rs rp ν s p ⊆ fastPresWideRoom g Y Φ ε r ra rs rp ν s p := by
  intro y hy
  simp only [fastPresRoom, Set.mem_setOf_eq] at hy
  simp only [fastPresWideRoom, Set.mem_setOf_eq]
  rcases hy with ⟨hOrd, hAmp, hState, hParam, hSlots, hUnit, hStage, hEps⟩
  refine ⟨hOrd, ?_, ?_, ?_, ?_, hUnit, ?_, hEps⟩
  · have hnorm : 0 ≤ ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ := norm_nonneg _
    linarith
  · have hnorm : 0 ≤ ‖(fastCoefficientPoint Y y.2).2.2.1‖ := norm_nonneg _
    linarith
  · have hnorm : 0 ≤ ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ := norm_nonneg _
    linarith
  · intro t
    have hnorm : 0 ≤ ‖y.1 t‖ := norm_nonneg _
    linarith [hSlots t]
  · intro hs
    rcases hStage hs with ⟨hRegular, hDomain, hPole⟩
    refine ⟨hRegular, mixedFastChartDomain_sub_double_parameterRadius hDomain, ?_⟩
    intro z hz
    apply hPole z
    have hnorm : 0 ≤ ‖fastSlotAt g y.1 .shift trivial‖ := norm_nonneg _
    linarith

end Hilbert16.MixedLayers
