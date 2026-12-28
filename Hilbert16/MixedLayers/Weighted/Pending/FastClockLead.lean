import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
theorem fastPreChart_clock_lead {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (i : Fin (2)),
      ∀ l < g.leadingNode 1, clockCoefficients (A.clockExpression i) l = 0 := by
  intro i
  fin_cases i
  · intro l hl
    have hnode : g.leadingNode 1 < g.leadingNode 0 := by
      simpa [otherMixedClock] using g.dominant_earlier
    change clockCoefficients (A.clockExpression 0) l = 0
    rw [g.primary_eq 0]
    exact g.leading_before 0 l (hl.trans hnode)
  · intro l hl
    change clockCoefficients (A.clockExpression 1) l = 0
    rw [g.primary_eq 1]
    exact g.leading_before 1 l hl

end Hilbert16.MixedLayers
