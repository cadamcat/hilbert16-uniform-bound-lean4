import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
theorem smallPreChart_clock_lead {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (i : Fin (2)),
      ∀ l < g.leadingNode 0, clockCoefficients (A.clockExpression i) l = 0 := by
  intro i l hl
  have hprimary : clockCoefficients (A.clockExpression i) =
      (A.primary (g.primaryIndex i)).coefficient := by
    rw [g.primary_eq i]
    rfl
  rw [hprimary]
  fin_cases i
  · exact g.leading_before 0 l hl
  · have h01 : g.leadingNode 0 < g.leadingNode 1 := by
      simpa [otherMixedClock] using g.dominant_earlier
    exact g.leading_before 1 l (hl.trans h01)

end Hilbert16.MixedLayers
