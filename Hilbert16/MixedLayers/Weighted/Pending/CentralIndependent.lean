import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
/-!
# Independence of the weighted raw functions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. `IndependentBefore … 0` asks for equal values at points with equal ordinary parts and equal free coordinates
of every node of index `≥ 0`, i.e. at equal points (`Fin.addCases` on the coordinates); unfold
`LiftedFunction.IndependentBefore`, `centralLifted`, `ExactZeroCharts.holomorphicLiftedFunction`. -/
/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem MixedWeightedChart.centralLifted_independent (X : MixedWeightedChart word A) :
    X.centralLifted.IndependentBefore (fun l => (F.freeNode l).val) 0 := by
  intro r x y _ _ hOrd hFree
  have hxy : x = y := by
    funext i
    exact Fin.addCases (fun j => hOrd j)
      (fun j => hFree j (Nat.zero_le _)) i
  rw [hxy]


end Hilbert16.MixedLayers
