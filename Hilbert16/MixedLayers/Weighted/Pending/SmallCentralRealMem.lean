import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.ChartRestriction
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof (mechanical port). As `fastCentral_real_mem` (`FastCentralRealMem.lean`, proved; same proof with `smallFreeDomain`): a
real point of the restricted real flag domain is `Fin.append t s` with `t` in the real ball and `s ∈ smallFreeDomain P κ ⊆`
the set defining it (`interior_subset`). -/
/-- Real points over the free domain are central. Source: `08-mixed.tex:209–305,1138–1155`. -/
theorem smallCentral_real_mem {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) :
    ∀ x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos) (smallFreeDomain P κ),
      complexify x ∈ smallCentralDomain P κ := by
  intro x hx
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b ((fastExtension D).restrict κ.radius κ.radius_pos).radius := hx.1
  have hs : s ∈ smallFreeDomain P κ := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  rw [← hsplit]
  exact (interior_subset hs).2 t ht

end Hilbert16.MixedLayers
