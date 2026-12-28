import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.ChartRestriction
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. As `complexify_mem_mixedCentralDomain` (`MixedLayers/Pending/MixedRawJetFacts.lean`): with
`t := fun j => x (Fin.castAdd k j)` (in the real ball of the restricted extension) and
`s := fun j => x (Fin.natAdd n j) ∈ fastFreeDomain P κ ⊆` the defining set (`interior_subset`), the defining property
at `t` gives `complexify (Fin.append t s) ∈ fastCentralDomain P κ`, and `Fin.append t s = x`
(`Fin.append_castAdd_natAdd`-type identity, funext with `Fin.addCases`). -/
/-- Real points over the free domain are central. -/
theorem fastCentral_real_mem (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    ∀ x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos) (fastFreeDomain P κ),
      complexify x ∈ fastCentralDomain P κ := by
  intro x hx
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b ((fastExtension D).restrict κ.radius κ.radius_pos).radius := hx.1
  have hs : s ∈ fastFreeDomain P κ := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  rw [← hsplit]
  exact (interior_subset hs).2 t ht

end Hilbert16.MixedLayers
