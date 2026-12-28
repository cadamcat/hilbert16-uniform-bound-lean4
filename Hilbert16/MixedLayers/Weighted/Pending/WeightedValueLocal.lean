import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitSymbols.Jets
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Local form and jets of bin-weighted sums
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

/- Proof sketch. On `X.binAnnulus p` every bin `q` outside `{p - 1, p, p + 1}` has weight `0` (`binWeight_eq_zero_of_far`),
so the finsum defining `weightedValue` has support in that set (`finsum_eq_sum_of_support_subset`). -/
/-- On the annulus `p` the weighted value is the sum over the three bins meeting it.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem weightedValue_eq_sum (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    {x : ComplexSpace (n + k)} (hx : x ∈ X.binAnnulus p) :
    X.weightedValue ν hν s j hj α x =
      ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) * (X.rawPres ν hν s q).extract j hj α x := by
  classical
  unfold weightedValue
  have hsupport :
      Function.support
          (fun q : ℤ => (X.weight q x : ℂ) * (X.rawPres ν hν s q).extract j hj α x) ⊆
        ({p - 1, p, p + 1} : Finset ℤ) := by
    intro q hq
    simp only [Function.mem_support] at hq
    by_contra hqmem
    have hfar : q < p - 1 ∨ p + 1 < q := by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqmem
      omega
    have hzero : X.weight q x = 0 := by
      change binWeight q (binModulus X.extension X.binNode x) = 0
      exact binWeight_eq_zero_of_far hx.2 hfar
    apply hq
    simp [hzero]
  rw [finsum_eq_sum_of_support_subset _ hsupport]


end MixedWeightedChart

end Hilbert16.MixedLayers
