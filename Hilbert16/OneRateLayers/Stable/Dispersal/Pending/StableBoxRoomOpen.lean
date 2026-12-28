import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The stable box room is open

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
  {E : FlagChartExtension D}

private theorem isOpen_ordinaryDomain (Y : StableChartData A E) : IsOpen Y.ordinaryDomain := by
  unfold StableChartData.ordinaryDomain
  exact (E.domain_open.inter Y.clock.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

private theorem continuousOn_stableBoundedPointAt (Y : StableChartData A E) :
    ContinuousOn (stableBoundedPointAt Y) Y.ordinaryDomain := by
  have hbounded (j : Fin a) : ContinuousOn (Y.bounded j).value Y.ordinaryDomain := by
    refine (Y.bounded j).analytic.continuousOn.mono fun w hw => ?_
    unfold StableChartData.ordinaryDomain at hw
    exact Set.mem_iInter.mp hw.2 j
  have hlayout : ContinuousOn
      (fun w => stableComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold stableComplexLayout
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (hbounded j).smul
      (continuousOn_const : ContinuousOn
        (fun _ : ComplexSpace n => stableDirection (C.layout (Pi.single j (1 : ℝ)))) Y.ordinaryDomain)
  unfold stableBoundedPointAt
  exact continuous_snd.comp_continuousOn hlayout

/- Proof sketch. `Y.ordinaryDomain` is open (`E.domain_open`, `Y.clock.domain_open`, `(Y.bounded j).domain_open`, finite intersection). On it each `(Y.bounded j).value` is continuous (`(Y.bounded j).analytic.continuousOn`), so `stableBoundedPointAt Y` (`stableComplexLayout C` is a finite sum of scalar multiples of fixed vectors, followed by `Prod.snd`) is continuous on it; `stableBoundedBox` is open (strict inequalities of continuous norms). Conclude with `ContinuousOn.isOpen_inter_preimage`. -/
/-- The stable box room is open. -/
theorem isOpen_stableBoxRoom (B : StableLibrarySize N) (Y : StableChartData A E) :
    IsOpen (stableBoxRoom B Y) := by
  unfold stableBoxRoom
  refine (continuousOn_stableBoundedPointAt Y).isOpen_inter_preimage
    (isOpen_ordinaryDomain Y)
    (isOpen_stableBoundedBox S _ _)

end Hilbert16.OneRateLayers
