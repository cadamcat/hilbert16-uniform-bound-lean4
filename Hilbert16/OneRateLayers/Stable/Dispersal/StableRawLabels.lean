import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.OrdinaryCoefficientExists
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Raw functions of a stable jet by label

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

The root label is the central function: the actual holomorphic output on the
passage domain. Absent children are zero; terminal labels are holomorphic
representatives of their coefficient germs (zero for a zero germ). The other
prefix labels are supplied by the dispersal.

Source: `07-regular.tex:449–509`; `03-separation.tex:62–76`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}

/-- The central function of a stable jet: the complex jet of the passage output
at the complex passage point. Source: `07-regular.tex:62–136,449–451`. -/
def stableCentral (Φ : StableComplexPassage B) (Y : StableChartData A E) (word : List (Fin a)) :
    LiftedFunction (FlagLift F) (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) (stableCentralDomain Φ Y)
    (fun x => stableComplexJet Φ C word (Y.point x)) (isOpen_stableCentralDomain Φ Y)
    (analyticOnNhd_stableCentral Φ Y word)

/-- The raw function of a stable jet at a label, with the dispersal's prefix
functions at the remaining labels. -/
def stableRaw (Φ : StableComplexPassage B) (Y : StableChartData A E) (word : List (Fin a))
    (T : PacketTree m n b) (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) := by
  classical
  exact if α.1 = 0 then stableCentral Φ Y word
    else if labelAbsent T sign α then zeroLifted (FlagLift F) (n + k)
    else if h : α.1 = Fin.last m then
      ordinaryCoefficientLift
        (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m (leafExponent α h))))
        (FlagLift F)
    else prefixRaw sign α

theorem stableRaw_root (Φ : StableComplexPassage B) (Y : StableChartData A E) (word : List (Fin a))
    (T : PacketTree m n b) (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) : stableRaw Φ Y word T prefixRaw sign (PacketLabel.root m) = stableCentral Φ Y word := by
  unfold stableRaw
  exact if_pos (rfl : (PacketLabel.root m).1 = 0)

end Hilbert16.OneRateLayers
