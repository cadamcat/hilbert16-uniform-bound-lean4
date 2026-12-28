import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerCentralAnalytic
import Hilbert16.OneRateLayers.Pending.LayerCentralOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryCoefficientExists
import Hilbert16.Retest.FormalArray
/-!
# Raw functions of a layer jet by label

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
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}
  {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}

/-- The central function of a layer jet: the complex jet of the passage output
at the complex passage point. Source: `07-regular.tex:62–136,449–451`. -/
def layerCentral (Φ : LayerComplexPassage B) (Y : LayerChartData A E) (word : List (Fin a)) :
    LiftedFunction (FlagLift F) (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) (layerCentralDomain Φ Y)
    (fun x => layerComplexJet Φ C word (Y.point x)) (isOpen_layerCentralDomain Φ Y)
    (analyticOnNhd_layerCentral Φ Y word)

/-- A holomorphic representative of an ordinary coefficient germ, the zero
function for the zero germ. -/
def flagCoefficient (c : ComplexOrdinaryGerm b) : OrdinaryCoefficient n b c := by
  classical
  exact if h : c = 0 then
    { domain := univ
      domain_open := isOpen_univ
      contains_germ := mem_univ _
      value := fun _ => 0
      analytic := analyticOnNhd_const
      coefficient_germ := by rw [h]; rfl }
  else (nonempty_ordinaryCoefficient c).some

theorem flagCoefficient_value_of_eq_zero {c : ComplexOrdinaryGerm b} (h : c = 0) :
    (flagCoefficient c).value = fun _ => 0 := by
  unfold flagCoefficient
  rw [dif_pos h]

/-- The raw function of a layer jet at a label, with the dispersal's prefix
functions at the remaining labels. -/
def layerRaw (Φ : LayerComplexPassage B) (Y : LayerChartData A E) (word : List (Fin a))
    (T : PacketTree m n b) (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) := by
  classical
  exact if α.1 = 0 then layerCentral Φ Y word
    else if labelAbsent T sign α then zeroLifted (FlagLift F) (n + k)
    else if h : α.1 = Fin.last m then
      ordinaryCoefficientLift
        (flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m (leafExponent α h))))
        (FlagLift F)
    else prefixRaw sign α

theorem layerRaw_root (Φ : LayerComplexPassage B) (Y : LayerChartData A E) (word : List (Fin a))
    (T : PacketTree m n b) (prefixRaw : Bool → PacketLabel m → LiftedFunction (FlagLift F) (n + k))
    (sign : Bool) : layerRaw Φ Y word T prefixRaw sign (PacketLabel.root m) = layerCentral Φ Y word := by
  unfold layerRaw
  exact if_pos (rfl : (PacketLabel.root m).1 = 0)

end Hilbert16.OneRateLayers
