import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestTailPrefixShift
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The complete coefficient array of one original owning child -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {X : PacketTree E.m (E.n+q) (Fin.append E.b u)} {Y : PacketTree D.m (D.n+q) (Fin.append D.b u)}

/-- Each complete original owning child has its retained formal array. -/
theorem owningSliceArray_retained (retained : p.IndependentArrays π base X Y)
    (sign : Bool) (j : Fin E.m) (a : ℝ) :
    (owningSliceArray Y sign (p.node j) a).toHahnSeries =
      p.independentReindexSeries π base (owningSliceArray X sign j a).toHahnSeries := by
  rw [owningSliceArray_series,owningSliceArray_series,(p.independentArrays_iff_series π base X Y).mp retained sign]
  exact p.independentReindex_owningSlice π base j a _

#print axioms owningSliceArray_retained

end Hilbert16.CleanRoom.Retention
