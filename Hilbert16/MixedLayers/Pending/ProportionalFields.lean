import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.ProportionalFieldsArrayBefore
import Hilbert16.MixedLayers.Pending.ProportionalFieldsCentralCover
import Hilbert16.MixedLayers.Pending.ProportionalFieldsChargeSlot
import Hilbert16.MixedLayers.Pending.ProportionalFieldsClockLead
import Hilbert16.MixedLayers.Pending.ProportionalFieldsExponentBefore
import Hilbert16.MixedLayers.Pending.ProportionalFieldsLaterBound
import Hilbert16.MixedLayers.Pending.ProportionalFieldsValueZero
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
/-!
# Facts of a proportional chart choice in the form of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/-- The terminal coefficient germs are the germs of the band-`m` extractions of the base presentations (the restricted
and base presentations have the same extractions). -/
theorem leaf_base (hC : (mixedTreeSize G).Compatible C) : ∀ sign (e : Space m),
    ((mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A) sign).coeff (exponentOfCoordinates m e) =
    ordinaryGermAt b (fun t => if hν : 0 ≤ mixedLeadCharge A e then
      (X.baseRooms.presentation _ hν).extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) else 0) :=
  fun sign e => X.terminalArray_coeff_eq hC sign e


end MixedComparableChart

end Hilbert16.MixedLayers
