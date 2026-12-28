import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/- Proof sketch. The slot `t = 0` has exponent `ν c - 0 • F_i` (`mixedExponent`, `ν ≠ 0`), whose node-`i` entry is
`ν c_i = ν A_L` (`mixedLeadCoeff`). -/
theorem charge_slot : ∀ ν ∈ mixedMainChargeSet S c₀, ∀ hν : 0 < ν,
    ∃ t, (X.baseRooms.presentation ν hν.le).exponent t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  intro ν hν hνpos
  have ht : 0 < X.baseRooms.size ν + m + 2 := by omega
  let t : Fin (X.baseRooms.size ν + m + 2) := ⟨0, ht⟩
  refine ⟨t, ?_⟩
  have hνne : ν ≠ 0 := ne_of_gt hνpos
  change (mixedExponent A ν (X.baseRooms.size ν) t) (mixedLeadNode A) = _
  simp [t, mixedExponent, hνne, mixedLeadCoeff]

end MixedComparableChart

end Hilbert16.MixedLayers
