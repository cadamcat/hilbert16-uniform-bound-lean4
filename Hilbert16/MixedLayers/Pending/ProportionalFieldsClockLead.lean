import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/- Proof sketch. `clockCoefficients (A.clockExpression 0) = (mixedPrimary A).coefficient` (`mixed_first_clock_primary A`), which
vanishes below `mixedLeadNode A` (`(mixedPrimary A).positive_leading.choose_spec.2`); the second clock is `c₀ •` it
(`X.proportional`). -/
include X in
theorem clock_lead : ∀ (i : Fin 2) (l : Fin m), l < mixedLeadNode A → clockCoefficients (A.clockExpression i) l = 0 := by
  intro i l hl
  have hprimary : clockCoefficients (A.clockExpression 0) l = (mixedPrimary A).coefficient l := by
    have h := (mixed_first_clock_primary A).choose_spec
    conv_lhs => rw [h]
    rfl
  have hlead : (mixedPrimary A).coefficient l = 0 :=
    (mixedPrimary A).positive_leading.choose_spec.2 l hl
  have hfirst : clockCoefficients (A.clockExpression 0) l = 0 := hprimary.trans hlead
  have hsecond : clockCoefficients (A.clockExpression 1) l = 0 := by
    have h := congrFun X.proportional l
    simpa [hfirst] using h
  fin_cases i
  · exact hfirst
  · exact hsecond

end MixedComparableChart

end Hilbert16.MixedLayers
