import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLaterBound.LaterBoundBall
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/- Proof sketch. As `MixedComparableChart.later_bound` (Pending/ProportionalFields.lean), with both `Θ`'s, `δ` and `h₀` moving by
at most `1/16`-fractions on the polydisc and `X.baseRooms.wide_bounded`. -/
theorem later_bound : ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ x ∈ ((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j,
      (∀ t, (X.baseRooms.presentation ν hν).Early (j + 1) t → ¬ (X.baseRooms.presentation ν hν).Early j t →
        ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ ρ / 4) →
      ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
        y.2 = ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).2 →
        (∀ t, ‖y.1 t - ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
        y ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ∧
          ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  exact SeparatedFieldsLaterBoundDiagnostic.later_bound_restrictBall X

end MixedSeparatedChart

end Hilbert16.MixedLayers
