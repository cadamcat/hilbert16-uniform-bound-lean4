import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeadChild
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.ProportionalFieldsLaterBound.LaterBoundBall
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/- Proof sketch. As the Taylor bound (`mixedValue_smallTaylorCoeff_bound`, Pending/MixedTaylorBound.lean): `ρ := min 1 (radius ν / 4)
… ` with `Θ` changing by at most `1/16` on the polydisc; at `x` in the band-`j` extraction domain `|Θ(pointAt j x)| < 1/4`, and the
current arguments (`≤ ρ/4`) change `Θ` by at most `1/16` from `pointAt j x` to `pointAt (j+1) x`; the polydisc stays in the wide
room (`|Θ| < 1/2`, `|h₀| < 2ρ_ν`, `|H| < 2 Hb`, coefficient point unchanged in the `5/4` box); bound from `X.baseRooms.wide_bounded`
(clock slots `≤ 1` on the polydisc: they are `0` or current/late arguments of modulus `≤ ρ/4 + ρ ≤ 1`… if a clock slot is late,
its actual value is bounded by the band estimate; restrict to `j > lead`, where all clock slots are early). -/
theorem later_bound : ∀ ν (hν : 0 ≤ ν) (j : ℕ), (mixedLeadNode A).val < j → ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ x ∈ ((X.baseRooms.presentation ν hν).restrictBall X.radius X.radius_pos).extractDomain j,
      (∀ t, (X.baseRooms.presentation ν hν).Early (j + 1) t → ¬ (X.baseRooms.presentation ν hν).Early j t →
        ‖(X.baseRooms.presentation ν hν).argument t x‖ ≤ ρ / 4) →
      ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
        y.2 = ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).2 →
        (∀ t, ‖y.1 t - ((X.baseRooms.presentation ν hν).pointAt (j + 1) x).1 t‖ ≤ ρ) →
        y ∈ mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) X.baseRooms.detuningBound ∧
          ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  exact ProportionalFieldsLaterBound.later_bound_restrictBall X

end MixedComparableChart

end Hilbert16.MixedLayers
