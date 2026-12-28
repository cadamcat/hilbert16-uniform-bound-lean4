import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallChargeDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:755–768,1166–1183`.

The q-th coefficient is analytic in the second projection by hseries; h^q is entire in the first projection. Multiply and sum over the finite range0,...,J. No bound on h is needed for this analyticity statement. Constants: same finite polynomial whose coefficients come from the original separated sum; no assertion of convergence of its infinite h-series. -/
theorem mixedSmall_fullPolynomial_analytic {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ)
    (hseries : ∀ ν : ℝ, 0 ≤ ν → ∀ l e,
      AnalyticOnNhd ℂ (mixedSmallDampingSeries S ν l e) (mixedSmallDampingRoom G lamRoom)) :
    ∀ ν : ℝ, 0 ≤ ν → ∀ l J,
      AnalyticOnNhd ℂ (mixedSmallFullPolynomial S ν l J)
        {w | w.2 ∈ mixedSmallDampingRoom G lamRoom} := by
  intro ν hν l J
  let U : Set (ℂ × (ℂ × MixedCoefficientPoint S)) :=
    {w | w.2 ∈ mixedSmallDampingRoom G lamRoom}
  have hfst : AnalyticOnNhd ℂ (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => w.1) U :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × MixedCoefficientPoint S)).analyticOnNhd U
  have hsnd : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) => w.2) U :=
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × MixedCoefficientPoint S)).analyticOnNhd U
  have hseries' (q : ℕ) : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w.2) U := by
    simpa only [Function.comp_def] using
      (hseries ν hν l (mixedSmallInverseIndex S ν q)).comp hsnd (by
        intro w hw
        exact hw)
  have hterm (q : ℕ) : AnalyticOnNhd ℂ
      (fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w.2 * w.1 ^ q) U := by
    exact (hseries' q).mul (hfst.pow q)
  have hsum : AnalyticOnNhd ℂ
      (∑ q ∈ Finset.range (J + 1), fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w.2 * w.1 ^ q) U := by
    apply Finset.analyticOnNhd_sum
    intro q hq
    exact hterm q
  change AnalyticOnNhd ℂ (fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
    ∑ q ∈ Finset.range (J + 1),
      mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν q) w.2 * w.1 ^ q) U
  simpa only [← Finset.sum_fn] using hsum

end Hilbert16.MixedLayers
