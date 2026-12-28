import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lateral formal arguments on the principal side -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- On the principal side of the polygon the lateral logarithms are principal and the lateral formal arguments are the
principal ones; hence the truncations of a formal primitive at lateral and at principal arguments agree.
Proof sketch: `lateral_logarithm_eq_log` (Pending/PrincipalLog.lean) at `z` and `ζ`; `lateralFormalArguments` is
`Fin.append (lateralSlowProfiles …) (ordinary slots)` and `lateralSlowProfiles` slot `i` is `a_i exp (e_i log_L ζ)` (positive weight)
or `a_i exp (e_i (log_L ζ - log_L z))`, which are the slots of `principalFormalArguments S z ζ a` (`funext`, `Fin.addCases`).
Source: `06-additive.tex:193–228`. -/
theorem lateralFormalArguments_principal {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool)
    {q₀ R₀ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper)
    (hzs : 0 < z.re ∨ 0 < (if upper then z.im else -z.im))
    (hζ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper)
    (hζs : 0 < ζ.re ∨ 0 < (if upper then ζ.im else -ζ.im)) :
    L.geometry.logarithm upper q₀ R₀ ζ = Complex.log ζ ∧ L.geometry.logarithm upper q₀ R₀ z = Complex.log z ∧
      lateralFormalArguments L.geometry S upper q₀ R₀ (z, ζ, a) = principalFormalArguments S z ζ a := by
  have hlogζ : L.geometry.logarithm upper q₀ R₀ ζ = Complex.log ζ :=
    lateral_logarithm_eq_log L.geometry upper hq₀ hR₀ hζ hζs
  have hlogz : L.geometry.logarithm upper q₀ R₀ z = Complex.log z :=
    lateral_logarithm_eq_log L.geometry upper hq₀ hR₀ hz hzs
  refine ⟨hlogζ, hlogz, ?_⟩
  ext i
  refine Fin.addCases (fun l => ?_) (fun r => ?_) i
  · simp only [lateralFormalArguments, principalFormalArguments, Fin.append_left,
      lateralSlowProfiles, hlogζ, hlogz]
  · simp only [lateralFormalArguments, principalFormalArguments, Fin.append_right]

end Hilbert16.AdditiveA
