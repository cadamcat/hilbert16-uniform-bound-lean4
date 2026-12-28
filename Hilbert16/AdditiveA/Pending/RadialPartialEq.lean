import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Lateral and radial slow partial sums agree on the radial interval -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma exp_real_mul_realLog {a x : ℝ} (hx : 0 < x) :
    Complex.exp ((a : ℂ) * (Real.log x : ℂ)) =
      ((Real.rpow x a : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  apply congrArg Complex.ofReal
  rw [mul_comm a (Real.log x)]
  exact (Real.rpow_def_of_pos hx a).symm

private lemma exp_real_mul_log_sub {a q w : ℝ} (hq : 0 < q) (hw : 0 < w) :
    Complex.exp ((a : ℂ) * ((Real.log w : ℂ) - (Real.log q : ℂ))) =
      ((Real.rpow (w / q) a : ℝ) : ℂ) := by
  have hdiv : 0 < w / q := div_pos hw hq
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  apply congrArg Complex.ofReal
  rw [← Real.log_div hw.ne' hq.ne', mul_comm a (Real.log (w / q))]
  exact (Real.rpow_def_of_pos hdiv a).symm

/- Proof sketch. Unfold `additiveASlowPartial`, `radialSlowPartial`,
`AdditiveAFormalCoefficients.series` (its coefficient is
`fun e j => F.coefficient (entries e) j`), `lateralFormalArguments`,
`radialArguments`, `lateralSlowProfiles`, `radialProfiles`. By
`L.geometry.radial_logarithm` at `w` and at `q` (both in `Icc q R`) the lateral
logarithms are `Real.log w` and `Real.log q`; then
`Complex.exp (r * Real.log w) = ((Real.rpow w r : ℝ) : ℂ)` and
`Complex.exp (r * (Real.log w - Real.log q)) = ((Real.rpow (w / q) r : ℝ) : ℂ)`
(`Real.rpow_def_of_pos`, `Real.log_div`, `Complex.ofReal_exp`). Sum termwise. -/
/-- On the radial interval the lateral slow partial sum is the radial one.
Source: `06-additive.tex:285–316,666–694`. -/
theorem additiveASlowPartial_eq_radial {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (F : AdditiveAFormalCoefficients L) {length : ℕ}
    (entries : Fin length → AdditiveASlowEntry) (degree : Fin length → ℚ) (e : Fin length)
    (J : ℕ) (upper : Bool) (q R w : ℝ) (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    (hw : w ∈ Icc q R) (z : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) :
    additiveASlowPartial L F.coefficient (entries e) J upper q R ((q : ℂ), (w : ℂ), z) =
      radialSlowPartial (F.series entries degree) e J q w z := by
  have hqpos : 0 < q := by
    exact (lt_trans (by norm_num) (L.geometry.threshold_large.trans hq))
  have hqR : q ≤ R := by nlinarith
  have hqmem : q ∈ Icc q R := ⟨le_rfl, hqR⟩
  have hlogw : L.geometry.logarithm upper q R (w : ℂ) = (Real.log w : ℂ) :=
    L.geometry.radial_logarithm upper q R w hq hR hw
  have hlogq : L.geometry.logarithm upper q R (q : ℂ) = (Real.log q : ℂ) :=
    L.geometry.radial_logarithm upper q R q hq hR hqmem
  have hprofiles :
      lateralSlowProfiles L.geometry S.slow upper q R ((q : ℂ), (w : ℂ), z) =
        radialProfiles S.slow q w (fun i => z (Fin.castAdd S.ordinaryDimension i)) := by
    funext i
    have hweight : (additiveSlowWeight S.slow i : ℂ) =
        ((additiveSlowWeight S.slow i : ℝ) : ℂ) := by norm_cast
    by_cases hi : 0 < additiveSlowWeight S.slow i
    · simp only [lateralSlowProfiles, radialProfiles, hlogw, hlogq, if_pos hi, hweight]
      rw [exp_real_mul_realLog (a := (additiveSlowWeight S.slow i : ℝ))
        (x := w) (by exact hqpos.trans_le hw.1)]
    · simp only [lateralSlowProfiles, radialProfiles, hlogw, hlogq, if_neg hi, hweight]
      rw [exp_real_mul_log_sub (a := (additiveSlowWeight S.slow i : ℝ))
        (q := q) (w := w) hqpos (hqpos.trans_le hw.1)]
  have hargs :
      lateralFormalArguments L.geometry S upper q R ((q : ℂ), (w : ℂ), z) =
        radialArguments S.slow q w z := by
    change Fin.append
        (lateralSlowProfiles L.geometry S.slow upper q R ((q : ℂ), (w : ℂ), z))
        (fun i => z (Fin.natAdd (S.slow.count + 1) i)) =
      Fin.append (radialProfiles S.slow q w (fun i => z (Fin.castAdd S.ordinaryDimension i)))
        (fun i => z (Fin.natAdd (S.slow.count + 1) i))
    rw [hprofiles]
  unfold additiveASlowPartial radialSlowPartial
  rw [hlogw]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hargs]
  rfl

end Hilbert16.AdditiveA
