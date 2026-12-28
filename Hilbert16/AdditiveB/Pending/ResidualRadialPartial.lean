import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The residual slow partial sums on the radial interval -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Copy `Hilbert16.AdditiveA.additiveASlowPartial_eq_radial`
(`Hilbert16/AdditiveA/Pending/RadialPartialEq.lean:40`). On `w ∈ Icc q R` the logarithm is real:
`T.geometry.radial_logarithm` gives `L w = Real.log w` and `L q = Real.log q`, so
`exp (-L w) = exp (-(Real.log w : ℂ))` and `lateralSlowProfiles T.geometry S.slow upper q R (q, w, ·)`
are the radial profiles `radialProfiles S.slow q w ·` (positive weights: `exp (r log w) = w^r`
read against the frozen layout; negative ones: `exp (r (log w - log q)) = (w/q)^r`,
`Real.rpow_def_of_pos`, `Complex.ofReal_exp`). Hence
`additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S q w z) = radialArguments S.slow q w z`
(`funext`, `Fin.addCases` over the profile/state/ordinary blocks; `additiveBSlowPoint`,
`additiveBFormalArguments`, `additiveBSlowState` unfold to `Fin.append`s), and the two finite
sums agree termwise; `(F.series entries degree).coefficient e j = additiveBFormalEntry F.coefficient (entries e) j`
by definition. -/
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

/-- On the positive radial interval the residual slow partial sums are the radial partial
sums of the formal series. Source: `06-additive.tex:296–316,666–694`. -/
theorem additiveBSlowPartial_eq_radial {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) {length : ℕ}
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ) (e : Fin length)
    (J : ℕ) (upper : Bool) (q R w : ℝ) (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hw : w ∈ Icc q R) (z : AdditiveBSlowArguments S) :
    additiveBSlowPartial T F.coefficient (entries e) J upper q R (additiveBSlowPoint S q w z) =
      radialSlowPartial (F.series entries degree) e J q w z := by
  have hqpos : 0 < q := by
    exact (lt_trans (by norm_num) (T.geometry.threshold_large.trans hq))
  have hqR : q ≤ R := by nlinarith
  have hqmem : q ∈ Icc q R := ⟨le_rfl, hqR⟩
  have hlogw : T.geometry.logarithm upper q R (w : ℂ) = (Real.log w : ℂ) :=
    T.geometry.radial_logarithm upper q R w hq hR hw
  have hlogq : T.geometry.logarithm upper q R (q : ℂ) = (Real.log q : ℂ) :=
    T.geometry.radial_logarithm upper q R q hq hR hqmem
  have hprofiles :
      lateralSlowProfiles T.geometry S.slow upper q R (additiveBSlowPoint S q w z).1 =
        radialProfiles S.slow q w (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i)) := by
    funext i
    have hweight : (additiveSlowWeight S.slow i : ℂ) =
        ((additiveSlowWeight S.slow i : ℝ) : ℂ) := by norm_cast
    by_cases hi : 0 < additiveSlowWeight S.slow i
    · simp only [lateralSlowProfiles, radialProfiles, additiveBSlowPoint, Fin.append_left,
        hlogw, hlogq, if_pos hi, hweight]
      rw [exp_real_mul_realLog (a := (additiveSlowWeight S.slow i : ℝ))
        (x := w) (by exact hqpos.trans_le hw.1)]
    · simp only [lateralSlowProfiles, radialProfiles, additiveBSlowPoint, Fin.append_left,
        hlogw, hlogq, if_neg hi, hweight]
      rw [exp_real_mul_log_sub (a := (additiveSlowWeight S.slow i : ℝ))
        (q := q) (w := w) hqpos (hqpos.trans_le hw.1)]
  have hordinary :
      (Fin.append (fun _ : Fin 1 => (additiveBSlowPoint S q w z).2)
        (fun i => (additiveBSlowPoint S q w z).1.2.2 (Fin.natAdd (S.slow.count + 1) i))) =
      (fun i => z (Fin.natAdd (S.slow.count + 1) i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hj : j = 0 := Subsingleton.elim j 0
      simp only [Fin.append_left, additiveBSlowPoint, hj]
    · intro j
      simp only [Fin.append_right, additiveBSlowPoint]
  have hargs :
      additiveBFormalArguments T.geometry S upper q R (additiveBSlowPoint S q w z) =
        radialArguments S.slow q w z := by
    unfold additiveBFormalArguments radialArguments
    rw [hprofiles, hordinary]
  unfold additiveBSlowPartial radialSlowPartial
  rw [show (additiveBSlowPoint S q w z).1.2.1 = (w : ℂ) by rfl, hlogw]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hargs]
  rfl

end Hilbert16.AdditiveB
