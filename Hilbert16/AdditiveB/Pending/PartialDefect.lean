import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.AdditiveB.Pending.FormalDefectBound
import Hilbert16.AdditiveB.Pending.FormalDefectVanish
import Hilbert16.AdditiveB.Pending.PartialComposition
import Hilbert16.AdditiveB.Pending.PartialDerivative
import Hilbert16.AdditiveB.Pending.PolynomialSchwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.PrimitiveModels
/-! # The truncated formal families solve the transport equations up to `O((K J / |w|)^J)` -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Take `C Λ K₂` from `norm_residualFormalDefect_le F hF hFρ hFo r`. Fix the data, put
`X := additiveBFormalArguments T.geometry S upper q R x`, `h := exp (-L w)`; `exp (L w) = w`
(`T.geometry.exponential`, `w` in the extended polygon) gives `h = w⁻¹` and `‖h‖ = ‖w‖⁻¹ ≤ 1 / (K₂ J)`.
The coefficients `c kind ν j = residualFormalCoeffs S kind ν j` are analytic on the `4`-fold formal box
(`F.analytic` with `stateOrder = 0`, `hF`; an entry of state order `0` is the coefficient itself since
`additiveBSlowState S X (formalState S X) = X`), which is open and contains `X`, so the
differentiability hypotheses of `residualPartialFamily_hasDerivAt` and
`residualPartialFamily_composition` hold. Also `X` lies in the formal field box (the doubled box is
inside it by `hFρ`, `hFo`, which hold for the fractions `≤ 1/16` of
`exists_residual_formal_series`).
Imbalanced `μ`: by the two lemmas the derivative of the family is
`(X * trunc (D_X - j)).eval h = defect.eval h - (Δ (1 + Z) + κ h) p + Comp(p) - Drift(p, pc)` with
`Z = formalProfiles S X (last) = lateralSlowProfiles … (last)` and `κ h = κ / w`: unfold
`residualFormalDefect`, `Polynomial.eval_add`, `eval_mul`, `eval_sub`, `eval_C`, `eval_X`. Take
`ρ := defect.eval h`. By `residualFormalDefect_coeff_eq_zero` its coefficients below `J` vanish, and
it is `≤ C Λ^|μ|` on `‖h'‖ ≤ ϱ := 1 / (K₂ J)`; `norm_eval_le_of_coeff_eq_zero` gives
`‖ρ‖ ≤ C Λ^|μ| (‖h‖ / ϱ)^J = C Λ^|μ| (K₂ J / ‖w‖)^J`. Balanced `μ` of positive charge: the same with
`residualFormalDriftDefect` and the first two conjuncts of `residualPartialFamily_composition`. -/
/-- The truncations of order `J` of the formal transformation and drift solve the transport and
drift equations of the actual transformation up to defects at most `C Λ^|μ| (K₂ J / ‖w‖)^J`, at
every point of the extended polygon with `‖w‖ ≥ K₂ J` whose lateral arguments lie in the doubled
formal box, for every index of a request's block. Source: `06-additive.tex:562–632`. -/
theorem residual_partial_defect {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (F : ResidualFormalSeries S) (hF : F.coefficient = residualFormalCoeffs S)
    (hFρ : 8 * F.profileRadius ≤ min S.profileRadius (1 / 2))
    (hFo : 8 * F.ordinaryRadius ≤ min S.parameterRadius S.stateRadius)
    (r : AdditiveBTailRequest S) :
    ∃ C Λ K₂ : ℝ, 0 < C ∧ 0 < Λ ∧ 1 ≤ K₂ ∧
      ∀ (J : ℕ), 1 ≤ J → ∀ (upper : Bool) (q R : ℝ), T.geometry.threshold < q → 4 * q < R →
      ∀ μ ∈ residualRequestBlock r, ∀ (z w : ℂ)
        (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ),
      w ∈ T.geometry.domain upper q R → K₂ * J ≤ ‖w‖ →
      additiveBFormalArguments T.geometry S upper q R ((z, w, a), u) ∈
        additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius) →
      (additiveImbalance S μ ≠ 0 → ∃ ρ : ℂ,
        ‖ρ‖ ≤ C * Λ ^ additiveFastDegree μ * ((K₂ * J) / ‖w‖) ^ J ∧
        HasDerivAt (fun w' => residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ
            ((z, w', a), u))
          (additiveBCompositionCoefficient T.geometry S upper q R
              (residualPartialFamily T (residualFormalCoeffs S) true J upper q R) μ ((z, w, a), u) -
            additiveBDriftProduct S (residualPartialFamily T (residualFormalCoeffs S) true J upper q R)
              (residualPartialFamily T (residualFormalCoeffs S) false J upper q R) μ ((z, w, a), u) -
            ((additiveImbalance S μ : ℂ) *
                (1 + lateralSlowProfiles T.geometry S.slow upper q R (z, w, a) (Fin.last S.slow.count)) +
              (additiveFastPower S μ : ℂ) / w) *
              residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ ((z, w, a), u) +
            ρ) w) ∧
      (additiveImbalance S μ = 0 → 0 < additiveLeftCharge S μ →
        ‖residualPartialFamily T (residualFormalCoeffs S) false J upper q R μ ((z, w, a), u) -
            additiveBCompositionCoefficient T.geometry S upper q R
              (residualPartialFamily T (residualFormalCoeffs S) true J upper q R) μ ((z, w, a), u)‖ ≤
          C * Λ ^ additiveFastDegree μ * ((K₂ * J) / ‖w‖) ^ J) := by
  obtain ⟨C, Λ, K₂, hC, hΛ, hK₂, hbound⟩ :=
    norm_residualFormalDefect_le F hF hFρ hFo r
  refine ⟨C, Λ, K₂, hC, hΛ, hK₂, ?_⟩
  intro J hJ upper q R hq hR μ hμ z w a u hw hwlarge hbox
  let x : AdditiveBPoint S := ((z, w, a), u)
  let X := additiveBFormalArguments T.geometry S upper q R x
  let h := Complex.exp (-T.geometry.logarithm upper q R w)
  have hX2 : X ∈ additiveBFormalBox S (2 * F.profileRadius) (2 * F.ordinaryRadius) := by
    simpa [X, x] using hbox
  have hX4 : X ∈ additiveBFormalBox S (4 * F.profileRadius) (4 * F.ordinaryRadius) := by
    rcases hX2 with ⟨hprof, hord⟩
    refine ⟨lt_of_lt_of_le hprof ?_, lt_of_lt_of_le hord ?_⟩ <;>
      nlinarith [F.profileRadius_positive, F.ordinaryRadius_positive]
  have hXfield : X ∈ residualFormalFieldBox S := by
    rcases hX2 with ⟨hprof, hord⟩
    change ‖fun i : Fin (S.slow.count + 1) =>
        X (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < min S.profileRadius (1 / 2) ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        X (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ <
          min S.parameterRadius S.stateRadius
    constructor
    · exact lt_of_lt_of_le hprof (by nlinarith [F.profileRadius_positive, hFρ])
    · exact lt_of_lt_of_le hord (by nlinarith [F.ordinaryRadius_positive, hFo])
  have hcoef (ν : AdditiveFastIndex S) (j : ℕ) (hj : j < J) :
      DifferentiableAt ℂ (residualFormalCoeffs S true ν j) X := by
    have hanalytic := F.analytic ⟨true, ν, 0⟩ j X hX4
    have hentry : additiveBFormalEntry F.coefficient ⟨true, ν, 0⟩ j =
        residualFormalCoeffs S true ν j := by
      funext Y
      simp only [additiveBFormalEntry, iteratedDeriv_zero]
      rw [hF]
      have hstate : additiveBSlowState S Y (formalState S Y) = Y := by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [additiveBSlowState]
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · have hi : i = 0 := Subsingleton.elim _ _
            subst i
            simp [additiveBSlowState, formalState]
          · simp [additiveBSlowState]
      change residualFormalCoeffs S true ν j
        (additiveBSlowState S Y (formalState S Y)) = residualFormalCoeffs S true ν j Y
      rw [hstate]
    rw [← hentry]
    exact hanalytic.differentiableAt
  have hhasDeriv := residualPartialFamily_hasDerivAt T (residualFormalCoeffs S) true J
    upper q R hq hR μ z w a u hw (fun j hj => hcoef μ j hj)
  have hcomposition := residualPartialFamily_composition T (residualFormalCoeffs S) J
    upper q R μ x (fun ν j hj => hcoef ν j hj)
  have hgeom := T.geometry.exponential upper q R w hq hR hw
  have hhinv : h = w⁻¹ := by
    dsimp [h]
    rw [Complex.exp_neg, hgeom]
  have hK₂pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one hK₂
  have hwpos : 0 < ‖w‖ := by
    have hKJ : 0 < K₂ * (J : ℝ) := mul_pos hK₂pos (by exact_mod_cast (by omega : 0 < J))
    exact lt_of_lt_of_le hKJ hwlarge
  have hdenpos : 0 < K₂ * (J : ℝ) :=
    mul_pos hK₂pos (by exact_mod_cast (by omega : 0 < J))
  have hhbound : ‖h‖ ≤ 1 / (K₂ * (J : ℝ)) := by
    rw [hhinv, norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hdenpos hwlarge
  have hratio : ‖h‖ / (1 / (K₂ * (J : ℝ))) =
      (K₂ * (J : ℝ)) / ‖w‖ := by
    rw [hhinv, norm_inv]
    field_simp [ne_of_gt hdenpos, ne_of_gt hwpos]
  have hdefectCoeff := residualFormalDefect_coeff_eq_zero S J μ X hXfield
  have hfamily (kind : Bool) := hcomposition.1 kind
  have hcomposed := hcomposition.2.1
  have hdrift := hcomposition.2.2
  have hZ : formalProfiles S X (Fin.last S.slow.count) =
      lateralSlowProfiles T.geometry S.slow upper q R (z, w, a) (Fin.last S.slow.count) := by
    simp [X, x, additiveBFormalArguments, formalProfiles]
  refine ⟨?_, ?_⟩
  · intro himbalance
    let ρ := (residualFormalDefect S (residualFormalCoeffs S) J μ X).eval h
    refine ⟨ρ, ?_, ?_⟩
    · have hcoeffZero := hdefectCoeff.1 himbalance
      have hpol := norm_eval_le_of_coeff_eq_zero
        (residualFormalDefect S (residualFormalCoeffs S) J μ X) J hcoeffZero
        (by positivity)
        (fun h' hh' => (hbound J hJ μ hμ X hX2 h' hh').1 himbalance) h hhbound
      rw [hratio] at hpol
      simpa [ρ] using hpol
    · have hform :
          ρ = (Polynomial.X * residualTruncation (fun j =>
              formalEuler S (residualFormalCoeffs S true μ j) X -
                (j : ℂ) * residualFormalCoeffs S true μ j X) J).eval h +
            (((additiveImbalance S μ : ℂ) *
                (1 + lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)
                  (Fin.last S.slow.count)) +
              (additiveFastPower S μ : ℂ) / w) *
              residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ x) -
            additiveBCompositionCoefficient T.geometry S upper q R
              (residualPartialFamily T (residualFormalCoeffs S) true J upper q R) μ x +
            additiveBDriftProduct S
              (residualPartialFamily T (residualFormalCoeffs S) true J upper q R)
              (residualPartialFamily T (residualFormalCoeffs S) false J upper q R) μ x := by
        dsimp [ρ, residualFormalDefect]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [← hfamily, ← hcomposed, ← hdrift, hZ, hhinv]
        ring
      have hval :
          (Polynomial.X * residualTruncation (fun j =>
              formalEuler S (residualFormalCoeffs S true μ j) X -
                (j : ℂ) * residualFormalCoeffs S true μ j X) J).eval h =
            additiveBCompositionCoefficient T.geometry S upper q R
                (residualPartialFamily T (residualFormalCoeffs S) true J upper q R) μ x -
              additiveBDriftProduct S
                (residualPartialFamily T (residualFormalCoeffs S) true J upper q R)
                (residualPartialFamily T (residualFormalCoeffs S) false J upper q R) μ x -
              (((additiveImbalance S μ : ℂ) *
                  (1 + lateralSlowProfiles T.geometry S.slow upper q R (z, w, a)
                    (Fin.last S.slow.count)) +
                (additiveFastPower S μ : ℂ) / w) *
                residualPartialFamily T (residualFormalCoeffs S) true J upper q R μ x) + ρ := by
        rw [hform]
        ring
      exact hhasDeriv.congr_deriv hval
  · intro himbalance hcharge
    let ρ := (residualFormalDriftDefect S (residualFormalCoeffs S) J μ X).eval h
    have hcoeffZero := hdefectCoeff.2 himbalance hcharge
    have hpol := norm_eval_le_of_coeff_eq_zero
      (residualFormalDriftDefect S (residualFormalCoeffs S) J μ X) J hcoeffZero
      (by positivity)
      (fun h' hh' => (hbound J hJ μ hμ X hX2 h' hh').2 himbalance) h hhbound
    rw [hratio] at hpol
    have hval :
        residualPartialFamily T (residualFormalCoeffs S) false J upper q R μ x -
          additiveBCompositionCoefficient T.geometry S upper q R
            (residualPartialFamily T (residualFormalCoeffs S) true J upper q R) μ x = ρ := by
      dsimp [ρ]
      rw [hfamily false, hcomposed]
      rw [residualFormalDriftDefect, Polynomial.eval_sub]
    rw [hval]
    simpa [ρ] using hpol

end Hilbert16.AdditiveB
