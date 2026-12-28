import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # State derivative of a linear annulus

On a state-power-one, time-exponent-zero annulus the explicit monomial field
is the amplitude times the state times the normalized factor. Its state
derivative keeps the full logarithmic profile derivative. When that factor
correction is at most one half, a small state derivative forces a small
amplitude.
Source: 09-subdivision.tex:607–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Logarithmic profile derivative appearing in an annulus bound. -/
def annulusLogCorrection {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) (τ z : ℝ) : ℝ :=
  ∑ j, (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j *
    fderiv ℝ (fun Y => N.factor.value p Y 0) (N.profiles.value p τ z)
      (Pi.single j 1)

theorem clm_eq_sum_partial {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  calc
    L v = L (∑ j, v j • Pi.single j 1) := congrArg L (pi_eq_sum_univ' v)
    _ = ∑ j, L (v j • Pi.single j 1) := map_sum L (fun j => v j • Pi.single j 1) Finset.univ
    _ = ∑ j, v j * L (Pi.single j 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]

theorem profileCoordinate_hasDerivAt {a : ℕ} (X : ScalarProfiles a)
    (p : Space a) (τ : ℝ) {z : ℝ} (hz : 0 < z) (j : Fin X.count) :
    HasDerivAt (fun u => X.value p τ u j)
      ((X.statePower j : ℝ) * X.value p τ z j / z) z := by
  set β : ℝ := (X.statePower j : ℝ)
  set k : ℝ := X.coefficient j p * Real.rpow τ (X.clockPower j : ℝ)
  have hpow : HasDerivAt (fun u => Real.rpow u β) (β * Real.rpow z (β - 1)) z := by
    simpa only [Real.rpow_eq_pow] using
      Real.hasDerivAt_rpow_const (x := z) (p := β) (Or.inl hz.ne')
  have hmul : HasDerivAt (fun u => k * Real.rpow u β)
      (k * (β * Real.rpow z (β - 1))) z := hpow.const_mul k
  have hfun : (fun u => X.value p τ u j) = fun u => k * Real.rpow u β := by
    funext u
    rfl
  rw [hfun]
  convert hmul using 1
  have hvalue : X.value p τ z j = k * Real.rpow z β := rfl
  have hsub : Real.rpow z (β - 1) = Real.rpow z β / z := by
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
    exact Real.rpow_sub_one hz.ne' β
  rw [hvalue, hsub]
  field_simp [hz.ne']

theorem profile_hasDerivAt {a : ℕ} (X : ScalarProfiles a)
    (p : Space a) (τ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u => X.value p τ u)
      (fun j => (X.statePower j : ℝ) * X.value p τ z j / z) z := by
  rw [hasDerivAt_pi]
  intro j
  exact profileCoordinate_hasDerivAt X p τ hz j

theorem annulusArgument_differentiableAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) (Y : Space N.profiles.count) :
    DifferentiableAt ℝ (fun Z => N.factor.arguments p Z 0) Y := by
  rw [differentiableAt_pi]
  intro k
  refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k1
    · simp only [ScalarFactor.arguments, Fin.append_left]
      exact differentiableAt_const _
    · simp only [ScalarFactor.arguments, Fin.append_left, Fin.append_right]
      change DifferentiableAt ℝ (fun Z : Space N.profiles.count => Z j) Y
      exact (ContinuousLinearMap.proj (φ := fun _ : Fin N.profiles.count => ℝ) j).differentiableAt
  · simp only [ScalarFactor.arguments, Fin.append_right]
    exact differentiableAt_const _

theorem annulusFactor_hasFDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) {X : Space N.profiles.count}
    (hmem : complexify (N.factor.arguments p X 0) ∈ N.factor.field.domain) :
    HasFDerivAt (fun Y => N.factor.value p Y 0)
      (fderiv ℝ (fun Y => N.factor.value p Y 0) X) X := by
  have hreal : DifferentiableAt ℝ N.factor.field.realValue
      (N.factor.arguments p X 0) :=
    (boundedField_realValue_analytic _ _ hmem).differentiableAt
  have harg : DifferentiableAt ℝ (fun Z => N.factor.arguments p Z 0) X :=
    annulusArgument_differentiableAt N p X
  have hcomp : DifferentiableAt ℝ (fun Y => N.factor.value p Y 0) X := by
    have hraw := DifferentiableAt.fun_comp'
      (f := fun Z => N.factor.arguments p Z 0)
      (g := N.factor.field.realValue) (x := X) hreal harg
    simpa only [ScalarFactor.value] using hraw
  exact hcomp.hasFDerivAt

/-- The explicit linear monomial has state derivative
`amplitude * (factor + logarithmic profile derivative)`.
Source: 09-subdivision.tex:607–615. -/
theorem linearAnnulus_formula_hasDerivAt {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    HasDerivAt (fun u => N.amplitude p * u *
        N.factor.value p (N.profiles.value p τ u) 0)
      (N.amplitude p * (N.factor.value p (N.profiles.value p τ z) 0 +
        annulusLogCorrection N p τ z)) z := by
  intro p τ z
  set X : Space N.profiles.count := N.profiles.value p τ z
  set F : Space N.profiles.count → ℝ := fun Y => N.factor.value p Y 0
  set G : ℝ → ℝ := fun u => F (N.profiles.value p τ u)
  have hz : 0 < z := N.positive_state x hx
  have hX := profile_hasDerivAt N.profiles p τ hz
  have hball := (N.bounds x hx).2.1
  have hradius : N.factor.radius ≤ 2 * N.factor.radius := by
    linarith [N.factor.radius_positive]
  have hmem : complexify (N.factor.arguments p X 0) ∈ N.factor.field.domain :=
    N.factor.larger_room (Metric.ball_subset_ball hradius hball)
  have hF := annulusFactor_hasFDerivAt N p hmem
  have hraw := HasFDerivAt.comp_hasDerivAt
    (f := fun u => N.profiles.value p τ u)
    (f' := fun j => (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)
    (l := F) (l' := fderiv ℝ F X) (x := z) hF hX
  have hG : HasDerivAt G ((fderiv ℝ F X) (fun j =>
      (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)) z := by
    have hfun : G = F ∘ fun u => N.profiles.value p τ u := by
      funext u
      rfl
    rw [hfun]
    exact hraw
  have hprod : HasDerivAt (fun u => u * G u)
      (G z + z * ((fderiv ℝ F X) (fun j =>
        (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z))) z := by
    convert (hasDerivAt_id z).mul hG using 1
    · funext u
      simp [id, Pi.mul_apply]
    · simp [id, one_mul]
  have hscaled := hprod.const_mul (N.amplitude p)
  have hlog : z * ((fderiv ℝ F X) (fun j =>
      (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)) =
      annulusLogCorrection N p τ z := by
    have hdir : (z • fun j => (N.profiles.statePower j : ℝ) *
        N.profiles.value p τ z j / z) =
        fun j => (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have hlin : z * ((fderiv ℝ F X) (fun j =>
        (N.profiles.statePower j : ℝ) * N.profiles.value p τ z j / z)) =
        (fderiv ℝ F X) (z • fun j => (N.profiles.statePower j : ℝ) *
          N.profiles.value p τ z j / z) := by
      simpa only [smul_eq_mul, mul_comm] using
        ((fderiv ℝ F X).map_smul z (fun j => (N.profiles.statePower j : ℝ) *
          N.profiles.value p τ z j / z)).symm
    rw [hlin, hdir, clm_eq_sum_partial]
    simp only [annulusLogCorrection, F, X, mul_assoc]
  have hGz : G z = N.factor.value p X 0 := rfl
  have hform : (fun u => N.amplitude p * u *
      N.factor.value p (N.profiles.value p τ u) 0) =
      fun u => N.amplitude p * (u * G u) := by
    funext u
    simp only [G, F, mul_assoc]
  rw [hform]
  convert hscaled using 1
  rw [hGz, hlog]

/-- The annulus smallness bound controls the combined factor and logarithmic
derivative. Source: 09-subdivision.tex:613–635. -/
theorem annulusLogCorrection_near_one {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    |N.factor.value p (N.profiles.value p τ z) 0 + annulusLogCorrection N p τ z - 1| < ε := by
  intro p τ z
  have hb := (N.bounds x hx).2.2
  have htri : |N.factor.value p (N.profiles.value p τ z) 0 - 1 +
      annulusLogCorrection N p τ z| ≤
      |N.factor.value p (N.profiles.value p τ z) 0 - 1| +
        |annulusLogCorrection N p τ z| := abs_add_le _ _
  have hcomm : N.factor.value p (N.profiles.value p τ z) 0 +
      annulusLogCorrection N p τ z - 1 =
      N.factor.value p (N.profiles.value p τ z) 0 - 1 + annulusLogCorrection N p τ z := by
    ring
  rw [hcomm]
  exact htri.trans_lt (by simpa only [annulusLogCorrection] using hb)

/-- A linear annulus whose logarithmic state derivative is at most `2δ`,
and whose profile tolerance is at most one half, has amplitude at most `4δ`.
Source: 09-subdivision.tex:633–650. -/
theorem linearAnnulus_small_amplitude {P : ScalarIdentityPiece A} {ε δ : ℝ}
    (N : AnnulusForm P ε) (hε : ε ≤ 1 / 2) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    |N.amplitude p * (N.factor.value p (N.profiles.value p τ z) 0 +
      annulusLogCorrection N p τ z)| ≤ 2 * δ →
      |N.amplitude p| ≤ 4 * δ := by
  intro p τ z hderiv
  have hnear := annulusLogCorrection_near_one N hx
  have hunit : |N.factor.value p (N.profiles.value p τ z) 0 +
      annulusLogCorrection N p τ z - 1| ≤ 1 / 2 := by
    exact (hnear.trans_le hε).le
  exact annulusAmplitude_le_four hunit hderiv

#print axioms clm_eq_sum_partial
#print axioms profileCoordinate_hasDerivAt
#print axioms profile_hasDerivAt
#print axioms annulusArgument_differentiableAt
#print axioms annulusFactor_hasFDerivAt
#print axioms linearAnnulus_formula_hasDerivAt
#print axioms annulusLogCorrection_near_one
#print axioms linearAnnulus_small_amplitude

end Hilbert16.ResonantRedo
