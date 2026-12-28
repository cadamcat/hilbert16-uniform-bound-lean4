import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The lateral entries at the inner endpoint as functions of the profile ratio

At the inner endpoint `w = q` the lateral construction is read at the inner clock `q / 2` (so that one outer modulus
serves every inner clock of modulus below twice the anchor), with the positive amplitudes written through the profile
ratio `z` (`χ z^{d e} q^{-e}`, which is `χ Q^{-e}` at `z = (q/Q)^{1/d}`), the negative amplitudes rescaled by `2^{-e}` and
the clock correction by `2`. The outer modulus is `max (2 R) (4 θ + 8)` and the inner modulus lies between
`max (θ, ‖q‖/4)` and `min (‖q‖, R₀/4)` (`θ` the lateral threshold). At this point the lateral formal arguments are
`(χ z^{d e}, χ, δ, η)`, independent of `q`. Source: `06-additive.tex:666–726,773–787,1065–1078`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : AdditiveASpec}

/-- The fiber coefficient of degree `m` (`inv = false`) or the inverse fiber change at the state `v` (`inv = true`). -/
def lateralInnerValue (L : AdditiveALateralLinearization S) (inv : Bool) (m : ℕ) (upper : Bool)
    (q₀ R₀ : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) : ℂ :=
  if inv then L.inverse upper q₀ R₀ x v else L.coefficient upper q₀ R₀ x m

/-- The power `d e_j` of the profile ratio carried by a positive slow amplitude. -/
def innerPositivePower (S : AdditiveASpec) (j : Fin S.slow.count) : ℕ :=
  ((S.slow.exponent j) * (additiveASlowDenominator S : ℚ)).num.toNat

/-- The amplitudes at the inner point: positive `χ_j z^{d e_j} q^{-e_j}`, negative `χ_j 2^{-e_j}`, correction `2 δ`,
ordinary parameters `η`. -/
def innerAmplitudes (S : AdditiveASpec) (q z : ℂ) (y : AdditiveABoundedPoint S) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append
    (fun j : Fin S.slow.count => y.2.1 j * (if S.slow.exponent j < 0 then
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
      else z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)))
    (fun _ : Fin 1 => 2 * y.1)) y.2.2.2

/-- The inner point `(q / 2, q, innerAmplitudes)`. -/
def innerPoint (S : AdditiveASpec) (q z : ℂ) (y : AdditiveABoundedPoint S) : AdditiveLateralPoint S :=
  (q / 2, q, innerAmplitudes S q z y)

/-- The formal arguments at the inner point: `(χ z^{d e}, χ, δ, η)`. -/
def innerFormalArguments (S : AdditiveASpec) (z : ℂ) (y : AdditiveABoundedPoint S) :
    ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append
    (fun j : Fin S.slow.count => y.2.1 j * (if S.slow.exponent j < 0 then 1 else
      z ^ innerPositivePower S j))
    (fun _ : Fin 1 => y.1)) y.2.2.2

/-- The outer modulus of the inner factors at the anchor `R`. -/
def innerOuterModulus (L : AdditiveALateralLinearization S) (R : ℝ) : ℝ :=
  max (2 * R) (4 * L.geometry.threshold + 8)

/-- An inner modulus fitting the inner clock `q` and the outer modulus `R₀`. -/
def InnerAdmissible (L : AdditiveALateralLinearization S) (q : ℂ) (q₀ R₀ : ℝ) : Prop :=
  L.geometry.threshold < q₀ ∧ ‖q‖ / 4 < q₀ ∧ q₀ < ‖q‖ ∧ 4 * q₀ < R₀

/-- The inner modulus of the inner factors: the midpoint of the admissible window. -/
def innerModulus (L : AdditiveALateralLinearization S) (q : ℂ) (R : ℝ) : ℝ :=
  (max L.geometry.threshold (‖q‖ / 4) + min ‖q‖ (innerOuterModulus L R / 4)) / 2

/-- The lateral entry at the inner point at the inner and outer moduli of the anchor `R`. -/
def innerEntry (L : AdditiveALateralLinearization S) (inv : Bool) (m : ℕ) (upper : Bool) (R : ℝ)
    (q z : ℂ) (y : AdditiveABoundedPoint S) : ℂ :=
  lateralInnerValue L inv m upper (innerModulus L q R) (innerOuterModulus L R) (innerPoint S q z y) y.2.2.1

/-- The domain of the inner factors: inner room, spread `2`, small ratio and ratio cap `128`. -/
def InnerValid (θ₀ α₀ : ℝ) (upper : Bool) (d : ℕ) (r R : ℝ) (q z : ℂ) : Prop :=
  q ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖q‖ < 2 * R ∧ ‖z‖ < 2 * r ∧ ‖z‖ ^ d * R < 128 * ‖q‖

/-- The core fraction is at most `1 / 2000`. -/
theorem additiveAChargeCoreFraction_le_inner (D : AdditiveARoomData) :
    additiveAChargeCoreFraction D ≤ 1 / 2000 := by
  unfold additiveAChargeCoreFraction additiveAChargeFraction
  have h1 : passageFraction D ≤ 1 / 2000 := by unfold passageFraction; exact min_le_left _ _
  have h0 : 0 < passageFraction D := passageFraction_pos D
  have hr : 1 ≤ 8 * additiveAChargeRadius (additiveARoomDenominator D) := by
    unfold additiveAChargeRadius; have := Nat.cast_nonneg (α := ℝ) (additiveARoomDenominator D)
    nlinarith
  have hpow : 1 ≤ (8 * additiveAChargeRadius (additiveARoomDenominator D)) ^
      (additiveARoomDenominator D * (1 + additiveARoomExponentBound D)) := one_le_pow₀ hr
  calc passageFraction D / _ ≤ passageFraction D := div_le_self h0.le hpow
    _ ≤ 1 / 2000 := h1

/-- On the bounded room the clock correction is below `1 / 64`. -/
theorem room_correction_le {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {κ : ℝ} {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) {w : ComplexSpace a}
    (hw : w ∈ additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))) :
    ‖(additiveAComplexBoundedCLM C w).1‖ ≤ 1 / 64 := by
  have h1 := hw.1.1
  have hcf : c' ≤ 1 / 2000 := hcc.trans (additiveAChargeCoreFraction_le_inner _)
  have hm0 : 0 ≤ min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    le_min (le_min P.profileRadius_positive.le A.formal.fiberRadius_positive.le)
      L.geometry.tilt_positive.le
  have hm : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ 1 / 8 :=
    (min_le_right _ _).trans L.geometry.tilt_small.le
  have : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ 1 / 2000 * (1 / 8) :=
    mul_le_mul hcf hm hm0 (by norm_num)
  linarith

/-- At the inner point the inner clock is half the endpoint and the correction term is small against the endpoint. -/
theorem innerPoint_correction (S : AdditiveASpec) (q z : ℂ) (y : AdditiveABoundedPoint S)
    (hδ : ‖y.1‖ ≤ 1 / 64) :
    ‖(innerPoint S q z y).1‖ ≤ ‖(innerPoint S q z y).2.1‖ ∧
      ‖(innerPoint S q z y).2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ *
          ‖(innerPoint S q z y).1‖ ≤ ‖(innerPoint S q z y).2.1‖ / 64 := by
  have h2 : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
    simp only [innerAmplitudes, Fin.append_left]
    exact Fin.append_right _ _ (0 : Fin 1)
  simp only [innerPoint]
  rw [h2, norm_mul, norm_div, Complex.norm_two]
  have hq := norm_nonneg q
  have hy := norm_nonneg y.1
  constructor
  · linarith
  · nlinarith

/-- The angle condition of the inner room implies the one with `tilt / 64`. -/
theorem angle_tilt_of_le {α₀ t : ℝ} (h : α₀ ≤ t / 64) {q : ℂ} (hre : 0 < q.re) (upper : Bool)
    (hq : -(α₀ * q.re) < (if upper then q.im else -q.im)) :
    -(t / 64 * q.re) < (if upper then q.im else -q.im) :=
  lt_of_le_of_lt (by nlinarith) hq

/-- On the bounded room the clock correction is below `1 / 128`. -/
theorem room_correction_le_half {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {κ : ℝ} {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) {w : ComplexSpace a}
    (hw : w ∈ additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))) :
    ‖(additiveAComplexBoundedCLM C w).1‖ ≤ 1 / 128 := by
  have h1 := hw.1.1
  have hcf : c' ≤ 1 / 2000 := hcc.trans (additiveAChargeCoreFraction_le_inner _)
  have hm0 : 0 ≤ min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    le_min (le_min P.profileRadius_positive.le A.formal.fiberRadius_positive.le)
      L.geometry.tilt_positive.le
  have hm : min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ 1 / 8 :=
    (min_le_right _ _).trans L.geometry.tilt_small.le
  have : c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ 1 / 2000 * (1 / 8) :=
    mul_le_mul hcf hm hm0 (by norm_num)
  linarith

/-- At the inner point the clock-correction slot is twice the correction. -/
theorem innerPoint_last_le (S : AdditiveASpec) (q z : ℂ) (y : AdditiveABoundedPoint S) (hδ : ‖y.1‖ ≤ 1 / 128) :
    ‖(innerPoint S q z y).2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤ 1 / 64 := by
  have h2 : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
    simp only [innerAmplitudes, Fin.append_left]
    exact Fin.append_right _ _ (0 : Fin 1)
  simp only [innerPoint]
  rw [h2, norm_mul, Complex.norm_two]
  linarith

end Hilbert16.AdditiveA
