import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The outer endpoint of the continued passage is the inverse action
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Fix `q, Q` and let `D = {δ | ‖δ‖ < 2 c' m ∧ |δ.im| < Φ.deviation}` (`m` the
minimum of the three radii): convex, so connected, and it contains `0`. For `δ ∈ D` the point
`(q, δ, Q)` lies in `inverseActionRoom` (`clockRoom_mem_inverseActionRoom`, PassagePath.lean:90,
with `θ₀ ≥ 1`, `s₀ ≥ 0`, `α₀ ≤ tilt / 64`; `‖δ‖ < 2 c' m ≤ 1/64` from `c' ≤ passageFraction ≤ 1/2000`
and `m ≤ tilt < 1/8`), and `(q, Q)` lies in `Φ`'s wide clock room (`Φ.threshold ≤ θ₀`,
`Φ.slope ≤ s₀`, `α₀ ≤ Φ.angle`; the angle condition is monotone because `q.re, Q.re > 0`).
By `inverseAction_spec` (PassagePath.lean:37), `‖inverseAction (q, δ, Q) - Q‖ ≤ 16 ‖δ‖ ‖Q‖ < ‖Q‖ / 8`
and every solution `W'` of the action equation with `‖W' - Q‖ ≤ ‖Q‖ / 4` equals it. The map
`δ ↦ Φ.endpoint q δ Q` is continuous on `D` (`Φ.endpoint_analytic`) and solves the action equation
(`Φ.endpoint_action`). So the set `{δ ∈ D | ‖Φ.endpoint q δ Q - Q‖ ≤ ‖Q‖ / 4}` is closed in `D`,
equals `{δ ∈ D | ‖Φ.endpoint q δ Q - Q‖ < ‖Q‖ / 8}` (uniqueness), hence is open, and contains
`δ = 0` (there the action equation reads `W = Q`). By connectedness it is all of `D`, and
uniqueness gives the equality. Source: `06-additive.tex:129–146`. -/
/-- On the clock rooms of the charge description, the outer endpoint of the continued passage is
the inverse action. Source: `06-additive.tex:129–146`. -/
theorem additiveAComplexPassage_endpoint_eq_inverseAction {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' θ : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeFraction (additiveARoomData S))
    (Φ : AdditiveAComplexPassage P c' θ) {upper : Bool} {q δ Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveAChargeTheta0 Φ) (additiveAChargeSlope0 Φ)
      (additiveAChargeAngle0 Φ) upper)
    (hδ : ‖δ‖ < 2 * c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt)
    (hδim : |δ.im| < Φ.deviation) :
    Φ.endpoint q δ Q = inverseAction (q, δ, Q) := by
  let m : ℝ := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt
  have hmpos : 0 < m := by
    dsimp [m]
    exact lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive)
      L.geometry.tilt_positive
  have hcfrac : c' ≤ 1 / 2000 := by
    dsimp [additiveAChargeFraction, passageFraction] at hcc
    exact hcc.trans (min_le_left _ _)
  have hm_lt : m < 1 / 8 := by
    dsimp [m]
    exact lt_of_le_of_lt (min_le_right _ _) L.geometry.tilt_small
  have hδsmall : ‖δ‖ < 1 / 64 := by
    have hradius : 2 * c' * m < 1 / 64 := by
      calc
        2 * c' * m ≤ 2 * (1 / 2000) * m := by
          have hmul := mul_le_mul_of_nonneg_right hcfrac hmpos.le
          nlinarith [hmul]
        _ ≤ 2 * (1 / 2000) * (1 / 8) := by nlinarith [hm_lt.le]
        _ < 1 / 64 := by norm_num
    exact lt_trans hδ hradius

  have hcharge : additiveAChargeTheta0 Φ < q.re ∧ 3 * ‖q‖ < ‖Q‖ ∧
      additiveAChargeSlope0 Φ * Real.log ‖Q‖ < (Q - q).re ∧
      -(additiveAChargeAngle0 Φ * q.re) < (if upper then q.im else -q.im) ∧
      -(additiveAChargeAngle0 Φ * Q.re) < (if upper then Q.im else -Q.im) := by
    simpa only [additiveWideClockRoom, Set.mem_setOf_eq] using hqQ
  rcases hcharge with ⟨hthreshold, hsize, hslopeLog, hqangle, hQangle⟩
  have hΦthreshold : 1 < Φ.threshold :=
    lt_of_le_of_lt (le_max_left 1 L.geometry.threshold) Φ.threshold_large
  have hqre3 : 3 < q.re := by
    dsimp [additiveAChargeTheta0] at hthreshold
    linarith
  have hqre : 0 < q.re := by linarith
  have hqnorm : 0 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQnorm1 : 1 < ‖Q‖ := by
    have hqnorm3 : 3 < ‖q‖ := lt_of_lt_of_le hqre3 (Complex.re_le_norm q)
    linarith
  have hQnorm : 0 < ‖Q‖ := by linarith
  have hlogpos : 0 < Real.log ‖Q‖ := Real.log_pos hQnorm1
  have hchargeSlope1 : 1 ≤ additiveAChargeSlope0 Φ := by
    dsimp [additiveAChargeSlope0]
    linarith [le_max_left 1 Φ.slope]
  have hΦslope : Φ.slope ≤ additiveAChargeSlope0 Φ := by
    dsimp [additiveAChargeSlope0]
    linarith [le_max_right 1 Φ.slope]
  have hanglepos : 0 < additiveAChargeAngle0 Φ := by
    dsimp [additiveAChargeAngle0]
    apply div_pos
    · exact lt_min Φ.angle_positive (div_pos L.geometry.tilt_positive (by norm_num))
    · norm_num
  have hangleΦ : additiveAChargeAngle0 Φ ≤ Φ.angle := by
    dsimp [additiveAChargeAngle0]
    have hm : min Φ.angle (L.geometry.tilt / 64) ≤ Φ.angle := min_le_left _ _
    have hmpos : 0 ≤ min Φ.angle (L.geometry.tilt / 64) :=
      (lt_min Φ.angle_positive (div_pos L.geometry.tilt_positive (by norm_num))).le
    nlinarith [hm, hmpos]
  have hangleTilt : additiveAChargeAngle0 Φ ≤ L.geometry.tilt / 64 := by
    dsimp [additiveAChargeAngle0]
    have hm : min Φ.angle (L.geometry.tilt / 64) ≤ L.geometry.tilt / 64 :=
      min_le_right _ _
    have hmpos : 0 ≤ min Φ.angle (L.geometry.tilt / 64) :=
      (lt_min Φ.angle_positive (div_pos L.geometry.tilt_positive (by norm_num))).le
    nlinarith [hm, hmpos]
  have hQdiffpos : 0 < (Q - q).re := by
    have hslopepos : 0 < additiveAChargeSlope0 Φ := lt_of_lt_of_le zero_lt_one hchargeSlope1
    exact lt_trans (mul_pos hslopepos hlogpos) hslopeLog
  have hQre : 0 < Q.re := by
    rw [Complex.sub_re] at hQdiffpos
    linarith
  have hwide : (q, Q) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper := by
    simp only [additiveWideClockRoom, Set.mem_setOf_eq]
    refine ⟨?_, hsize, ?_, ?_, ?_⟩
    · dsimp [additiveAChargeTheta0] at hthreshold
      linarith
    · have hmul := mul_le_mul_of_nonneg_right hΦslope hlogpos.le
      exact lt_of_le_of_lt hmul hslopeLog
    · have hmul := mul_le_mul_of_nonneg_right hangleΦ hqre.le
      linarith
    · have hmul := mul_le_mul_of_nonneg_right hangleΦ hQre.le
      linarith
  have hwideUnion : (q, Q) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle true ∪
      additiveWideClockRoom Φ.threshold Φ.slope Φ.angle false := by
    cases upper with
    | false => exact Or.inr hwide
    | true => exact Or.inl hwide
  have htheta1 : 1 ≤ additiveAChargeTheta0 Φ := by
    dsimp [additiveAChargeTheta0]
    linarith [hΦthreshold]
  have hslopeNonneg : 0 ≤ additiveAChargeSlope0 Φ := by
    linarith [hchargeSlope1]
  have hangleSmall : additiveAChargeAngle0 Φ ≤ 1 / 8 := by
    exact le_trans hangleTilt (by nlinarith [L.geometry.tilt_small])

  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hIpre : IsPreconnected I := by
    simpa [I] using (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  have habs (t : I) : |(t : ℝ)| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · linarith [t.property.1]
    · exact t.property.2
  have hnormScale (t : I) : ‖((t : ℂ) * δ)‖ ≤ ‖δ‖ := by
    calc
      ‖((t : ℂ) * δ)‖ = ‖(t : ℂ)‖ * ‖δ‖ := norm_mul _ _
      _ = |(t : ℝ)| * ‖δ‖ := by simp
      _ ≤ 1 * ‖δ‖ := mul_le_mul_of_nonneg_right (habs t) (norm_nonneg _)
      _ = ‖δ‖ := one_mul _
  have himScale (t : I) : |(((t : ℂ) * δ).im)| ≤ |δ.im| := by
    have him : ((t : ℂ) * δ).im = (t : ℝ) * δ.im := by simp
    rw [him, abs_mul]
    calc
      |(t : ℝ)| * |δ.im| ≤ 1 * |δ.im| :=
        mul_le_mul_of_nonneg_right (habs t) (abs_nonneg _)
      _ = |δ.im| := one_mul _
  have hδt (t : I) : ‖((t : ℂ) * δ)‖ < 2 * c' * m :=
    lt_of_le_of_lt (hnormScale t) hδ
  have himt (t : I) : |(((t : ℂ) * δ).im)| < Φ.deviation :=
    lt_of_le_of_lt (himScale t) hδim
  have hδt64 (t : I) : ‖((t : ℂ) * δ)‖ < 1 / 64 :=
    lt_of_le_of_lt (hnormScale t) hδsmall
  have hinverseRoom (t : I) : (q, (t : ℂ) * δ, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom htheta1 hslopeNonneg hanglepos hangleSmall hqQ (hδt64 t)

  let γ : I → ℂ × ℂ × ℂ := fun t => (q, (t : ℂ) * δ, Q)
  have hγcont : Continuous γ := by fun_prop
  have hγdomain (t : I) : γ t ∈
      {p | (p.1, p.2.2) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle true ∪
          additiveWideClockRoom Φ.threshold Φ.slope Φ.angle false ∧
        ‖p.2.1‖ < 2 * c' * m ∧ |p.2.1.im| < Φ.deviation} := by
    change (q, Q) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle true ∪
        additiveWideClockRoom Φ.threshold Φ.slope Φ.angle false ∧
      ‖(t : ℂ) * δ‖ < 2 * c' * m ∧ |((t : ℂ) * δ).im| < Φ.deviation
    exact ⟨hwideUnion, hδt t, himt t⟩
  let f : I → ℂ := fun t => Φ.endpoint q ((t : ℂ) * δ) Q
  have hfcont : Continuous f := by
    change Continuous ((fun p : ℂ × ℂ × ℂ => Φ.endpoint p.1 p.2.1 p.2.2) ∘ γ)
    exact Φ.endpoint_analytic.continuousOn.comp_continuous hγcont hγdomain
  let E : Set I := {t | ‖f t - Q‖ ≤ ‖Q‖ / 4}
  have hnormCont : Continuous (fun t : I => ‖f t - Q‖) :=
    continuous_norm.comp (hfcont.sub continuous_const)
  have hendpointEq : ∀ t : I, t ∈ E →
      Φ.endpoint q ((t : ℂ) * δ) Q = inverseAction (q, (t : ℂ) * δ, Q) := by
    intro t ht
    have hnear : ‖Φ.endpoint q ((t : ℂ) * δ) Q - Q‖ ≤ ‖Q‖ / 4 := by
      change ‖f t - Q‖ ≤ ‖Q‖ / 4 at ht
      simpa [f] using ht
    have haction := Φ.endpoint_action q ((t : ℂ) * δ) Q hwideUnion (hδt t) (himt t)
    exact (inverseAction_spec.2 _ (hinverseRoom t)).2.2 _ hnear haction
  have hstrict : ∀ t : I, t ∈ E → ‖f t - Q‖ < ‖Q‖ / 4 := by
    intro t ht
    have heq := hendpointEq t ht
    have hbound := (inverseAction_spec.2 _ (hinverseRoom t)).2.1
    have hcoef : 16 * ‖(t : ℂ) * δ‖ < 1 / 4 := by
      nlinarith [hδt64 t]
    calc
      ‖f t - Q‖ = ‖Φ.endpoint q ((t : ℂ) * δ) Q - Q‖ := rfl
      _ = ‖inverseAction (q, (t : ℂ) * δ, Q) - Q‖ := by rw [heq]
      _ ≤ 16 * ‖(t : ℂ) * δ‖ * ‖Q‖ := hbound
      _ < (1 / 4) * ‖Q‖ := mul_lt_mul_of_pos_right hcoef hQnorm
      _ = ‖Q‖ / 4 := by ring
  have hEeq : E = {t : I | ‖f t - Q‖ < ‖Q‖ / 4} := by
    ext t
    simp only [E, Set.mem_setOf_eq]
    constructor
    · exact hstrict t
    · exact fun h => le_of_lt h
  have hEclosed : IsClosed E := by
    change IsClosed {t : I | ‖f t - Q‖ ≤ ‖Q‖ / 4}
    exact isClosed_le hnormCont continuous_const
  have hEopen : IsOpen E := by
    rw [hEeq]
    exact isOpen_lt hnormCont continuous_const
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hIpre
  have hzero : Φ.endpoint q 0 Q = Q := by
    have hradius : 0 < 2 * c' * m := by positivity
    have hzeroeq := Φ.endpoint_action q 0 Q hwideUnion (by simpa using hradius)
      (by simpa using Φ.deviation_positive)
    simpa using hzeroeq
  have hEuniv : E = Set.univ := IsClopen.eq_univ ⟨hEclosed, hEopen⟩
      ⟨⟨0, by simp [I]⟩, by simp [E, f, hzero]; positivity⟩
  have hone : (⟨1, by simp [I]⟩ : I) ∈ E := by
    rw [hEuniv]
    exact Set.mem_univ _
  simpa using hendpointEq ⟨1, by simp [I]⟩ hone

end Hilbert16.AdditiveA
