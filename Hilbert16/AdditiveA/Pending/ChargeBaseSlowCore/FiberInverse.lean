import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FiberBound
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.GevreyInverse
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.TransformFormal
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal inverse of the lateral fiber change -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/- The formal inverse is that of the formal fiber change (`exists_gevrey_inverse` with `T i X u = fiberCoefficient i (X, u)`,
`exists_fiberCoefficient_bound`); at a working point `s = exp (-logarithm w) = w⁻¹`, the truncated formal inverse nearly
solves the actual equation (`exists_lateralTransform_formal`), and the regular fiber change (`L.regular`: `‖T' - 1‖ ≤ 1/4`)
moves distances by at least `3/4`, so it is close to `L.inverse x v`. Source: `06-additive.tex:285–294,351–364,416–473`. -/
/-- The inverse of the lateral fiber change has a Gevrey expansion in `w⁻¹` with coefficients analytic in
the formal arguments and the input state, and optimal truncation remainders at working points.
Source: `06-additive.tex:285–294,351–364,416–473`. -/
theorem exists_fiberInverse_formal {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (A : AdditiveASlowCoefficientLibrary L) :
    ∃ (V : ℕ → ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ → ℂ) (G : ℝ),
      1 ≤ G ∧
      (∀ j, AnalyticOnNhd ℂ (fun p : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) × ℂ =>
          V j p.1 p.2)
        (formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius ×ˢ
          Metric.ball 0 (A.formal.fiberRadius / 4))) ∧
      (∀ j X v, X ∈ formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius →
        ‖v‖ < A.formal.fiberRadius / 4 → ‖V j X v‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) ∧
      (∀ X v, V 0 X v = v) ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
        ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) (J : ℕ),
          L.geometry.threshold < q → 4 * q < R → 1 ≤ J → (J : ℝ) ≤ c * ‖x.2.1‖ →
          additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q R x →
          lateralFormalArguments L.geometry S upper q R x ∈
            formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius →
          ‖v‖ < A.formal.fiberRadius / 4 →
            ‖L.inverse upper q R x v -
                ∑ j ∈ Finset.range J, Complex.exp (-L.geometry.logarithm upper q R x.2.1) ^ j *
                  V j (lateralFormalArguments L.geometry S upper q R x) v‖ ≤
              K ^ (J + 1) * (J.factorial : ℝ) * (‖x.2.1‖ ^ J)⁻¹ := by
  set U := formalSlowRoom S A.formal.profileRadius A.formal.parameterRadius with hUdef
  have hU : IsOpen U := by
    have h1 : Continuous fun x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
        ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ :=
      continuous_norm.comp (continuous_pi fun i => continuous_apply _)
    have h2 : Continuous fun x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) =>
        ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ :=
      continuous_norm.comp ((continuous_pi fun i => continuous_apply _).sub continuous_const)
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  obtain ⟨C, hC, hCbd⟩ := exists_fiberCoefficient_bound A
  have hρ := A.formal.fiberRadius_positive
  obtain ⟨V, G, hG, hVan, hVbd, hV0, c₀, K₀, hc₀, hK₀, hinv⟩ :=
    exists_gevrey_inverse hU hρ hC (fun i X u => A.formal.fiberCoefficient i (X, u))
      (fun i p hp => A.formal.fiber_analytic i p
        ⟨hp.1.1, hp.1.2, by simpa [Metric.mem_ball, dist_zero_right] using hp.2⟩)
      (fun i X u hX hu => (hCbd i X u hX hu).1) (fun X u hX hu => (hCbd 0 X u hX hu).2)
  obtain ⟨K₂, c₂, hK₂, hc₂, hrem⟩ := exists_lateralTransform_formal L A
  refine ⟨V, G, hG, hVan, hVbd, hV0, 2 * (K₀ + K₂), min c₀ c₂, by positivity,
    lt_min hc₀ hc₂, ?_⟩
  intro upper q R x v J hq hR hJ hJc hwork hX hv
  set w := x.2.1 with hwdef
  have hdom : w ∈ L.geometry.domain upper q R := hwork.1.2.1
  have hexp := L.geometry.exponential upper q R w hq hR hdom
  have hs : Complex.exp (-L.geometry.logarithm upper q R w) = w⁻¹ := by
    rw [Complex.exp_neg, hexp]
  have hw0 : w ≠ 0 := fun h => Complex.exp_ne_zero _ (hexp.trans h)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hJw : (J : ℝ) * ‖w⁻¹‖ ≤ c₀ := by
    rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ hwpos]
    exact hJc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hwpos.le)
  set X := lateralFormalArguments L.geometry S upper q R x with hXdef
  obtain ⟨hV'small, hV'eq⟩ := hinv J X v w⁻¹ hJ hX hv hJw
  set V' := ∑ k ∈ Finset.range J, w⁻¹ ^ k * V k X v with hV'def
  have hV'ρ : ‖V'‖ < A.formal.fiberRadius := by linarith
  have hT := hrem upper q R x V' J hq hR hJ
    (hJc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hwpos.le)) hwork hX hV'ρ
  rw [hs] at hT
  rw [hs]
  have hpow : ‖w⁻¹‖ ^ J = (‖w‖ ^ J)⁻¹ := by rw [norm_inv, inv_pow]
  rw [hpow] at hV'eq
  -- the actual equation nearly holds at the truncated formal inverse
  have hnear : ‖L.transform upper q R x V' - v‖ ≤
      (K₀ ^ (J + 1) + K₂ ^ (J + 1)) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (L.transform upper q R x V')
      (∑ i ∈ Finset.range J, w⁻¹ ^ i * A.formal.fiberCoefficient i (X, V')) v
    have : ‖L.transform upper q R x V' - v‖ ≤
        K₂ ^ (J + 1) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ +
          K₀ ^ (J + 1) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := htri.trans (add_le_add hT hV'eq)
    linarith
  -- the inverse at the actual point
  have hxL : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R := by
    obtain ⟨h1, h2, h3, h4⟩ := hwork.1
    refine ⟨h1, h2, lt_trans h3 ?_, lt_trans h4 ?_⟩
    · linarith [A.formal.profileRoom, A.formal.profileRadius_positive]
    · linarith [A.formal.parameterRoom, A.formal.parameterRadius_positive]
  have hvL : ‖v‖ < L.stateRadius / 8 := by linarith [A.formal.fiberRadius_smaller]
  have hTV := L.inverse_right upper q R x v hq hR hxL hvL
  have hVt := L.inverse_room upper q R x v hq hR hxL hvL
  set Vt := L.inverse upper q R x v with hVtdef
  -- the fiber change moves distances by at least `3/4` on the state ball
  have hball : ∀ u ∈ Metric.ball (0 : ℂ) L.stateRadius,
      DifferentiableAt ℂ (L.transform upper q R x) u := by
    intro u hu
    have hu' : ‖u‖ < L.stateRadius := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have han := L.transform_analytic upper q R hq hR (x, u) ⟨hxL, hu'⟩
    exact (han.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hlip : ‖(L.transform upper q R x Vt - Vt) - (L.transform upper q R x V' - V')‖ ≤
      1 / 4 * ‖Vt - V'‖ := by
    have hmem1 : V' ∈ Metric.ball (0 : ℂ) L.stateRadius := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [A.formal.fiberRadius_smaller]
    have hmem2 : Vt ∈ Metric.ball (0 : ℂ) L.stateRadius := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [L.stateRadius_positive]
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u => L.transform upper q R x u - u)
      (fun u hu => (hball u hu).sub differentiableAt_id) (fun u hu => ?_)
      (convex_ball 0 L.stateRadius) hmem1 hmem2
    have hu' : ‖u‖ < L.stateRadius := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hd : deriv (fun u => L.transform upper q R x u - u) u =
        deriv (L.transform upper q R x) u - 1 := by
      have h : HasDerivAt (fun u => L.transform upper q R x u - u)
          (deriv (L.transform upper q R x) u - 1) u :=
        (hball u hu).hasDerivAt.sub (hasDerivAt_id' u)
      exact h.deriv
    rw [hd]
    exact L.regular upper q R x u hq hR hxL hu'
  have hdist : ‖Vt - V'‖ ≤ 4 / 3 * ‖L.transform upper q R x V' - v‖ := by
    have h1 : Vt - V' = (L.transform upper q R x Vt - L.transform upper q R x V') -
        ((L.transform upper q R x Vt - Vt) - (L.transform upper q R x V' - V')) := by ring
    have h2 : ‖Vt - V'‖ ≤ ‖L.transform upper q R x V' - v‖ + 1 / 4 * ‖Vt - V'‖ := by
      calc ‖Vt - V'‖ ≤ ‖L.transform upper q R x Vt - L.transform upper q R x V'‖ +
            ‖(L.transform upper q R x Vt - Vt) - (L.transform upper q R x V' - V')‖ := by
            rw [h1]; exact norm_sub_le _ _
        _ ≤ ‖L.transform upper q R x V' - v‖ + 1 / 4 * ‖Vt - V'‖ := by
            have h3 : ‖L.transform upper q R x Vt - L.transform upper q R x V'‖ =
                ‖L.transform upper q R x V' - v‖ := by rw [hTV, norm_sub_rev]
            rw [h3]; exact add_le_add le_rfl hlip
    linarith
  -- constants
  have hK : (4 / 3 : ℝ) * (K₀ ^ (J + 1) + K₂ ^ (J + 1)) ≤ (2 * (K₀ + K₂)) ^ (J + 1) := by
    have ha : K₀ ^ (J + 1) ≤ (K₀ + K₂) ^ (J + 1) := pow_le_pow_left₀ hK₀.le (by linarith) _
    have hb : K₂ ^ (J + 1) ≤ (K₀ + K₂) ^ (J + 1) := pow_le_pow_left₀ hK₂.le (by linarith) _
    have h4 : (4 : ℝ) ≤ 2 ^ (J + 1) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : 0 ≤ (K₀ + K₂) ^ (J + 1) := by positivity
    rw [mul_pow]
    nlinarith
  have hfac : (0 : ℝ) ≤ (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by positivity
  calc ‖Vt - V'‖ ≤ 4 / 3 * ‖L.transform upper q R x V' - v‖ := hdist
    _ ≤ 4 / 3 * ((K₀ ^ (J + 1) + K₂ ^ (J + 1)) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹) := by
        gcongr
    _ = (4 / 3 * (K₀ ^ (J + 1) + K₂ ^ (J + 1))) * ((J.factorial : ℝ) * (‖w‖ ^ J)⁻¹) := by ring
    _ ≤ (2 * (K₀ + K₂)) ^ (J + 1) * ((J.factorial : ℝ) * (‖w‖ ^ J)⁻¹) :=
        mul_le_mul_of_nonneg_right hK hfac
    _ = (2 * (K₀ + K₂)) ^ (J + 1) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by ring

end Hilbert16.AdditiveA
