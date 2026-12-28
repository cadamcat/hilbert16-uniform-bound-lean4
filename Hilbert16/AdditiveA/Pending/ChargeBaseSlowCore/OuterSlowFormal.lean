import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterEndpointArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlopeNormalization
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlopeSegment
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlopeTruncationDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlowPartDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The normalized slow increment at the outer endpoint and the formal slope primitive -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

set_option maxHeartbeats 1000000 in
/-- The slow increment at the outer endpoint, normalized at the anchor by the formal slope primitive, is the
truncated formal slope primitive at the outer endpoint up to `e^{-c ‖Q‖}`, for every small normalization proportion.
Assembly (routine given the four inputs): `F z := σ̃(x_z) - P^J(z)` with `P^J` the truncation at the lateral formal
arguments; on the segment `γ t = R + t (W - R)` (`slopeSegment_geometry`) `F' = (b - b^{<J})/z` (`slowPart_hasDerivAt`,
`slopeTruncation_hasDerivAt`), `‖b - b^{<J}‖ ≤ K^{J+1} J! ‖γ‖^{-J}` (`A.formal.lateral_remainder .slope 0`, empty word, `J ≤ c ‖Q‖/16`),
`‖W - R‖ ≤ 10 ‖Q‖` (`W = Q U'`, `‖U' - 1‖ < 1/8`), mean value inequality on `[0, 1]` (`HasDerivAt.comp_ofReal`,
`norm_image_sub_le_of_norm_deriv_le_segment'`): `‖F W - F R‖ ≤ 320 K (32 K p)^J ≤ 320 K e^{-(log 2) p ‖Q‖ / 2}` for
`p ≤ min (c/32) (1/(64 K))` (`J! ≤ J^J`); then `slopeNormalization_tail` and `outerEndpoint_arguments` with the principal `log_L q`.
Direct argument. Moduli `q' = ‖q‖`, `R_fr = 2 ‖Q‖`; `x_w = passagePoint S (q, Q, y) w`. (1) By `canonicalPrimitive_spec` and
`IsSlopePrimitive`, `d/dw σ̃(x_w) = b(w)/w` with `b = additiveAStateSlope` at the graph (`additiveALinearSlope` minus the
derivative of `sign (w + δ q log w)`, principal logarithm; `slowPrimitivePart`). (2) The segment `[R, W]` lies in the right half of
the polygon (`Re R, Re W > 0`; there the polygon is an intersection of half-planes; `R`: `‖q‖ < 2 R`, `obstacle < tilt/4`;
`W`: `passagePath_geometry`), consists of working points with `‖w‖ ≥ ‖Q‖/16`, and on it `‖b - b^{<J}‖ ≤ K^{J+1} J! ‖w‖^{-J}`
(`A.formal.lateral_remainder .slope 0`, empty word; `b^{<J} = additiveASlowPartial`). (3) `P^J(w) := (P.formal 1 _ _).truncation 0 1 J
(X(w)) (log w) (log q)` with the lateral formal arguments `X(w)` satisfies `w d/dw P^J(w) = b^{<J}(w)`
(`FormalSlowPrimitives.equation` for `e = 0`, `k = 1`, word degree `0`, `slowWordForcing` with the empty tail
`empty_word`; `w d/dw X_i = r_i X_i`, `w d/dw log (w/q) = 1`). Integrating along the segment,
`σ̃(x_W) - σ̃(x_R) = P^J(W) - P^J(R) + O(‖Q‖ K^{J+1} J! (‖Q‖/16)^{-J})`. (4) `slowChargeNormalization P ε R q _ = P^{J_R}(R)`,
`J_R = max 1 ⌊ε R⌋`, and `P^{J_R}(R) - P^J(R)` is a Gevrey tail (`FormalSlowPrimitives.gevrey`; `|log (R/q)| ≤ 1 + log (16 ‖Q‖)`)
between two orders proportional to `‖Q‖` (`‖Q‖/8 ≤ R ≤ 8 ‖Q‖`), `e^{-c ‖Q‖}` once `ε, p` are small against the Gevrey constant.
(5) At `W`: `X(W) = outerArguments ζ y`, `log W = log Q + log U'` (`outerEndpoint_arguments`).
Source: `06-additive.tex:729–826,851–866`. -/
theorem slowChargeIncrement_formal {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖slowChargeIncrement P upper ε R q Q (additiveAComplexBoundedCLM C w)
                (inverseAction (q, (additiveAComplexBoundedCLM C w).1, Q)) -
              (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 J
                (outerArguments S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))
                (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w)))
                (Complex.log q)‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  obtain ⟨ε₀, hε₀, hN⟩ := slopeNormalization_tail P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨K, c, hK, hc, hrem⟩ := A.formal.lateral_remainder .slope 0
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨p₁, hp₁, hN'⟩ := hN ε hε hεε
  refine ⟨min p₁ (min (c / 32) (1 / (64 * K))),
    lt_min hp₁ (lt_min (by positivity) (by positivity)), fun p hp hpp => ?_⟩
  obtain ⟨T₁, d₁, C₁, hd₁, hC₁, hN''⟩ := hN' p hp (hpp.trans (min_le_left _ _))
  have hpc : p ≤ c / 32 := hpp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpK : p ≤ 1 / (64 * K) := hpp.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max T₁ 1, min d₁ (Real.log 2 * p / 2), C₁ + 320 * K, lt_min hd₁ (by positivity),
    by positivity, ?_⟩
  intro q Q hqQ hT w hw R hR1 hR2 hqR J hJ1 hJ2
  have hQ1 : 1 < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  have hQpos : 0 < ‖Q‖ := by linarith
  have hqre : θ₀ < q.re := hqQ.1
  have hq3 : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hthr : L.geometry.threshold < ‖q‖ := by
    linarith [le_max_right 1 L.geometry.threshold, Complex.re_le_norm q]
  have h4 : 4 * ‖q‖ < 2 * ‖Q‖ := by linarith [norm_nonneg q]
  have hJpos : 0 < J := by
    have : (0 : ℝ) < J := by nlinarith [mul_pos hp hQpos]
    exact_mod_cast this
  have hJ : 1 ≤ J := hJpos
  obtain ⟨hLq, hseg⟩ := slopeSegment_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper q Q hqQ w hw
    R hR1 hR2 hqR
  obtain ⟨hWeq, hLW, hXW, -, -⟩ :=
    outerEndpoint_arguments P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper q Q hqQ w hw
  have hr : 0 < r := by
    show 0 < additiveAChargeRadius (additiveASlowDenominator S)
    unfold additiveAChargeRadius; positivity
  have hζ : chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) :=
    Metric.ball_subset_ball (by linarith)
      (chargeArguments_wide (additiveASlowDenominator_pos S) hθ1 upper hqQ (R := 0)
        (by positivity)).1
  have hU := ((outerArguments_analytic (κ := κ) P hc' hcc C).2.2 _ hζ w hw).1
  set y := additiveAComplexBoundedCLM C w with hy
  set W := inverseAction (q, y.1, Q) with hWdef
  have hRpos : 0 < R := by linarith
  have hWR : ‖W - (R : ℂ)‖ ≤ 10 * ‖Q‖ := by
    have hUn : ‖outerUnit S (chargeArguments d q Q) y‖ ≤ 9 / 8 := by
      have := norm_sub_norm_le (outerUnit S (chargeArguments d q Q) y) 1
      rw [norm_one] at this; linarith
    have hWn : ‖W‖ ≤ 9 / 8 * ‖Q‖ := by
      rw [hWeq, norm_mul]; nlinarith [norm_nonneg Q]
    calc ‖W - (R : ℂ)‖ ≤ ‖W‖ + ‖(R : ℂ)‖ := norm_sub_le _ _
      _ ≤ 9 / 8 * ‖Q‖ + 8 * ‖Q‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]; linarith
      _ ≤ 10 * ‖Q‖ := by linarith
  -- the difference of the slow part and the truncated formal primitive along the segment
  set B := P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ)) with hB
  let F : ℂ → ℂ := fun z =>
    slowPrimitivePart S (canonicalPrimitive L upper ‖q‖ (2 * ‖Q‖)) y.1 q (passagePoint S (q, Q, y) z) -
      B.truncation 0 1 J
        (lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z))
        (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) z) (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q)
  let F' : ℂ → ℂ := fun z =>
    L.entry .slope upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) z) / z -
      additiveASlowPartial L A.formal.coefficient .slope J upper ‖q‖ (2 * ‖Q‖)
        (passagePoint S (q, Q, y) z) / z
  let γ : ℝ → ℂ := fun t => (R : ℂ) + (t : ℂ) * (W - R)
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' (γ t)) (γ t) := by
    intro t ht
    obtain ⟨hpoly, hre, -, -, hX⟩ := hseg t ht
    have h1 := slowPart_hasDerivAt P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper q Q hqQ w hw (γ t) hpoly hre
    have h2 := slopeTruncation_hasDerivAt P upper hthr h4 (passagePoint S (q, Q, y) (γ t))
      (Or.inl (Or.inl hpoly)) hX J
    exact h1.sub h2
  -- the bound of the derivative
  set E : ℝ := 10 * ‖Q‖ * (K ^ (J + 1) * (J.factorial : ℝ) * (32 / ‖Q‖) ^ (J + 1)) with hE
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖F' (γ t) * (W - R)‖ ≤ E := by
    intro t ht
    obtain ⟨-, -, hnorm, hwork, -⟩ := hseg t (Ico_subset_Icc_self ht)
    have hγpos : 0 < ‖γ t‖ := by linarith [div_pos hQpos (by norm_num : (0 : ℝ) < 32)]
    have hJc : (J : ℝ) ≤ c * ‖(passagePoint S (q, Q, y) (γ t)).2.1‖ := by
      show (J : ℝ) ≤ c * ‖γ t‖
      nlinarith [hJ2, mul_le_mul_of_nonneg_right hpc hQpos.le]
    have hr1 := hrem upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (γ t)) [] J hthr h4
      (Nat.zero_le 0) hJ hJc hwork
    simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero,
      zero_sub, Prod.mk.eta] at hr1
    rw [Real.rpow_eq_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at hr1
    have hr2 : ‖L.entry .slope upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (γ t)) -
        additiveASlowPartial L A.formal.coefficient .slope J upper ‖q‖ (2 * ‖Q‖)
          (passagePoint S (q, Q, y) (γ t))‖ ≤ K ^ (J + 1) * (J.factorial : ℝ) * (‖γ t‖ ^ J)⁻¹ := hr1
    have hF'eq : F' (γ t) = (L.entry .slope upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (γ t)) -
        additiveASlowPartial L A.formal.coefficient .slope J upper ‖q‖ (2 * ‖Q‖)
          (passagePoint S (q, Q, y) (γ t))) / γ t := by
      simp only [F']; ring
    have hpow : (‖γ t‖ ^ J)⁻¹ / ‖γ t‖ ≤ (32 / ‖Q‖) ^ (J + 1) := by
      have e1 : (‖γ t‖ ^ J)⁻¹ / ‖γ t‖ = (‖γ t‖ ^ (J + 1))⁻¹ := by
        rw [pow_succ, mul_inv, div_eq_mul_inv]
      have e2 : (32 / ‖Q‖) ^ (J + 1) = ((‖Q‖ / 32) ^ (J + 1))⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [e1, e2]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnorm _)
    calc ‖F' (γ t) * (W - R)‖
        = ‖L.entry .slope upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (γ t)) -
            additiveASlowPartial L A.formal.coefficient .slope J upper ‖q‖ (2 * ‖Q‖)
              (passagePoint S (q, Q, y) (γ t))‖ / ‖γ t‖ * ‖W - R‖ := by
          rw [hF'eq, norm_mul, norm_div]
      _ ≤ K ^ (J + 1) * (J.factorial : ℝ) * (‖γ t‖ ^ J)⁻¹ / ‖γ t‖ * (10 * ‖Q‖) := by
          gcongr
      _ = K ^ (J + 1) * (J.factorial : ℝ) * ((‖γ t‖ ^ J)⁻¹ / ‖γ t‖) * (10 * ‖Q‖) := by ring
      _ ≤ K ^ (J + 1) * (J.factorial : ℝ) * (32 / ‖Q‖) ^ (J + 1) * (10 * ‖Q‖) := by gcongr
      _ = E := by rw [hE]; ring
  -- mean value inequality along the segment
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => F (γ t))
    (f' := fun t => F' (γ t) * (W - R)) (C := E) (a := 0) (b := 1)
    (fun t ht => by
      have hlin : HasDerivAt (fun s : ℂ => (R : ℂ) + s * (W - R)) (W - R) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const (W - (R : ℂ))).const_add (R : ℂ)
      exact (HasDerivAt.comp_ofReal ((hFd t ht).comp (t : ℂ) hlin)).hasDerivWithinAt)
    hbound 1 ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = W := by simp [γ]
  have hγ0 : γ 0 = (R : ℂ) := by simp [γ]
  simp only [hγ1, hγ0, sub_zero, mul_one] at hmv
  -- the exponential bound of `E`
  have hE1 : E ≤ 320 * K * (32 * K * p) ^ J := by
    have hfac : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
    have hJQ : (J : ℝ) / ‖Q‖ ≤ p := by rw [div_le_iff₀ hQpos]; linarith
    have hQne : ‖Q‖ ≠ 0 := hQpos.ne'
    calc E = 320 * K * ((32 * K / ‖Q‖) ^ J * (J.factorial : ℝ)) := by
          rw [hE, div_pow, div_pow, pow_succ, pow_succ, pow_succ]; field_simp; ring
      _ ≤ 320 * K * ((32 * K / ‖Q‖) ^ J * (J : ℝ) ^ J) := by gcongr
      _ = 320 * K * (32 * K * ((J : ℝ) / ‖Q‖)) ^ J := by rw [← mul_pow]; ring
      _ ≤ 320 * K * (32 * K * p) ^ J := by gcongr
  have hE2 : (32 * K * p) ^ J ≤ (1 / 2 : ℝ) ^ J := by
    have : 32 * K * p ≤ 1 / 2 := by
      calc 32 * K * p ≤ 32 * K * (1 / (64 * K)) := by gcongr
        _ = 1 / 2 := by field_simp; ring
    exact pow_le_pow_left₀ (by positivity) this J
  have hE3 : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(Real.log 2 * p / 2 * ‖Q‖)) := by
    have e : (1 / 2 : ℝ) ^ J = Real.exp (-((J : ℝ) * Real.log 2)) := by
      rw [show -((J : ℝ) * Real.log 2) = (J : ℝ) * Real.log (1 / 2) by
        rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hNR := hN'' q Q hqQ (lt_of_le_of_lt (le_max_left _ _) hT) w hw R hR1 hR2 hqR J hJ1 hJ2
  -- assemble
  have hsplit : slowChargeIncrement P upper ε R q Q y W -
      B.truncation 0 1 J (outerArguments S (chargeArguments d q Q) y)
        (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q) y)) (Complex.log q) =
      (F W - F (R : ℂ)) +
        (slowChargeNormalization P ε R q (passageParameters S Q y.1 y.2.1 y.2.2.2) -
          B.truncation 0 1 J
            (lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (R : ℂ)))
            (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) (R : ℂ))
            (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q)) := by
    simp only [F, slowChargeIncrement]
    rw [hXW, hLW, hLq]
    ring
  have x1 : Real.exp (-(Real.log 2 * p / 2 * ‖Q‖)) ≤
      Real.exp (-(min d₁ (Real.log 2 * p / 2) * ‖Q‖)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hQpos.le))
  have x2 : Real.exp (-(d₁ * ‖Q‖)) ≤ Real.exp (-(min d₁ (Real.log 2 * p / 2) * ‖Q‖)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hQpos.le))
  rw [hsplit]
  calc _ ≤ ‖F W - F (R : ℂ)‖ + ‖slowChargeNormalization P ε R q
          (passageParameters S Q y.1 y.2.1 y.2.2.2) -
        B.truncation 0 1 J
          (lateralFormalArguments L.geometry S upper ‖q‖ (2 * ‖Q‖) (passagePoint S (q, Q, y) (R : ℂ)))
          (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) (R : ℂ))
          (L.geometry.logarithm upper ‖q‖ (2 * ‖Q‖) q)‖ := norm_add_le _ _
    _ ≤ 320 * K * Real.exp (-(Real.log 2 * p / 2 * ‖Q‖)) + C₁ * Real.exp (-(d₁ * ‖Q‖)) := by
        refine add_le_add ?_ hNR
        calc ‖F W - F (R : ℂ)‖ ≤ E := hmv
          _ ≤ 320 * K * (32 * K * p) ^ J := hE1
          _ ≤ 320 * K * (1 / 2 : ℝ) ^ J := by gcongr
          _ ≤ 320 * K * Real.exp (-(Real.log 2 * p / 2 * ‖Q‖)) := by gcongr
    _ ≤ (C₁ + 320 * K) * Real.exp (-(min d₁ (Real.log 2 * p / 2) * ‖Q‖)) := by nlinarith

end Hilbert16.AdditiveA
