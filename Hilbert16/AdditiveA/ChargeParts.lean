import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Parts of the charge data of the damped additive passage

The rooms, jets and small arguments of the charge data of a damped certificate, read from the
continued passage `Φ`:

* `additiveASlowDenominator`, `additiveAChargeRadius`, `chargeArguments_mem_ball`: the common
  denominator of the slow exponents and a radius of the analytic small arguments on the clock
  room;
* `lateralTransform_truncatedCharge_bound`: the degree-`K` truncation of the final fiber
  transform in the charge `P U`;
* `additiveAComplexBoundedCLM`, `additiveAChargeRoom`, `additiveAChargeBase`: the complex
  bounded point of a complex ambient point, the bounded room of a certificate and the continued
  passage as a function of `(q, Q, w)`; `additiveAChargeRoom_facts`, `additiveA_chargeRoom_choice`:
  its rooms with ball margins;
* `additiveAChargeBase_analytic`, `additiveAChargeBase_bound`: the continued passage is
  holomorphic and bounded on the wide clock rooms (`additiveWideClockRoom`);
* `additiveA_chargeJetPart_of_wideExtension`: the rooms and word jets of the charge data
  (`AdditiveChargeJetPart`, shared with the residual model) by Cauchy estimates on the wide rooms.

Source: `06-additive.tex:129–170,1065–1089,1173–1208`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveB (additiveWordJet AdditiveChargeJetPart)
open scoped BigOperators

/-- Product of the denominators of the rational slow exponents of `S`. -/
def additiveASlowDenominator (S : AdditiveASpec) : ℕ :=
  ∏ j : Fin S.slow.count, (S.slow.exponent j).den

theorem additiveASlowDenominator_pos (S : AdditiveASpec) :
    0 < additiveASlowDenominator S :=
  Finset.prod_pos fun j _ => (S.slow.exponent j).pos

theorem additiveASlowDenominator_dvd (S : AdditiveASpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveASlowDenominator S :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- Common polydisc radius covering `chargeArguments d q Q` on every clock room. -/
def additiveAChargeRadius (d : ℕ) : ℝ := 16 * (d : ℝ) + 32

theorem additiveAChargeRadius_pos (d : ℕ) : 0 < additiveAChargeRadius d := by
  unfold additiveAChargeRadius; positivity

lemma norm_chargePower_eq (d : ℕ) (j : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖chargePower d j z‖ = ‖z‖ ^ ((j : ℝ) / (d : ℝ)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * ((j : ℂ) / (d : ℂ))).re = Real.log ‖z‖ * ((j : ℝ) / (d : ℝ)) := by
    have hdiv : ((j : ℂ) / (d : ℂ)) = (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, mul_comm, Complex.re_ofReal_mul, Complex.log_re, mul_comm]
  rw [hre, ← Real.rpow_def_of_pos hzn]

lemma norm_complex_log_le {z : ℂ} :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  calc ‖Complex.log z‖
      = ‖((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
    _ ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |z.arg| := by
          rw [Complex.log_re, Complex.log_im, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    _ ≤ |Real.log ‖z‖| + Real.pi := by linarith [Complex.abs_arg_le_pi z]

lemma rpow_neg_inv_mul_log_le {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) :
    x ^ ((-1 : ℝ) / (d : ℝ)) * Real.log x ≤ (d : ℝ) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set y : ℝ := x ^ (1 / (d : ℝ)) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hlogy : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
  have hlogx : Real.log y = (1 / (d : ℝ)) * Real.log x := Real.log_rpow hx0 (1 / (d : ℝ))
  have h1 : Real.log x ≤ (d : ℝ) * y := by
    have hmul := mul_le_mul_of_nonneg_left hlogy hd0.le
    rw [hlogx] at hmul
    have hcancel : (d : ℝ) * ((1 / (d : ℝ)) * Real.log x) = Real.log x := by
      field_simp [hd0.ne']
    linarith
  have hinv : x ^ ((-1 : ℝ) / (d : ℝ)) = y⁻¹ := by
    rw [hydef, show (-1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) by ring, Real.rpow_neg hx0.le]
  rw [hinv]
  calc y⁻¹ * Real.log x ≤ y⁻¹ * ((d : ℝ) * y) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hy0.le)
    _ = (d : ℝ) := by field_simp [hy0.ne']

/-- On any lateral clock room beyond threshold `1`, the five small analytic arguments
`chargeArguments d q Q` lie in the open ball of radius `additiveAChargeRadius d / 2`.
Source: `06-additive.tex:1212–1252`. -/
theorem chargeArguments_mem_ball {d : ℕ} (hd : 0 < d) {θ s α : ℝ} (hθ : 1 ≤ θ)
    (upper : Bool) {q Q : ℂ} (hqQ : (q, Q) ∈ additiveAClockRoom θ s α upper) :
    chargeArguments d q Q ∈ Metric.ball 0 (additiveAChargeRadius d / 2) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqre : 1 < q.re := lt_of_le_of_lt hθ hqQ.1
  have hqn1 : 1 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hqn0 : 0 < ‖q‖ := lt_trans zero_lt_one hqn1
  have hqne : q ≠ 0 := norm_pos_iff.mp hqn0
  have hQ4 : 4 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hQn1 : 1 < ‖Q‖ := by linarith
  have hQn0 : 0 < ‖Q‖ := lt_trans zero_lt_one hQn1
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQn0
  have hratio_ge : 1 ≤ ‖Q‖ / ‖q‖ := by
    rw [one_le_div hqn0]; linarith
  have hratio_pos : 0 < ‖Q‖ / ‖q‖ := div_pos hQn0 hqn0
  have hprod_eq : ‖chargePower d 1 q * chargePower d (-1) Q‖ =
      (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) := by
    rw [norm_mul, norm_chargePower_eq d 1 hqne, norm_chargePower_eq d (-1) hQne]
    simp only [Int.cast_one, Int.cast_neg]
    have hq_inv : ‖q‖ ^ ((1 : ℝ) / (d : ℝ)) = (‖q‖ ^ ((-1 : ℝ) / (d : ℝ)))⁻¹ := by
      rw [show (-1 : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) by ring, Real.rpow_neg hqn0.le, inv_inv]
    rw [hq_inv, mul_comm, ← div_eq_mul_inv,
      ← Real.div_rpow hQn0.le hqn0.le ((-1 : ℝ) / (d : ℝ))]
  have hneg_exp : (-1 : ℝ) / (d : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hd0.le
  have hprod_le_one : (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hratio_ge hneg_exp
  have hQpow_le_one : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQn1.le hneg_exp
  have hqpow_le_one : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hqn1.le hneg_exp
  have hQpow_le_qpow : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hqn0 (by linarith) hneg_exp
  have hrad_half : additiveAChargeRadius d / 2 = 8 * (d : ℝ) + 16 := by
    unfold additiveAChargeRadius; ring
  rw [Metric.mem_ball, dist_zero_right, hrad_half]
  rw [pi_norm_lt_iff (by positivity)]
  rintro ⟨_ | _ | _ | _ | _ | n, hi⟩
  · change ‖chargePower d 1 q * chargePower d (-1) Q‖ < 8 * (d : ℝ) + 16
    rw [hprod_eq]
    linarith
  · change ‖chargePower d 1 q * chargePower d (-1) Q * (Complex.log Q - Complex.log q)‖ <
      8 * (d : ℝ) + 16
    rw [norm_mul, hprod_eq]
    have hlog_diff : ‖Complex.log Q - Complex.log q‖ ≤ Real.log (‖Q‖ / ‖q‖) + 2 * Real.pi := by
      calc ‖Complex.log Q - Complex.log q‖
          = ‖((Complex.log Q - Complex.log q).re : ℂ) +
              ((Complex.log Q - Complex.log q).im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖((Complex.log Q - Complex.log q).re : ℂ)‖ +
              ‖((Complex.log Q - Complex.log q).im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |Real.log ‖Q‖ - Real.log ‖q‖| + |Q.arg - q.arg| := by
              rw [Complex.sub_re, Complex.log_re, Complex.log_re, Complex.sub_im, Complex.log_im,
                Complex.log_im, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ ≤ Real.log (‖Q‖ / ‖q‖) + 2 * Real.pi := by
              have hdiv_log : Real.log ‖Q‖ - Real.log ‖q‖ = Real.log (‖Q‖ / ‖q‖) :=
                (Real.log_div hQn0.ne' hqn0.ne').symm
              rw [hdiv_log, abs_of_nonneg (Real.log_nonneg hratio_ge)]
              have ha1 := Complex.abs_arg_le_pi Q
              have ha2 := Complex.abs_arg_le_pi q
              have ha3 : |Q.arg - q.arg| ≤ |Q.arg| + |q.arg| := abs_sub _ _
              linarith
    have h1 := rpow_neg_inv_mul_log_le hd hratio_ge
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    have hrpos : 0 ≤ (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hratio_pos.le _
    have h2 : (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * (2 * Real.pi) ≤ 8 := by
      calc (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * (2 * Real.pi)
          ≤ 1 * 8 := mul_le_mul hprod_le_one hpi (by positivity) zero_le_one
        _ = 8 := one_mul 8
    calc (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log Q - Complex.log q‖
        ≤ (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) *
            (Real.log (‖Q‖ / ‖q‖) + 2 * Real.pi) := mul_le_mul_of_nonneg_left hlog_diff hrpos
      _ = (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * Real.log (‖Q‖ / ‖q‖) +
            (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * (2 * Real.pi) := mul_add _ _ _
      _ ≤ (d : ℝ) + 8 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · change ‖chargePower d (-1) Q * Complex.log Q‖ < 8 * (d : ℝ) + 16
    rw [norm_mul, norm_chargePower_eq d (-1) hQne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogQ : ‖Complex.log Q‖ ≤ Real.log ‖Q‖ + Real.pi := by
      have := @norm_complex_log_le Q
      rwa [abs_of_nonneg (Real.log_nonneg hQn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le hd hQn1.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hrpos : 0 ≤ ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hQn0.le _
    have h2 : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi ≤ 4 := by
      calc ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi
          ≤ 1 * 4 := mul_le_mul hQpow_le_one hpi Real.pi_pos.le zero_le_one
        _ = 4 := one_mul 4
    calc ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log Q‖
        ≤ ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * (Real.log ‖Q‖ + Real.pi) :=
          mul_le_mul_of_nonneg_left hlogQ hrpos
      _ = ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.log ‖Q‖ +
          ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi := mul_add _ _ _
      _ ≤ (d : ℝ) + 4 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · change ‖chargePower d (-1) Q * Complex.log q‖ < 8 * (d : ℝ) + 16
    rw [norm_mul, norm_chargePower_eq d (-1) hQne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogq : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
      have := @norm_complex_log_le q
      rwa [abs_of_nonneg (Real.log_nonneg hqn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le hd hqn1.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h2 : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi ≤ 4 := by
      calc ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi
          ≤ 1 * 4 := mul_le_mul hqpow_le_one hpi Real.pi_pos.le zero_le_one
        _ = 4 := one_mul 4
    calc ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log q‖
        ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log q‖ :=
          mul_le_mul_of_nonneg_right hQpow_le_qpow (norm_nonneg _)
      _ ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * (Real.log ‖q‖ + Real.pi) :=
          mul_le_mul_of_nonneg_left hlogq (Real.rpow_nonneg hqn0.le _)
      _ = ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.log ‖q‖ +
          ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi := mul_add _ _ _
      _ ≤ (d : ℝ) + 4 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · change ‖chargePower d (-1) q * Complex.log q‖ < 8 * (d : ℝ) + 16
    rw [norm_mul, norm_chargePower_eq d (-1) hqne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogq : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
      have := @norm_complex_log_le q
      rwa [abs_of_nonneg (Real.log_nonneg hqn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le hd hqn1.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hrpos : 0 ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hqn0.le _
    have h2 : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi ≤ 4 := by
      calc ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi
          ≤ 1 * 4 := mul_le_mul hqpow_le_one hpi Real.pi_pos.le zero_le_one
        _ = 4 := one_mul 4
    calc ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log q‖
        ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * (Real.log ‖q‖ + Real.pi) :=
          mul_le_mul_of_nonneg_left hlogq hrpos
      _ = ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.log ‖q‖ +
          ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi := mul_add _ _ _
      _ ≤ (d : ℝ) + 4 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · omega

/-- Cauchy derivative bound on a doubled disk: a holomorphic function bounded by `B` on
`ball c (2 * r)` has derivative bounded by `B / r` on `ball c r`. -/
private theorem norm_deriv_le_of_doubled_ball {g : ℂ → ℂ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball c (2 * r)))
    (hB : ∀ u ∈ Metric.ball c (2 * r), ‖g u‖ ≤ B) {u : ℂ} (hu : u ∈ Metric.ball c r) :
    ‖deriv g u‖ ≤ B / r := by
  have hsub : Metric.closedBall u r ⊆ Metric.ball c (2 * r) := by
    intro z hz
    refine Metric.mem_ball.2 (lt_of_le_of_lt (dist_triangle z u c) ?_)
    rw [two_mul]
    exact add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hz) (Metric.mem_ball.1 hu)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball hsub) fun z hz => hB z (hsub (Metric.sphere_subset_closedBall hz))

/-- Every word jet of a holomorphic function on `V` is holomorphic on `V`.
Source: `06-additive.tex:1197–1208`. -/
theorem additiveAWordJet_analytic {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) {F : ℂ → ℂ → ComplexSpace a → ℂ}
    {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F word p.1 p.2.1 p.2.2) V := by
  induction word with
  | nil => exact hF
  | cons j rest ih =>
    let v : ℂ × ℂ × ComplexSpace a :=
      (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        complexify (model.withoutClocks (Pi.single j (1 : ℝ))))
    exact (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd ih.fderiv

/-- Inductive Cauchy bound for word jets: if `F` is holomorphic and bounded by `M` on `V`,
then every word jet of `F` is uniformly bounded on any set `W` whose points have their
`r`-balls inside `V`. Source: `06-additive.tex:1197–1208`. -/
theorem additiveAWordJet_bound {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) {F : ℂ → ℂ → ComplexSpace a → ℂ}
    {V : Set (ℂ × ℂ × ComplexSpace a)} {M : ℝ} (hM0 : 0 ≤ M)
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (hM : ∀ p ∈ V, ‖F p.1 p.2.1 p.2.2‖ ≤ M) (word : List (Fin a)) :
    ∀ {W : Set (ℂ × ℂ × ComplexSpace a)} {r : ℝ}, 0 < r →
      (∀ p ∈ W, Metric.ball p r ⊆ V) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ W, ‖additiveWordJet model F word p.1 p.2.1 p.2.2‖ ≤ C := by
  induction word with
  | nil =>
    intro W r hr hW
    exact ⟨M, hM0, fun p hp => hM p (hW p hp (Metric.mem_ball_self hr))⟩
  | cons j rest ih =>
    intro W r hr hW
    let v : ℂ × ℂ × ComplexSpace a :=
      (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
        complexify (model.withoutClocks (Pi.single j (1 : ℝ))))
    let W' : Set (ℂ × ℂ × ComplexSpace a) := {q | Metric.ball q (r / 2) ⊆ V}
    obtain ⟨C', hC'0, hC'⟩ := ih (half_pos hr) (W := W') (fun _ hq => hq)
    let G : ℂ × ℂ × ComplexSpace a → ℂ :=
      fun q => additiveWordJet model F rest q.1 q.2.1 q.2.2
    have hGa : AnalyticOnNhd ℂ G V := additiveAWordJet_analytic model hF rest
    have hv1 : 0 < ‖v‖ + 1 := by positivity
    let ρ : ℝ := r / (4 * (‖v‖ + 1))
    have hρ : 0 < ρ := div_pos hr (by positivity)
    refine ⟨C' / ρ, div_nonneg hC'0 hρ.le, fun p hp => ?_⟩
    let g : ℂ → ℂ := fun t => G (p + t • v)
    have hstep : ∀ t ∈ Metric.ball (0 : ℂ) (2 * ρ),
        p + t • v ∈ W' ∧ HasDerivAt g (fderiv ℂ G (p + t • v) v) t := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have htv : ‖t • v‖ < r / 2 := by
        rw [norm_smul]
        have h1 : ‖t‖ * ‖v‖ ≤ ‖t‖ * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
        have h2 : (2 * ρ) * (‖v‖ + 1) = r / 2 := by
          dsimp [ρ]; field_simp [hv1.ne']; ring
        have h3 : ‖t‖ * (‖v‖ + 1) < (2 * ρ) * (‖v‖ + 1) :=
          mul_lt_mul_of_pos_right ht hv1
        linarith
      have hmemW' : p + t • v ∈ W' := by
        intro z hz
        apply hW p hp
        rw [Metric.mem_ball] at hz ⊢
        have hd : dist (p + t • v) p = ‖t • v‖ := by
          rw [dist_eq_norm, add_sub_cancel_left]
        calc dist z p ≤ dist z (p + t • v) + dist (p + t • v) p := dist_triangle _ _ _
          _ < r / 2 + r / 2 := by rw [hd]; exact add_lt_add hz htv
          _ = r := add_halves r
      have hmemV : p + t • v ∈ V := hmemW' (Metric.mem_ball_self (half_pos hr))
      have hGdiff : DifferentiableAt ℂ G (p + t • v) := (hGa _ hmemV).differentiableAt
      have hlin : HasDerivAt (fun s : ℂ => p + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add p
      have hcomp : HasDerivAt (G ∘ fun s : ℂ => p + s • v) (fderiv ℂ G (p + t • v) v) t :=
        HasFDerivAt.comp_hasDerivAt_of_eq t hGdiff.hasFDerivAt hlin rfl
      exact ⟨hmemW', hcomp⟩
    have hgdiff : DifferentiableOn ℂ g (Metric.ball 0 (2 * ρ)) :=
      fun t ht => (hstep t ht).2.differentiableAt.differentiableWithinAt
    have hgbnd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * ρ), ‖g t‖ ≤ C' :=
      fun t ht => hC' _ (hstep t ht).1
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
    have hderiv0 : deriv g 0 = additiveWordJet model F (j :: rest) p.1 p.2.1 p.2.2 := by
      have hd := (hstep 0 (Metric.mem_ball_self (by positivity))).2.deriv
      simpa [g, G, additiveWordJet, v] using hd
    rw [← hderiv0]
    exact norm_deriv_le_of_doubled_ball hρ hgdiff hgbnd h0mem

/-- Word jets of a holomorphic extension through a continuous ℝ-linear embedding restrict
to the real `independentJet` on the open real kernel domain.
Source: `06-additive.tex:1197–1208`. -/
theorem additiveAWordJet_real {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) {F : ℂ → ℂ → ComplexSpace a → ℂ}
    {V : Set (ℂ × ℂ × ComplexSpace a)}
    (hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2) V)
    (L : Space a →L[ℝ] ℂ × ℂ × ComplexSpace a)
    (hL : ∀ x, L x = (((model.clock 0 x : ℝ) : ℂ), ((model.clock 1 x : ℝ) : ℂ),
      complexify (model.withoutClocks x)))
    (hdom : IsOpen K.domain) (hV : ∀ x ∈ K.domain, L x ∈ V)
    (hreal : ∀ x ∈ K.domain, ((K.transfer x : ℝ) : ℂ) =
      F (model.clock 0 x : ℂ) (model.clock 1 x : ℂ) (complexify (model.withoutClocks x)))
    (word : List (Fin a)) : ∀ x ∈ K.domain,
      ((independentJet word K.transfer x : ℝ) : ℂ) =
        additiveWordJet model F word (model.clock 0 x : ℂ) (model.clock 1 x : ℂ)
          (complexify (model.withoutClocks x)) := by
  induction word with
  | nil =>
      intro x hx
      exact hreal x hx
  | cons j rest ih =>
      intro x hx
      dsimp [independentJet]
      set f : Space a → ℝ := independentJet rest K.transfer
      set G_rest : (ℂ × ℂ × ComplexSpace a) → ℂ :=
        fun p => additiveWordJet model F rest p.1 p.2.1 p.2.2
      have hG_an : AnalyticOnNhd ℂ G_rest V := additiveAWordJet_analytic model hF rest
      have hdiff : DifferentiableAt ℂ G_rest (L x) := (hG_an (L x) (hV x hx)).differentiableAt
      have hcomp : HasFDerivAt (G_rest ∘ L) (((fderiv ℂ G_rest (L x)).restrictScalars ℝ).comp L) x :=
        HasFDerivAt.comp x (hdiff.hasFDerivAt.restrictScalars ℝ) L.hasFDerivAt
      set g' : Space a →L[ℝ] ℂ := ((fderiv ℂ G_rest (L x)).restrictScalars ℝ).comp L
      have heq_c : (fun y => ((f y : ℝ) : ℂ)) =ᶠ[nhds x] (G_rest ∘ L) := by
        filter_upwards [hdom.mem_nhds hx] with y hy
        change ((independentJet rest K.transfer y : ℝ) : ℂ) = G_rest (L y)
        rw [ih y hy]
        dsimp [G_rest]
        rw [hL y]
      have heq_re : f =ᶠ[nhds x] Complex.reCLM ∘ (G_rest ∘ L) := by
        filter_upwards [heq_c] with y hy
        change f y = Complex.re ((G_rest ∘ L) y)
        have h_re : Complex.re (((f y : ℝ) : ℂ)) = Complex.re ((G_rest ∘ L) y) := by rw [hy]
        rwa [Complex.ofReal_re] at h_re
      have hf_deriv : HasFDerivAt f (Complex.reCLM.comp g') x :=
        (HasFDerivAt.comp x Complex.reCLM.hasFDerivAt hcomp).congr_of_eventuallyEq heq_re
      have h_ofReal_deriv :
          HasFDerivAt (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.comp (Complex.reCLM.comp g')) x :=
        HasFDerivAt.comp x Complex.ofRealCLM.hasFDerivAt hf_deriv
      have h_unique : Complex.ofRealCLM.comp (Complex.reCLM.comp g') = g' :=
        h_ofReal_deriv.unique (hcomp.congr_of_eventuallyEq heq_c)
      have heval := congr_arg (· (Pi.single j (1 : ℝ))) h_unique
      dsimp [ContinuousLinearMap.comp_apply] at heval
      rw [hf_deriv.fderiv]
      dsimp [ContinuousLinearMap.comp_apply]
      rw [heval]
      dsimp [g', G_rest, additiveWordJet]
      rw [hL x, hL (Pi.single j 1)]

/-- Finite-degree charge truncation of the lateral fiber transform: truncating the
convergent state power series of `L.transform` at degree `K ≥ 1` on `‖P * U‖ < L.stateRadius`
leaves a remainder bounded by `(L.stateRadius / 4) * (‖U‖ / L.stateRadius) ^ (K + 1) * ‖P‖ ^ (K + 1)`.
Source: `06-additive.tex:1065–1078`. -/
theorem lateralTransform_truncatedCharge_bound {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {P U : ℂ} (hPU : ‖P * U‖ < L.stateRadius) {K : ℕ} (hK : 1 ≤ K) :
    ‖L.transform upper q R x (P * U) -
        ∑ m ∈ Finset.range (K + 1), L.coefficient upper q R x m * (P * U) ^ m‖ ≤
      (L.stateRadius / 4) * (‖U‖ / L.stateRadius) ^ (K + 1) * ‖P‖ ^ (K + 1) := by
  have hsR : 0 < L.stateRadius := L.stateRadius_positive
  let f : ℕ → ℂ := fun m => L.coefficient upper q R x m * (P * U) ^ m
  have hseries : HasSum f (L.transform upper q R x (P * U)) :=
    L.converges upper q R x (P * U) hq hR hx hPU
  have htail : HasSum (fun m => f (m + (K + 1)))
      (L.transform upper q R x (P * U) - ∑ m ∈ Finset.range (K + 1), f m) :=
    (hasSum_nat_add_iff' (K + 1)).mpr hseries
  set ratio : ℝ := ‖P * U‖ / L.stateRadius
  have hratio0 : 0 ≤ ratio := div_nonneg (norm_nonneg _) hsR.le
  have hratio1 : ratio ≤ 1 := (div_le_one hsR).mpr hPU.le
  have hmaj_shift : Summable (fun m => L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, K + 1 = d + 2 := ⟨K - 1, by omega⟩
    rw [hd]
    have h1 := (summable_nat_add_iff d).mpr L.majorant_summable
    simpa only [Nat.add_assoc, Nat.add_comm d 2] using h1
  have hmaj_shift_le :
      (∑' m, L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) ≤ L.stateRadius / 4 := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, K + 1 = d + 2 := ⟨K - 1, by omega⟩
    let g : ℕ → ℝ := fun n => L.majorant (n + 2) * L.stateRadius ^ (n + 2)
    have hg0 : ∀ n, 0 ≤ g n := fun n =>
      mul_nonneg (L.majorant_nonnegative _) (pow_nonneg hsR.le _)
    have hshift_eq : (fun m => L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) =
        fun m => g (m + d) := by
      funext m; dsimp [g]; rw [hd]; ring_nf
    rw [hshift_eq]
    have htail_g : HasSum (fun m => g (m + d)) ((∑' n, g n) - ∑ i ∈ Finset.range d, g i) :=
      (hasSum_nat_add_iff' d).mpr L.majorant_summable.hasSum
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range d, g i :=
      Finset.sum_nonneg fun i _ => hg0 i
    have hle : (∑' m, g (m + d)) ≤ ∑' n, g n := by
      rw [htail_g.tsum_eq]
      linarith
    exact hle.trans L.majorant_small
  have hterm : ∀ m, ‖f (m + (K + 1))‖ ≤
      (L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) * ratio ^ (K + 1) := by
    intro m
    have hm2 : 2 ≤ m + (K + 1) := by omega
    have hpow_eq : ‖P * U‖ ^ (m + (K + 1)) =
        L.stateRadius ^ (m + (K + 1)) * ratio ^ (m + (K + 1)) := by
      rw [← mul_pow, mul_div_cancel₀ _ hsR.ne']
    have hratio_pow : ratio ^ (m + (K + 1)) ≤ ratio ^ (K + 1) :=
      pow_le_pow_of_le_one hratio0 hratio1 (Nat.le_add_left (K + 1) m)
    calc ‖f (m + (K + 1))‖
        = ‖L.coefficient upper q R x (m + (K + 1))‖ * ‖P * U‖ ^ (m + (K + 1)) := by
            dsimp [f]; rw [norm_mul, norm_pow]
      _ ≤ L.majorant (m + (K + 1)) * ‖P * U‖ ^ (m + (K + 1)) :=
            mul_le_mul_of_nonneg_right (L.majorizes upper q R x _ hq hR hx hm2)
              (pow_nonneg (norm_nonneg _) _)
      _ = (L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) *
            ratio ^ (m + (K + 1)) := by rw [hpow_eq]; ring
      _ ≤ (L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) * ratio ^ (K + 1) :=
            mul_le_mul_of_nonneg_left hratio_pow
              (mul_nonneg (L.majorant_nonnegative _) (pow_nonneg hsR.le _))
  have hbound_sum : Summable (fun m =>
      (L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) * ratio ^ (K + 1)) :=
    hmaj_shift.mul_right _
  have hnorm_sum : Summable (fun m => ‖f (m + (K + 1))‖) :=
    hbound_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hratio_rewrite : ratio ^ (K + 1) = (‖U‖ / L.stateRadius) ^ (K + 1) * ‖P‖ ^ (K + 1) := by
    have hdiv : ratio = (‖U‖ / L.stateRadius) * ‖P‖ := by
      dsimp [ratio]; rw [norm_mul]; ring
    rw [hdiv, mul_pow]
  calc ‖L.transform upper q R x (P * U) - ∑ m ∈ Finset.range (K + 1), f m‖
      = ‖∑' m, f (m + (K + 1))‖ := by rw [← htail.tsum_eq]
    _ ≤ ∑' m, ‖f (m + (K + 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m, (L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) * ratio ^ (K + 1) :=
          hnorm_sum.tsum_le_tsum hterm hbound_sum
    _ = (∑' m, L.majorant (m + (K + 1)) * L.stateRadius ^ (m + (K + 1))) * ratio ^ (K + 1) :=
          tsum_mul_right
    _ ≤ (L.stateRadius / 4) * ratio ^ (K + 1) :=
          mul_le_mul_of_nonneg_right hmaj_shift_le (pow_nonneg hratio0 _)
    _ = (L.stateRadius / 4) * (‖U‖ / L.stateRadius) ^ (K + 1) * ‖P‖ ^ (K + 1) := by
          rw [hratio_rewrite, mul_assoc]

lemma space_eq_sum_single {a : ℕ} (u : Space a) :
    u = ∑ i : Fin a, u i • Pi.single i (1 : ℝ) := by
  funext j
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

/-- Canonical ℂ-linear extension of a continuous ℝ-linear functional on `Space a`. -/
def extendScalarCLM {a : ℕ} (f : Space a →L[ℝ] ℝ) : ComplexSpace a →L[ℂ] ℂ :=
  ∑ i : Fin a, (f (Pi.single i (1 : ℝ)) : ℂ) • ContinuousLinearMap.proj i

lemma extendScalarCLM_complexify {a : ℕ} (f : Space a →L[ℝ] ℝ) (u : Space a) :
    extendScalarCLM f (complexify u) = ((f u : ℝ) : ℂ) := by
  conv_rhs => rw [space_eq_sum_single u, map_sum]
  simp only [extendScalarCLM, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, complexify, smul_eq_mul, map_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_comm]

/-- Canonical ℂ-linear extension of a continuous ℝ-linear map `Space a →L[ℝ] Space m`. -/
def extendSpaceCLM {a m : ℕ} (F : Space a →L[ℝ] Space m) :
    ComplexSpace a →L[ℂ] ComplexSpace m :=
  ContinuousLinearMap.pi fun k => extendScalarCLM ((ContinuousLinearMap.proj k).comp F)

lemma extendSpaceCLM_complexify {a m : ℕ} (F : Space a →L[ℝ] Space m) (u : Space a) :
    extendSpaceCLM F (complexify u) = complexify (F u) := by
  funext k
  simp [extendSpaceCLM, extendScalarCLM_complexify, complexify]

/-- Continuous ℂ-linear extension of the bounded slots `(δ, χ, v, η)` of a damped
certificate layout `C.layout`. -/
def additiveAComplexBoundedCLM {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) : ComplexSpace a →L[ℂ] AdditiveABoundedPoint S :=
  let L0 := C.layout.toContinuousLinearMap
  let tail1 := (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp L0)
  let δL := (ContinuousLinearMap.fst ℝ ℝ _).comp tail1
  let tail2 := (ContinuousLinearMap.snd ℝ ℝ _).comp tail1
  let χL := (ContinuousLinearMap.fst ℝ (Space S.slow.count) _).comp tail2
  let tail3 := (ContinuousLinearMap.snd ℝ (Space S.slow.count) _).comp tail2
  let vL := (ContinuousLinearMap.fst ℝ ℝ _).comp tail3
  let ηL := (ContinuousLinearMap.snd ℝ ℝ _).comp tail3
  (extendScalarCLM δL).prod
    ((extendSpaceCLM χL).prod ((extendScalarCLM vL).prod (extendSpaceCLM ηL)))

lemma additiveAComplexBoundedCLM_complexify {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveASpec} (C : AdditiveACertificate K S) (u : Space a) :
    additiveAComplexBoundedCLM C (complexify u) =
      (((C.layout u).2.2.1 : ℂ), complexify (C.layout u).2.2.2.1,
        ((C.layout u).2.2.2.2.1 : ℂ), complexify (C.layout u).2.2.2.2.2) := by
  simp only [additiveAComplexBoundedCLM, ContinuousLinearMap.prod_apply,
    extendScalarCLM_complexify, extendSpaceCLM_complexify]
  rfl

/-- Complex bounded room of a damped certificate: bounded box of radii `(r, ρ)` together
with imaginary-part bound `κ` on the logarithmic correction slot.
Source: `06-additive.tex:129–170`. -/
def additiveAChargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (κ r ρ : ℝ) : Set (ComplexSpace a) :=
  {w | additiveAComplexBoundedCLM C w ∈ additiveABoundedBox S r ρ ∧
    |(additiveAComplexBoundedCLM C w).1.im| < κ}

/-- The continued damped passage read on complex ambient points through `C.layout`. -/
def additiveAChargeBase {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} {P : AdditiveACommonPrimitives A} {c θ : ℝ}
    (Φ : AdditiveAComplexPassage P c θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (q Q : ℂ) (w : ComplexSpace a) : ℂ :=
  Φ.output q Q (additiveAComplexBoundedCLM C w)

lemma norm_complexify_le {n : ℕ} (x : Space n) : ‖complexify x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro j
  simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j

/-- The real domain of a kernel with an `AdditiveACertificate` is open. -/
theorem isOpen_additiveAKernelDomain {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) : IsOpen K.domain := by
  have heq : K.domain = {x : Space a |
      C.threshold < (C.layout x).1 ∧ 4 * (C.layout x).1 < (C.layout x).2.1 ∧
      |(C.layout x).2.2.1| < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
      |(C.layout x).2.2.2.2.1| < C.amplitude ∧
      ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack} := by
    ext x; exact C.admitted x
  rw [heq]
  have hL : Continuous C.layout := C.layout.continuous
  have hq : Continuous (fun x : Space a => (C.layout x).1) := continuous_fst.comp hL
  have hQ : Continuous (fun x : Space a => (C.layout x).2.1) :=
    continuous_fst.comp (continuous_snd.comp hL)
  have hδ : Continuous (fun x : Space a => |(C.layout x).2.2.1|) :=
    continuous_abs.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hL)))
  have hχ : Continuous (fun x : Space a => ‖(C.layout x).2.2.2.1‖) :=
    continuous_norm.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hL))))
  have hv : Continuous (fun x : Space a => |(C.layout x).2.2.2.2.1|) :=
    continuous_abs.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp hL)))))
  have hη : Continuous (fun x : Space a => ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖) :=
    continuous_norm.comp ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp hL))))).sub continuous_const)
  exact (isOpen_lt continuous_const hq).inter
    ((isOpen_lt (continuous_const.mul hq) hQ).inter
      ((isOpen_lt hδ continuous_const).inter
        ((isOpen_lt hχ continuous_const).inter
          ((isOpen_lt hv continuous_const).inter (isOpen_lt hη continuous_const)))))

/-- Continuous ℝ-linear embedding sending `x : Space a` to its complexified clocks and
clock-free ambient point. -/
def additiveARealEmbeddingCLM {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) : Space a →L[ℝ] ℂ × ℂ × ComplexSpace a :=
  let L0 := C.layout.toContinuousLinearMap
  let qL : Space a →L[ℝ] ℂ := Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ _).comp L0)
  let QL : Space a →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp L0))
  let tail := (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp L0)
  let wc : Space a →L[ℝ] Space a :=
    C.layout.symm.toContinuousLinearMap.comp
      ((0 : Space a →L[ℝ] ℝ).prod ((0 : Space a →L[ℝ] ℝ).prod tail))
  let cpx : Space a →L[ℝ] ComplexSpace a :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  qL.prod (QL.prod (cpx.comp wc))

lemma additiveARealEmbeddingCLM_apply {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (x : Space a) :
    additiveARealEmbeddingCLM C x =
      ((((PrimitiveCertificate.additiveA S C).clock 0 x : ℝ) : ℂ),
        (((PrimitiveCertificate.additiveA S C).clock 1 x : ℝ) : ℂ),
        complexify ((PrimitiveCertificate.additiveA S C).withoutClocks x)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [additiveARealEmbeddingCLM, PrimitiveCertificate.clock]
  · simp [additiveARealEmbeddingCLM, PrimitiveCertificate.clock]
  · funext i
    simp [additiveARealEmbeddingCLM, PrimitiveCertificate.withoutClocks, complexify]

/-- Openness, real-point membership, closed-box membership and ball margin of
`additiveAChargeRoom` at fraction `3/2` inside fraction `7/4`.
Source: `06-additive.tex:129–170,1173–1208`. -/
theorem additiveAChargeRoom_facts {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c') {κ : ℝ} (hκ : 0 < κ)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S)
    (hamp : C.amplitude ≤ c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt)
    (hpar : C.parameterSlack ≤ c' * P.parameterRadius) :
    let m := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt
    IsOpen (additiveAChargeRoom C (κ / 2) (3 / 2 * (c' * m)) (3 / 2 * (c' * P.parameterRadius))) ∧
      (∀ x ∈ K.domain, complexify ((PrimitiveCertificate.additiveA S C).withoutClocks x) ∈
        additiveAChargeRoom C (κ / 2) (3 / 2 * (c' * m)) (3 / 2 * (c' * P.parameterRadius))) ∧
      (∀ y ∈ additiveABoundedClosure C, complexify y ∈
        additiveAChargeRoom C (κ / 2) (3 / 2 * (c' * m)) (3 / 2 * (c' * P.parameterRadius))) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ additiveAChargeRoom C (κ / 2) (3 / 2 * (c' * m))
          (3 / 2 * (c' * P.parameterRadius)),
        Metric.ball w ρ ⊆ additiveAChargeRoom C (3 / 4 * κ) (7 / 4 * (c' * m))
          (7 / 4 * (c' * P.parameterRadius)) := by
  intro m
  have hm_pos : 0 < m :=
    lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive) L.geometry.tilt_positive
  have hcm : 0 < c' * m := mul_pos hc' hm_pos
  have hcpar : 0 < c' * P.parameterRadius := mul_pos hc' P.parameterRadius_positive
  have hamp_m : C.amplitude ≤ c' * m := hamp
  set B := additiveAComplexBoundedCLM C
  have hBcont : Continuous B := B.continuous
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Continuous (fun w => ‖(B w).1‖) := continuous_norm.comp (continuous_fst.comp hBcont)
    have h2 : Continuous (fun w => ‖(B w).2.1‖) :=
      continuous_norm.comp (continuous_fst.comp (continuous_snd.comp hBcont))
    have h3 : Continuous (fun w => ‖(B w).2.2.1‖) :=
      continuous_norm.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hBcont)))
    have h4 : Continuous (fun w => ‖(B w).2.2.2 - complexify S.parameterCenter‖) :=
      continuous_norm.comp
        ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hBcont))).sub
          continuous_const)
    have h5 : Continuous (fun w => |(B w).1.im|) :=
      continuous_abs.comp (Complex.continuous_im.comp (continuous_fst.comp hBcont))
    exact ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h2 continuous_const).inter
        ((isOpen_lt h3 continuous_const).inter (isOpen_lt h4 continuous_const)))).inter
      (isOpen_lt h5 continuous_const)
  · intro x hx
    obtain ⟨_, _, hδ0, hχ0, hv0, hη0⟩ := (C.admitted x).1 hx
    have hδ : |(C.layout x).2.2.1| < C.amplitude := hδ0
    have hχ : ‖(C.layout x).2.2.2.1‖ < C.amplitude := hχ0
    have hv : |(C.layout x).2.2.2.2.1| < C.amplitude := hv0
    have hη : ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hη0
    let u := (PrimitiveCertificate.additiveA S C).withoutClocks x
    have hu_lay : C.layout u = (0, 0, (C.layout x).2.2.1, (C.layout x).2.2.2.1,
        (C.layout x).2.2.2.2.1, (C.layout x).2.2.2.2.2) := by
      dsimp [u, PrimitiveCertificate.withoutClocks]
      exact C.layout.apply_symm_apply _
    have hBu : B (complexify u) =
        (((C.layout x).2.2.1 : ℂ), complexify (C.layout x).2.2.2.1,
          ((C.layout x).2.2.2.2.1 : ℂ), complexify (C.layout x).2.2.2.2.2) := by
      dsimp [B]
      rw [additiveAComplexBoundedCLM_complexify, hu_lay]
    change B (complexify u) ∈ additiveABoundedBox S (3 / 2 * (c' * m))
        (3 / 2 * (c' * P.parameterRadius)) ∧ |(B (complexify u)).1.im| < κ / 2
    rw [hBu]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · exact lt_of_le_of_lt (norm_complexify_le _) (by linarith)
    · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · have hsub : complexify (C.layout x).2.2.2.2.2 - complexify S.parameterCenter =
          complexify ((C.layout x).2.2.2.2.2 - S.parameterCenter) := by
        funext j; simp [complexify]
      rw [hsub]
      exact lt_of_le_of_lt (norm_complexify_le _) (by linarith)
    · rw [Complex.ofReal_im, abs_zero]; positivity
  · intro y hy
    obtain ⟨_, _, hδ0, hχ0, hv0, hη0⟩ := hy
    have hδ : |(C.layout y).2.2.1| ≤ C.amplitude := hδ0
    have hχ : ‖(C.layout y).2.2.2.1‖ ≤ C.amplitude := hχ0
    have hv : |(C.layout y).2.2.2.2.1| ≤ C.amplitude := hv0
    have hη : ‖(C.layout y).2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack := hη0
    have hBy := additiveAComplexBoundedCLM_complexify C y
    change B (complexify y) ∈ additiveABoundedBox S (3 / 2 * (c' * m))
        (3 / 2 * (c' * P.parameterRadius)) ∧ |(B (complexify y)).1.im| < κ / 2
    rw [hBy]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · exact lt_of_le_of_lt (norm_complexify_le _) (by linarith)
    · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · have hsub : complexify (C.layout y).2.2.2.2.2 - complexify S.parameterCenter =
          complexify ((C.layout y).2.2.2.2.2 - S.parameterCenter) := by
        funext j; simp [complexify]
      rw [hsub]
      exact lt_of_le_of_lt (norm_complexify_le _) (by linarith)
    · rw [Complex.ofReal_im, abs_zero]; positivity
  · let δm : ℝ := min (κ / 4) (min (c' * m / 4) (c' * P.parameterRadius / 4))
    have hδm : 0 < δm := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hB1 : 0 < ‖B‖ + 1 := by positivity
    let ρ : ℝ := δm / (‖B‖ + 1)
    have hρ : 0 < ρ := div_pos hδm hB1
    refine ⟨ρ, hρ, fun w hw w' hw' => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw'
    have hdiff_norm : ‖B w' - B w‖ < δm := by
      have h1 : ‖B (w' - w)‖ ≤ ‖B‖ * ‖w' - w‖ := B.le_opNorm (w' - w)
      have h2 : ‖B‖ * ‖w' - w‖ ≤ (‖B‖ + 1) * ‖w' - w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h3 : (‖B‖ + 1) * ‖w' - w‖ < (‖B‖ + 1) * ρ := mul_lt_mul_of_pos_left hw' hB1
      have h4 : (‖B‖ + 1) * ρ = δm := by dsimp [ρ]; field_simp [hB1.ne']
      rw [← map_sub] at *
      linarith
    have hd1 : ‖(B w' - B w).1‖ < δm := lt_of_le_of_lt (norm_fst_le _) hdiff_norm
    have hd2 : ‖(B w' - B w).2.1‖ < δm :=
      lt_of_le_of_lt ((norm_fst_le _).trans (norm_snd_le _)) hdiff_norm
    have hd3 : ‖(B w' - B w).2.2.1‖ < δm :=
      lt_of_le_of_lt ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le _))) hdiff_norm
    have hd4 : ‖(B w' - B w).2.2.2‖ < δm :=
      lt_of_le_of_lt ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))) hdiff_norm
    have hδm1 : δm ≤ κ / 4 := min_le_left _ _
    have hδm2 : δm ≤ c' * m / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδm3 : δm ≤ c' * P.parameterRadius / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hbim⟩ := hw
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have := norm_le_norm_add_norm_sub' (B w').1 (B w).1
      have hfst : (B w' - B w).1 = (B w').1 - (B w).1 := rfl
      rw [hfst] at hd1; linarith
    · have := norm_le_norm_add_norm_sub' (B w').2.1 (B w).2.1
      have hf : (B w' - B w).2.1 = (B w').2.1 - (B w).2.1 := rfl
      rw [hf] at hd2; linarith
    · have := norm_le_norm_add_norm_sub' (B w').2.2.1 (B w).2.2.1
      have hf : (B w' - B w).2.2.1 = (B w').2.2.1 - (B w).2.2.1 := rfl
      rw [hf] at hd3; linarith
    · have htri := norm_add_le ((B w).2.2.2 - complexify S.parameterCenter)
        ((B w').2.2.2 - (B w).2.2.2)
      have hsum : ((B w).2.2.2 - complexify S.parameterCenter) + ((B w').2.2.2 - (B w).2.2.2) =
          (B w').2.2.2 - complexify S.parameterCenter := by abel
      rw [hsum] at htri
      have hf : (B w' - B w).2.2.2 = (B w').2.2.2 - (B w).2.2.2 := rfl
      rw [hf] at hd4; linarith
    · have him_le : |(B w').1.im - (B w).1.im| ≤ ‖(B w').1 - (B w).1‖ := by
        rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
      have htri : |(B w').1.im| ≤ |(B w).1.im| + |(B w').1.im - (B w).1.im| := by
        simpa using abs_add_le (B w).1.im ((B w').1.im - (B w).1.im)
      have hf : (B w' - B w).1 = (B w').1 - (B w).1 := rfl
      rw [hf] at hd1; linarith

/-- Choice of clock rooms `(θ₁, s₁, α₁)` inside `(θ₀, s₀, α₀)` and `(θ, s, α)` with unit
margins, log-slope dominance beyond `T₀`, monotonicity of `additiveAClockRoom`, and uniform
ball margin inside `additiveWideClockRoom θ₀ s₀ α₀`.
Source: `06-additive.tex:129–163`. -/
theorem additiveA_chargeRoom_choice {θ₀ s₀ α₀ θ s α : ℝ} (hθ₀ : 1 ≤ θ₀)
    (hs₀ : 0 ≤ s₀) (hα₀ : 0 < α₀) (hα : 0 < α) :
    ∃ θ₁ s₁ α₁ T₀ r_clock : ℝ,
      θ₀ + 2 ≤ θ₁ ∧ θ + 1 ≤ θ₁ ∧ s₀ + 1 ≤ s₁ ∧ s + 1 ≤ s₁ ∧ 1 ≤ s₁ ∧
      0 < α₁ ∧ 2 * α₁ ≤ α₀ ∧ 2 * α₁ ≤ α ∧ 1 ≤ α₁ * θ₁ ∧ 0 ≤ T₀ ∧ 0 < r_clock ∧
      (∀ Q : ℝ, T₀ < Q → s₁ * Real.log Q < 3 * Q / 4) ∧
      (∀ upper : Bool, additiveAClockRoom θ₁ s₁ α₁ upper ⊆ additiveAClockRoom θ₀ s₀ α₀ upper) ∧
      (∀ upper : Bool, ∀ p ∈ additiveAClockRoom θ₁ s₁ α₁ upper,
        Metric.ball p r_clock ⊆ additiveWideClockRoom θ₀ s₀ α₀ upper) := by
  obtain ⟨α₁, hα₁_eq⟩ : ∃ x : ℝ, x = min α₀ α / 2 := ⟨_, rfl⟩
  have hα₁ : 0 < α₁ := by rw [hα₁_eq]; exact half_pos (lt_min hα₀ hα)
  have h2α₁₀ : 2 * α₁ ≤ α₀ := by rw [hα₁_eq]; linarith [min_le_left α₀ α]
  have h2α₁ : 2 * α₁ ≤ α := by rw [hα₁_eq]; linarith [min_le_right α₀ α]
  clear hα₁_eq
  obtain ⟨s₁, hs₁_eq⟩ : ∃ x : ℝ, x = max (max s₀ s) 0 + 1 := ⟨_, rfl⟩
  have hs₁₀ : s₀ + 1 ≤ s₁ := by
    rw [hs₁_eq]; linarith [le_max_left s₀ s, le_max_left (max s₀ s) 0]
  have hs₁s : s + 1 ≤ s₁ := by
    rw [hs₁_eq]; linarith [le_max_right s₀ s, le_max_left (max s₀ s) 0]
  have hs₁1 : 1 ≤ s₁ := by rw [hs₁_eq]; linarith [le_max_right (max s₀ s) 0]
  clear hs₁_eq
  obtain ⟨θ₁, hθ₁_eq⟩ :
      ∃ x : ℝ, x = max (max (θ₀ + 2) (θ + 1)) (max (max s₀ (Real.exp 1)) (1 / α₁)) := ⟨_, rfl⟩
  have hθ₁₀ : θ₀ + 2 ≤ θ₁ := by
    rw [hθ₁_eq]; exact (le_max_left (θ₀ + 2) (θ + 1)).trans (le_max_left _ _)
  have hθ₁θ : θ + 1 ≤ θ₁ := by
    rw [hθ₁_eq]; exact (le_max_right (θ₀ + 2) (θ + 1)).trans (le_max_left _ _)
  have hθ₁s₀ : s₀ ≤ θ₁ := by
    rw [hθ₁_eq]
    exact ((le_max_left s₀ (Real.exp 1)).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hθ₁e : Real.exp 1 ≤ θ₁ := by
    rw [hθ₁_eq]
    exact ((le_max_right s₀ (Real.exp 1)).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hθ₁α : 1 / α₁ ≤ θ₁ := by
    rw [hθ₁_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  clear hθ₁_eq
  have hαθ : 1 ≤ α₁ * θ₁ := by
    have := mul_le_mul_of_nonneg_left hθ₁α hα₁.le
    rwa [mul_one_div_cancel hα₁.ne'] at this
  obtain ⟨T₀, hT₀_eq⟩ : ∃ x : ℝ, x = max 4 ((4 * s₁ + 4) ^ 2) := ⟨_, rfl⟩
  have hT₀ : 0 ≤ T₀ := by rw [hT₀_eq]; exact le_trans (by norm_num) (le_max_left _ _)
  have hT₀4 : 4 ≤ T₀ := by rw [hT₀_eq]; exact le_max_left _ _
  have hT₀sq : (4 * s₁ + 4) ^ 2 ≤ T₀ := by rw [hT₀_eq]; exact le_max_right _ _
  clear hT₀_eq
  obtain ⟨r_clock, hr_eq⟩ : ∃ x : ℝ, x = min (1 / 8) (α₁ / 4) := ⟨_, rfl⟩
  have hr_clock : 0 < r_clock := by rw [hr_eq]; exact lt_min (by norm_num) (by positivity)
  have hr8 : r_clock ≤ 1 / 8 := by rw [hr_eq]; exact min_le_left _ _
  have hrα : r_clock ≤ α₁ / 4 := by rw [hr_eq]; exact min_le_right _ _
  clear hr_eq
  refine ⟨θ₁, s₁, α₁, T₀, r_clock, hθ₁₀, hθ₁θ, hs₁₀, hs₁s, hs₁1, hα₁, h2α₁₀, h2α₁, hαθ,
    hT₀, hr_clock, ?_, ?_, ?_⟩
  · intro Q hQ
    have hQ4 : 4 < Q := lt_of_le_of_lt hT₀4 hQ
    have hQ0 : 0 < Q := by linarith
    have hQsq : (4 * s₁ + 4) ^ 2 < Q := lt_of_le_of_lt hT₀sq hQ
    let y : ℝ := Real.sqrt Q
    have hy0 : 0 < y := Real.sqrt_pos.mpr hQ0
    have hysq : y ^ 2 = Q := Real.sq_sqrt hQ0.le
    have hy_gt : 4 * s₁ + 4 < y := by
      by_contra hle
      have hsq : y ^ 2 ≤ (4 * s₁ + 4) ^ 2 := sq_le_sq' (by linarith) (le_of_not_gt hle)
      linarith
    have hlogQ : Real.log Q ≤ 2 * y := by
      rw [← hysq, Real.log_pow, Nat.cast_two]
      linarith [Real.log_le_sub_one_of_pos hy0]
    have h1 : s₁ * Real.log Q ≤ 2 * s₁ * y := by
      have := mul_le_mul_of_nonneg_left hlogQ (by linarith : 0 ≤ s₁)
      linarith
    have h3y : 8 * s₁ < 3 * y := by linarith
    have hmul_y : (8 * s₁) * y < (3 * y) * y := mul_lt_mul_of_pos_right h3y hy0
    have hyy : (3 * y) * y = 3 * Q := by rw [mul_assoc, ← sq, hysq]
    have h8y : (8 * s₁) * y = 4 * (2 * s₁ * y) := by ring
    linarith
  · intro upper p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    have hqre : 0 < p.1.re := by linarith
    have hqn : 1 < ‖p.1‖ := lt_of_lt_of_le (by linarith) ((le_of_lt h1).trans (Complex.re_le_norm p.1))
    have hQn1 : 1 < ‖p.2‖ := by linarith
    have hlog0 : 0 ≤ Real.log ‖p.2‖ := Real.log_nonneg hQn1.le
    have hQre : 0 < p.2.re := by
      have : 0 ≤ s₁ * Real.log ‖p.2‖ := mul_nonneg (by linarith) hlog0
      rw [Complex.sub_re] at h3; linarith
    have hα_le : α₁ ≤ α₀ := by linarith
    refine ⟨by linarith, h2, ?_, ?_, ?_⟩
    · calc s₀ * Real.log ‖p.2‖ ≤ s₁ * Real.log ‖p.2‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hlog0
        _ < (p.2 - p.1).re := h3
    · have := mul_le_mul_of_nonneg_right hα_le hqre.le
      linarith
    · have := mul_le_mul_of_nonneg_right hα_le hQre.le
      linarith
  · intro upper p hp p' hp'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    rw [Metric.mem_ball, dist_eq_norm] at hp'
    have hdq : ‖p'.1 - p.1‖ < r_clock := lt_of_le_of_lt (norm_fst_le (p' - p)) hp'
    have hdQ : ‖p'.2 - p.2‖ < r_clock := lt_of_le_of_lt (norm_snd_le (p' - p)) hp'
    have hq_re_diff : |p'.1.re - p.1.re| ≤ ‖p'.1 - p.1‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have hQ_re_diff : |p'.2.re - p.2.re| ≤ ‖p'.2 - p.2‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have hq_im_diff : |p'.1.im - p.1.im| ≤ ‖p'.1 - p.1‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have hQ_im_diff : |p'.2.im - p.2.im| ≤ ‖p'.2 - p.2‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have hqre_low : p.1.re - 1 / 8 < p'.1.re := by
      have := (abs_le.mp hq_re_diff).1; linarith
    have hqre_up : p'.1.re < p.1.re + 1 / 8 := by
      have := (abs_le.mp hq_re_diff).2; linarith
    have hQre_low : p.2.re - 1 / 8 < p'.2.re := by
      have := (abs_le.mp hQ_re_diff).1; linarith
    have hqim_low : p.1.im - α₁ / 4 < p'.1.im := by
      have := (abs_le.mp hq_im_diff).1; linarith
    have hqim_up : p'.1.im < p.1.im + α₁ / 4 := by
      have := (abs_le.mp hq_im_diff).2; linarith
    have hQim_low : p.2.im - α₁ / 4 < p'.2.im := by
      have := (abs_le.mp hQ_im_diff).1; linarith
    have hQim_up : p'.2.im < p.2.im + α₁ / 4 := by
      have := (abs_le.mp hQ_im_diff).2; linarith
    have hqre3 : 3 < p.1.re := by linarith
    have hqn_θ : θ₁ < ‖p.1‖ := lt_of_lt_of_le h1 (Complex.re_le_norm p.1)
    have hQn12 : 12 < ‖p.2‖ := by linarith
    have hq'n : ‖p'.1‖ ≤ ‖p.1‖ + 1 / 8 := by
      have := norm_le_norm_add_norm_sub' p'.1 p.1; linarith
    have hQ'n_low : ‖p.2‖ - 1 / 8 ≤ ‖p'.2‖ := by
      have := norm_sub_norm_le p.2 p'.2
      rw [norm_sub_rev] at this; linarith
    have hQ'n_up : ‖p'.2‖ ≤ ‖p.2‖ + 1 / 8 := by
      have := norm_le_norm_add_norm_sub' p'.2 p.2; linarith
    have hQ'n_pos : 0 < ‖p'.2‖ := by linarith
    have hlogQ_gt1 : 1 < Real.log ‖p.2‖ := by
      have he_lt : Real.exp 1 < ‖p.2‖ := by linarith [Real.exp_pos 1]
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he_lt
    have hQre3 : 3 < p.2.re := by
      have : 0 ≤ s₁ * Real.log ‖p.2‖ := mul_nonneg (by linarith) (by linarith)
      rw [Complex.sub_re] at h3; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have hs₀_log_diff : s₀ * Real.log ‖p'.2‖ ≤ s₀ * Real.log ‖p.2‖ + 1 / 32 := by
        have hQn_pos : 0 < ‖p.2‖ := by linarith
        have hratio_pos : 0 < ‖p'.2‖ / ‖p.2‖ := div_pos hQ'n_pos hQn_pos
        have hlog_sub : Real.log ‖p'.2‖ - Real.log ‖p.2‖ ≤ (1 / 8) / ‖p.2‖ := by
          rw [← Real.log_div hQ'n_pos.ne' hQn_pos.ne']
          have hle := Real.log_le_sub_one_of_pos hratio_pos
          have hdiv : ‖p'.2‖ / ‖p.2‖ - 1 ≤ (1 / 8) / ‖p.2‖ := by
            rw [div_sub_one hQn_pos.ne']
            exact div_le_div_of_nonneg_right (by linarith) hQn_pos.le
          linarith
        have hs₀_le_Q : s₀ ≤ ‖p.2‖ / 4 := by linarith
        have hs₀Q : s₀ * ((1 / 8) / ‖p.2‖) ≤ 1 / 32 := by
          calc s₀ * ((1 / 8) / ‖p.2‖)
              ≤ (‖p.2‖ / 4) * ((1 / 8) / ‖p.2‖) :=
                mul_le_mul_of_nonneg_right hs₀_le_Q (by positivity)
            _ = 1 / 32 := by field_simp [hQn_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hlog_sub hs₀
        linarith
      have hs₀_to_s₁ : s₀ * Real.log ‖p.2‖ + 1 ≤ s₁ * Real.log ‖p.2‖ := by
        calc s₀ * Real.log ‖p.2‖ + 1
            ≤ s₀ * Real.log ‖p.2‖ + 1 * Real.log ‖p.2‖ := by linarith
          _ = (s₀ + 1) * Real.log ‖p.2‖ := by ring
          _ ≤ s₁ * Real.log ‖p.2‖ := mul_le_mul_of_nonneg_right hs₁₀ (by linarith)
      rw [Complex.sub_re] at h3 ⊢
      linarith
    · have hq're_pos : 0 < p'.1.re := by linarith
      have hα_step : 2 * α₁ * p'.1.re ≤ α₀ * p'.1.re :=
        mul_le_mul_of_nonneg_right h2α₁₀ hq're_pos.le
      have h2q : p.1.re + 1 / 4 < 2 * p'.1.re := by linarith
      have hα_margin : α₁ * p.1.re + α₁ / 4 < 2 * α₁ * p'.1.re := by
        have := mul_lt_mul_of_pos_left h2q hα₁
        linarith
      cases upper with
      | true =>
        simp only [ite_true] at h4 ⊢
        linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h4 ⊢
        linarith
    · have hQ're_pos : 0 < p'.2.re := by linarith
      have hα_step : 2 * α₁ * p'.2.re ≤ α₀ * p'.2.re :=
        mul_le_mul_of_nonneg_right h2α₁₀ hQ're_pos.le
      have h2Q : p.2.re + 1 / 4 < 2 * p'.2.re := by linarith
      have hα_margin : α₁ * p.2.re + α₁ / 4 < 2 * α₁ * p'.2.re := by
        have := mul_lt_mul_of_pos_left h2Q hα₁
        linarith
      cases upper with
      | true =>
        simp only [ite_true] at h5 ⊢
        linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h5 ⊢
        linarith

/-- Clocks in a wide clock room inside the record's rooms and complex ambient points of the
charge room of fraction `7/4` map into the domain of the continued passage.
Source: `06-additive.tex:129–170`. -/
theorem additiveAComplexBounded_mem_passageDomain {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    {P : AdditiveACommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Φ : AdditiveAComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) {θ₀ s₀ α₀ : ℝ}
    (hθ₀ : Φ.threshold ≤ θ₀) (hs₀ : Φ.slope ≤ s₀) (hα₀ : α₀ ≤ Φ.angle) (upper : Bool)
    {p : ℂ × ℂ × ComplexSpace a}
    (hp : (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
      p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius))) :
    (p.1, p.2.1, additiveAComplexBoundedCLM C p.2.2) ∈
      additiveAPassageDomain S Φ.threshold Φ.slope Φ.angle Φ.deviation
        (2 * c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt)
        (2 * c' * P.parameterRadius) := by
  obtain ⟨hcl, ⟨hbox, him⟩⟩ := hp
  let m := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt
  have hm_pos : 0 < m :=
    lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive) L.geometry.tilt_positive
  have hcm : 0 < c' * m := mul_pos hc' hm_pos
  have hcpar : 0 < c' * P.parameterRadius := mul_pos hc' P.parameterRadius_positive
  have hdev : 0 < Φ.deviation := Φ.deviation_positive
  have hΦθ1 : 1 < Φ.threshold := lt_of_le_of_lt (le_max_left 1 _) Φ.threshold_large
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcl
  have hqre : 0 < p.1.re := by linarith
  have hqn1 : 1 < ‖p.1‖ := lt_of_lt_of_le (by linarith) ((le_of_lt h1).trans (Complex.re_le_norm p.1))
  have hQn1 : 1 < ‖p.2.1‖ := by linarith
  have hlog0 : 0 ≤ Real.log ‖p.2.1‖ := Real.log_nonneg hQn1.le
  have hQre : 0 < p.2.1.re := by
    have : 0 ≤ Φ.slope * Real.log ‖p.2.1‖ := mul_nonneg Φ.slope_positive.le hlog0
    have : Φ.slope * Real.log ‖p.2.1‖ ≤ s₀ * Real.log ‖p.2.1‖ :=
      mul_le_mul_of_nonneg_right hs₀ hlog0
    rw [Complex.sub_re] at h3; linarith
  have hclΦ : (p.1, p.2.1) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper := by
    refine ⟨by linarith, h2, ?_, ?_, ?_⟩
    · calc Φ.slope * Real.log ‖p.2.1‖ ≤ s₀ * Real.log ‖p.2.1‖ :=
            mul_le_mul_of_nonneg_right hs₀ hlog0
        _ < (p.2.1 - p.1).re := h3
    · have := mul_le_mul_of_nonneg_right hα₀ hqre.le; linarith
    · have := mul_le_mul_of_nonneg_right hα₀ hQre.le; linarith
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbox
  have hlat : (p.1, p.2.1, additiveAComplexBoundedCLM C p.2.2) ∈
      additiveALateralDomain S Φ.threshold Φ.slope Φ.angle Φ.deviation
        (2 * c' * m) (2 * c' * P.parameterRadius) upper :=
    ⟨hclΦ, ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  cases upper with
  | true => exact Or.inl hlat
  | false => exact Or.inr hlat

/-- On the wide clock rooms inside the record's rooms, `additiveAChargeBase Φ C` is holomorphic
(from `Φ.analytic`). Source: `06-additive.tex:129–170`. -/
theorem additiveAChargeBase_analytic {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    {P : AdditiveACommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Φ : AdditiveAComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) {θ₀ s₀ α₀ : ℝ}
    (hθ₀ : Φ.threshold ≤ θ₀) (hs₀ : Φ.slope ≤ s₀) (hα₀ : α₀ ≤ Φ.angle) (upper : Bool) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => additiveAChargeBase Φ C p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
        p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius))} := by
  intro p hp
  let M_map : (ℂ × ℂ × ComplexSpace a) →L[ℂ] (ℂ × ℂ × AdditiveABoundedPoint S) :=
    (ContinuousLinearMap.fst ℂ ℂ _).prod
      (((ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)).prod
        ((additiveAComplexBoundedCLM C).comp
          ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _))))
  have hΦan : AnalyticAt ℂ
      (fun qQx : ℂ × ℂ × AdditiveABoundedPoint S => Φ.output qQx.1 qQx.2.1 qQx.2.2) (M_map p) :=
    Φ.analytic (M_map p) (additiveAComplexBounded_mem_passageDomain hc' Φ C hθ₀ hs₀ hα₀ upper hp)
  exact hΦan.comp (M_map.analyticAt p)

/-- On the same rooms `additiveAChargeBase Φ C` stays in half the state disk (from
`Φ.output_bound`). Source: `06-additive.tex:129–170`. -/
theorem additiveAChargeBase_bound {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    {P : AdditiveACommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Φ : AdditiveAComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) {θ₀ s₀ α₀ : ℝ}
    (hθ₀ : Φ.threshold ≤ θ₀) (hs₀ : Φ.slope ≤ s₀) (hα₀ : α₀ ≤ Φ.angle) (upper : Bool)
    {p : ℂ × ℂ × ComplexSpace a}
    (hp : (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
      p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius))) :
    ‖additiveAChargeBase Φ C p.1 p.2.1 p.2.2‖ ≤ S.stateRadius / 2 :=
  Φ.output_bound _ (additiveAComplexBounded_mem_passageDomain hc' Φ C hθ₀ hs₀ hα₀ upper hp)

/-- Assembly of `AdditiveChargeJetPart` for a fitting damped certificate from a bounded
holomorphic function `F` on the wide clock rooms that agrees with `additiveAChargeBase Φ C`
there; the jets live on the jet room of margin `min r_clock ρ / 2` (`ρ` the ball margin of the
bounded room), whose points keep their balls of that radius in the wide rooms.
Source: `06-additive.tex:129–170,1197–1208`. -/
theorem additiveA_chargeJetPart_of_wideExtension {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    {P : AdditiveACommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Φ : AdditiveAComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (hθC : θ ≤ C.threshold)
    (hamp : C.amplitude ≤ c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt)
    (hpar : C.parameterSlack ≤ c' * P.parameterRadius)
    {θ₁ s₁ α₁ r_clock : ℝ} (hθ₁ : Φ.threshold + 1 ≤ θ₁) (hθ₁C : θ₁ < C.threshold)
    (hs₁_one : 1 ≤ s₁) (hα₁ : 0 < α₁) (hr_clock : 0 < r_clock)
    (hlog : ∀ Q : ℝ, 4 * C.threshold < Q → s₁ * Real.log Q < 3 * Q / 4)
    (hball_clock : ∀ upper : Bool, ∀ p ∈ additiveAClockRoom θ₁ s₁ α₁ upper,
      Metric.ball p r_clock ⊆ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper)
    {F : ℂ → ℂ → ComplexSpace a → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hF_an : ∀ upper : Bool, AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a => F p.1 p.2.1 p.2.2)
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper ∧
        p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius))})
    (hF_bnd : ∀ upper : Bool, ∀ p : ℂ × ℂ × ComplexSpace a,
      (p.1, p.2.1) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper →
      p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
        (7 / 4 * (c' * P.parameterRadius)) →
      ‖F p.1 p.2.1 p.2.2‖ ≤ M)
    (hF_eq : ∀ upper : Bool, ∀ p : ℂ × ℂ × ComplexSpace a,
      (p.1, p.2.1) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper →
      p.2.2 ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
        (7 / 4 * (c' * P.parameterRadius)) →
      F p.1 p.2.1 p.2.2 = additiveAChargeBase Φ C p.1 p.2.1 p.2.2) :
    ∃ J : AdditiveChargeJetPart K (.additiveA S C),
      J.threshold = θ₁ ∧ J.slope = s₁ ∧ J.angle = α₁ ∧
      J.room = additiveAChargeRoom C (Φ.deviation / 2)
        (3 / 2 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
        (3 / 2 * (c' * P.parameterRadius)) ∧
      J.jet = additiveWordJet (.additiveA S C) F := by
  let m := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt
  have hΦθ1 : 1 < Φ.threshold := lt_of_le_of_lt (le_max_left 1 _) Φ.threshold_large
  obtain ⟨hU_open, hU_real, _, ρ_room, hρ_room, hU_ball⟩ :=
    additiveAChargeRoom_facts P hc' Φ.deviation_positive C hamp hpar
  set U32 := additiveAChargeRoom C (Φ.deviation / 2)
    (3 / 2 * (c' * m)) (3 / 2 * (c' * P.parameterRadius))
  set U74 := additiveAChargeRoom C (3 / 4 * Φ.deviation)
    (7 / 4 * (c' * m)) (7 / 4 * (c' * P.parameterRadius))
  obtain ⟨r_jet, hr_jet_eq⟩ : ∃ x : ℝ, x = min r_clock ρ_room / 2 := ⟨_, rfl⟩
  have hr_jet : 0 < r_jet := by rw [hr_jet_eq]; exact half_pos (lt_min hr_clock hρ_room)
  have hr_jet_clock : r_jet + r_jet ≤ r_clock := by
    rw [hr_jet_eq]; linarith [min_le_left r_clock ρ_room]
  have hr_jet_room : r_jet + r_jet ≤ ρ_room := by
    rw [hr_jet_eq]; linarith [min_le_right r_clock ρ_room]
  have hball_joint : ∀ upper : Bool,
      ∀ p ∈ additiveJetRoom r_jet θ₁ s₁ α₁ U32 upper,
      Metric.ball p r_jet ⊆
        {p : ℂ × ℂ × ComplexSpace a |
          (p.1, p.2.1) ∈ additiveWideClockRoom Φ.threshold Φ.slope Φ.angle upper ∧
            p.2.2 ∈ U74} := by
    intro upper p ⟨hp_cl, hp_rm⟩ p' hp'
    obtain ⟨c₀, hc₀, hdc⟩ := Metric.mem_thickening_iff.1 hp_cl
    obtain ⟨w₀, hw₀, hdw⟩ := Metric.mem_thickening_iff.1 hp_rm
    rw [Metric.mem_ball] at hp'
    have hd1 : dist p'.1 p.1 ≤ dist p' p :=
      (le_max_left _ _).trans le_rfl
    have hd2 : dist p'.2.1 p.2.1 ≤ dist p' p :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hd3 : dist p'.2.2 p.2.2 ≤ dist p' p :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hcl : dist (p'.1, p'.2.1) (p.1, p.2.1) < r_jet := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt hd1 hp') (lt_of_le_of_lt hd2 hp')
    have hcl' : (p'.1, p'.2.1) ∈ Metric.ball c₀ r_clock := by
      rw [Metric.mem_ball]
      calc dist (p'.1, p'.2.1) c₀
          ≤ dist (p'.1, p'.2.1) (p.1, p.2.1) + dist (p.1, p.2.1) c₀ := dist_triangle _ _ _
        _ < r_jet + r_jet := add_lt_add hcl hdc
        _ ≤ r_clock := hr_jet_clock
    have hrm' : p'.2.2 ∈ Metric.ball w₀ ρ_room := by
      rw [Metric.mem_ball]
      calc dist p'.2.2 w₀ ≤ dist p'.2.2 p.2.2 + dist p.2.2 w₀ := dist_triangle _ _ _
        _ < r_jet + r_jet := add_lt_add (lt_of_le_of_lt hd3 hp') hdw
        _ ≤ ρ_room := hr_jet_room
    exact ⟨hball_clock upper _ hc₀ hcl', hU_ball _ hw₀ hrm'⟩
  have hreal_clocks : ∀ x ∈ K.domain, ∀ upper : Bool,
      ((((PrimitiveCertificate.additiveA S C).clock 0 x : ℝ) : ℂ),
        (((PrimitiveCertificate.additiveA S C).clock 1 x : ℝ) : ℂ)) ∈
        additiveAClockRoom θ₁ s₁ α₁ upper := by
    intro x hx upper
    obtain ⟨hqC0, hQC0, _, _, _, _⟩ := (C.admitted x).1 hx
    set q : ℝ := (C.layout x).1
    set Q : ℝ := (C.layout x).2.1
    have hqC : C.threshold < q := hqC0
    have hQC : 4 * q < Q := hQC0
    have hq_pos : 0 < q := by linarith [C.threshold_large]
    have hQ_pos : 0 < Q := by linarith
    have h4C : 4 * C.threshold < Q := by linarith
    have hlogQ := hlog Q h4C
    have hQq : 3 * Q / 4 < Q - q := by linarith
    change ((q : ℂ), (Q : ℂ)) ∈ additiveAClockRoom θ₁ s₁ α₁ upper
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Complex.ofReal_re]; linarith
    · rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hq_pos.le,
        Real.norm_of_nonneg hQ_pos.le]; exact hQC
    · rw [Complex.norm_real, Real.norm_of_nonneg hQ_pos.le, ← Complex.ofReal_sub,
        Complex.ofReal_re]; linarith
    · rw [Complex.ofReal_re, Complex.ofReal_im]
      cases upper <;> simp <;> positivity
    · rw [Complex.ofReal_re, Complex.ofReal_im]
      cases upper <;> simp <;> positivity
  refine ⟨{
    threshold := θ₁
    threshold_large := by linarith
    slope := s₁
    slope_large := hs₁_one
    angle := α₁
    angle_positive := hα₁
    room := U32
    room_open := hU_open
    real_room := hU_real
    real_clocks := hreal_clocks
    jet := additiveWordJet (.additiveA S C) F
    jetMargin := r_jet
    jetMargin_positive := hr_jet
    jet_analytic := fun word upper => by
      refine (additiveAWordJet_analytic (.additiveA S C) (hF_an upper) word).mono ?_
      intro p hp
      exact hball_joint upper p hp (Metric.mem_ball_self hr_jet)
    jet_growth := fun word => by
      obtain ⟨Ct, hCt0, hCt⟩ := additiveAWordJet_bound (.additiveA S C) hM0 (hF_an true)
        (fun p hp => hF_bnd true p hp.1 hp.2) word hr_jet (hball_joint true)
      obtain ⟨Cf, hCf0, hCf⟩ := additiveAWordJet_bound (.additiveA S C) hM0 (hF_an false)
        (fun p hp => hF_bnd false p hp.1 hp.2) word hr_jet (hball_joint false)
      let C_max : ℝ := max 1 (max Ct Cf)
      have hC_pos : 0 < C_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨C_max, hC_pos, fun upper q Q w hp => ?_⟩
      have hjet_le : ‖additiveWordJet (.additiveA S C) F word q Q w‖ ≤ C_max := by
        cases upper with
        | true =>
          exact (hCt (q, Q, w) hp).trans
            ((le_max_left Ct Cf).trans (le_max_right 1 _))
        | false =>
          exact (hCf (q, Q, w) hp).trans
            ((le_max_right Ct Cf).trans (le_max_right 1 _))
      have hpow_ge1 : 1 ≤ (1 + ‖Q‖) ^ C_max :=
        Real.one_le_rpow (by linarith [norm_nonneg Q]) hC_pos.le
      calc ‖additiveWordJet (.additiveA S C) F word q Q w‖
          ≤ C_max * 1 := by linarith
        _ ≤ C_max * (1 + ‖Q‖) ^ C_max :=
            mul_le_mul_of_nonneg_left hpow_ge1 hC_pos.le
    jet_real := fun word => by
      apply additiveAWordJet_real (.additiveA S C) (hF_an true)
        (additiveARealEmbeddingCLM C) (additiveARealEmbeddingCLM_apply C)
        (isOpen_additiveAKernelDomain C)
      · intro x hx
        rw [additiveARealEmbeddingCLM_apply]
        exact hball_joint true _
          (subset_additiveJetRoom hr_jet _ _ _ _ _ ⟨hreal_clocks x hx true, hU_real x hx⟩)
          (Metric.mem_ball_self hr_jet)
      · intro x hx
        have hdom_real := (Φ.real_domain a K C hθC hamp hpar x hx).1
        have hw74 : complexify ((PrimitiveCertificate.additiveA S C).withoutClocks x) ∈ U74 :=
          (hU_ball _ (hU_real x hx)) (Metric.mem_ball_self hρ_room)
        have hclΦ : ((((PrimitiveCertificate.additiveA S C).clock 0 x : ℝ) : ℂ),
            (((PrimitiveCertificate.additiveA S C).clock 1 x : ℝ) : ℂ)) ∈
            additiveWideClockRoom Φ.threshold Φ.slope Φ.angle true := hdom_real.1
        let p_real : ℂ × ℂ × ComplexSpace a :=
          ((((PrimitiveCertificate.additiveA S C).clock 0 x : ℝ) : ℂ),
            (((PrimitiveCertificate.additiveA S C).clock 1 x : ℝ) : ℂ),
            complexify ((PrimitiveCertificate.additiveA S C).withoutClocks x))
        rw [hF_eq true p_real hclΦ hw74]
        rw [Φ.real_identity a K C hθC hamp hpar x hx]
        dsimp [additiveAChargeBase]
        have hu_lay : C.layout ((PrimitiveCertificate.additiveA S C).withoutClocks x) =
            (0, 0, (C.layout x).2.2.1, (C.layout x).2.2.2.1,
              (C.layout x).2.2.2.2.1, (C.layout x).2.2.2.2.2) := by
          dsimp [PrimitiveCertificate.withoutClocks]
          exact C.layout.apply_symm_apply _
        rw [additiveAComplexBoundedCLM_complexify, hu_lay]
        rfl
  }, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.AdditiveA
