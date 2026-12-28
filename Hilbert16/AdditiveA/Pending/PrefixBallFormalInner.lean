import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Bound of the formal inner function on the middle room
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The principal logarithm of `1 + θ` has norm at most `5` when `‖θ‖ ≤ 3/32`. -/
private lemma formalInner_norm_log_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖Complex.log (1 + θ)‖ ≤ 5 := by
  have hlow : 29 / 32 ≤ ‖1 + θ‖ := by
    have h := norm_sub_le (1 + θ) θ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hup : ‖1 + θ‖ ≤ 35 / 32 := by
    have h := norm_add_le (1 : ℂ) θ
    rw [norm_one] at h
    linarith
  have hpos : 0 < ‖1 + θ‖ := by linarith
  have hre_real : |Real.log ‖1 + θ‖| ≤ 1 := by
    have h1 : Real.log ‖1 + θ‖ ≤ ‖1 + θ‖ - 1 := Real.log_le_sub_one_of_pos hpos
    have h2 : 1 - ‖1 + θ‖⁻¹ ≤ Real.log ‖1 + θ‖ := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : ‖1 + θ‖⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hre : |(Complex.log (1 + θ)).re| ≤ 1 := by
    rw [Complex.log_re]
    exact hre_real
  have him : |(Complex.log (1 + θ)).im| ≤ 4 := by
    rw [Complex.log_im]
    exact (Complex.abs_arg_le_pi _).trans Real.pi_le_four
  have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (1 + θ))
  linarith

/-- The unit power `exp (α log (1 + θ))` is at most `exp (5 |α|)` when `‖θ‖ ≤ 3/32`. -/
private lemma formalInner_norm_unitPower_le {α : ℝ} {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖unitPower α θ‖ ≤ Real.exp (5 * |α|) := by
  unfold unitPower
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hlog := formalInner_norm_log_one_add_le hθ
  calc ((α : ℂ) * Complex.log (1 + θ)).re ≤ ‖(α : ℂ) * Complex.log (1 + θ)‖ :=
        Complex.re_le_norm _
    _ = |α| * ‖Complex.log (1 + θ)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |α| * 5 := mul_le_mul_of_nonneg_left hlog (abs_nonneg α)
    _ = 5 * |α| := by ring

private lemma formalInner_norm_add_three_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h1 := norm_add_le (a + b) c
  have h2 := norm_add_le a b
  linarith

/-- The inverse of `1 + θ` has norm at most `32/29` when `‖θ‖ ≤ 3/32`. -/
private lemma formalInner_norm_one_add_inv_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have h := norm_sub_le (1 + θ) θ
  rw [add_sub_cancel_right] at h
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hpos : 0 < ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc (‖1 + θ‖)⁻¹ = 1 / ‖1 + θ‖ := (one_div _).symm
    _ ≤ 1 / (29 / 32) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 32 / 29 := by norm_num

private lemma formalInner_norm_invClockQ_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G y‖ ≤ 3 / 32) :
    ‖invClockQ hmodel X G y‖ ≤ (1 + ‖y.1‖) ^ X.denominator * (32 / 29) := by
  unfold invClockQ
  rw [norm_mul, norm_pow]
  have hs : ‖y.1 (slotHQ m)‖ ≤ 1 + ‖y.1‖ := by
    linarith [norm_le_pi_norm y.1 (slotHQ m), norm_nonneg y.1]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _)
    (formalInner_norm_one_add_inv_le hθ) (norm_nonneg _) (by positivity)

private lemma formalInner_norm_invClockInner_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaInner G y‖ ≤ 3 / 32) :
    ‖invClockInner X G y‖ ≤ (1 + ‖y.1‖) ^ X.denominator * (32 / 29) := by
  unfold invClockInner
  rw [norm_mul, norm_pow]
  have hs : ‖y.1 (slotHq m)‖ ≤ 1 + ‖y.1‖ := by
    linarith [norm_le_pi_norm y.1 (slotHq m), norm_nonneg y.1]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _)
    (formalInner_norm_one_add_inv_le hθ) (norm_nonneg _) (by positivity)

private lemma formalInner_pow_le {z : ℂ} {P c : ℝ} {d B j : ℕ} (hP : 1 ≤ P) (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ P ^ d * c) (hj : j ≤ B) : ‖z ^ j‖ ≤ P ^ (d * B) * c ^ B := by
  rw [norm_pow]
  calc ‖z‖ ^ j ≤ (P ^ d * c) ^ j := pow_le_pow_left₀ (norm_nonneg _) hz j
    _ = P ^ (d * j) * c ^ j := by rw [mul_pow, ← pow_mul]
    _ ≤ P ^ (d * B) * c ^ B :=
      mul_le_mul (pow_le_pow_right₀ hP (Nat.mul_le_mul_left d hj))
        (pow_le_pow_right₀ hc hj) (pow_nonneg (zero_le_one.trans hc) _)
        (pow_nonneg (zero_le_one.trans hP) _)

private lemma formalInner_norm_unitLogI_le (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) {Bg : ℝ} (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaInner G y‖ ≤ 3 / 32)
    (hbg : ∀ l : Fin m, ‖(additiveChartExtension G).background y.2 l‖ ≤ Bg) :
    ‖unitLogFactorInner G r0 y‖ ≤
      |Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))| + Bg + 5 := by
  unfold unitLogFactorInner
  dsimp only
  refine (formalInner_norm_add_three_le _ _ _).trans ?_
  have h1 : ‖((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℝ) : ℂ)‖ =
      |Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 := hbg (primaryLead (G.primary r0))
  have h3 := formalInner_norm_log_one_add_le hθ
  linarith

private lemma formalInner_norm_unitLogQ_le (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {Bg : ℝ} (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G y‖ ≤ 3 / 32)
    (hbg : ∀ l : Fin m, ‖(additiveChartExtension G).background y.2 l‖ ≤ Bg) :
    ‖unitLogFactorQ hmodel G y‖ ≤ |Real.log (additiveOuterLeadCoeff hmodel G)| + Bg + 5 := by
  unfold unitLogFactorQ
  refine (formalInner_norm_add_three_le _ _ _).trans ?_
  have h1 : ‖((Real.log (additiveOuterLeadCoeff hmodel G) : ℝ) : ℂ)‖ =
      |Real.log (additiveOuterLeadCoeff hmodel G)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 := hbg (additiveOuterLeadNode hmodel G)
  have h3 := formalInner_norm_log_one_add_le hθ
  linarith

/-- The prefactor of the formal inner function is bounded on the middle room by a constant. -/
private lemma formalInner_exists_prefactor_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) {Bg : ℝ} (hBg : 0 ≤ Bg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n,
      ‖additiveThetaInner G y‖ ≤ 3 / 32 → ‖additiveThetaQ hmodel G y‖ ≤ 3 / 32 →
      (∀ l : Fin m, ‖(additiveChartExtension G).background y.2 l‖ ≤ Bg) →
      ‖largePrefactorUnit hmodel X G r0 π uExp vExp y‖ ≤ C := by
  have hC1 : 0 ≤ |Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))| + Bg + 5 :=
    by linarith [abs_nonneg (Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))))]
  have hC2 : 0 ≤ |Real.log (additiveOuterLeadCoeff hmodel G)| + Bg + 5 :=
    by linarith [abs_nonneg (Real.log (additiveOuterLeadCoeff hmodel G))]
  have hE1 := Real.exp_pos (5 * |(π.1 : ℝ) / (X.denominator : ℝ)|)
  have hE2 := Real.exp_pos (5 * |(π.2.1 : ℝ) / (X.denominator : ℝ)|)
  refine ⟨Real.exp (5 * |(π.1 : ℝ) / (X.denominator : ℝ)|) *
      Real.exp (5 * |(π.2.1 : ℝ) / (X.denominator : ℝ)|) *
      (|Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0)))| + Bg + 5) ^ uExp *
      (|Real.log (additiveOuterLeadCoeff hmodel G)| + Bg + 5) ^ vExp,
    mul_nonneg (mul_nonneg (mul_nonneg hE1.le hE2.le) (pow_nonneg hC1 _)) (pow_nonneg hC2 _), ?_⟩
  intro y hθI hθQ hbg
  have hu1 := formalInner_norm_unitPower_le (α := (π.1 : ℝ) / (X.denominator : ℝ)) hθI
  have hu2 := formalInner_norm_unitPower_le (α := (π.2.1 : ℝ) / (X.denominator : ℝ)) hθQ
  have hL1 := formalInner_norm_unitLogI_le G r0 y hθI hbg
  have hL2 := formalInner_norm_unitLogQ_le hmodel G y hθQ hbg
  unfold largePrefactorUnit
  dsimp only
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul hu1 hu2 (norm_nonneg _) hE1.le)
      (pow_le_pow_left₀ (norm_nonneg _) hL1 _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg hE1.le hE2.le))
    (pow_le_pow_left₀ (norm_nonneg _) hL2 _) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (mul_nonneg hE1.le hE2.le) (pow_nonneg hC1 _))

/-- Termwise bound of a power series in five variables whose coefficients obey the
geometric size bound `‖c κ‖ ≤ Gt / (2 r)^|κ|`, evaluated at `‖ζ‖ ≤ 3/4 r`. -/
private lemma formalInner_norm_chargeSeries_le {r Gt : ℝ} (hr : 0 < r) (hGt : 0 ≤ Gt)
    (f : (Fin 5 → ℕ) → ℂ) (hf : ∀ κ : Fin 5 → ℕ, ‖f κ‖ ≤ Gt / (2 * r) ^ (∑ i, κ i))
    (ζ : Fin 5 → ℂ) (hζ : ‖ζ‖ ≤ 3 / 4 * r) :
    ‖chargeSeries f ζ‖ ≤ Gt * ∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) := by
  unfold chargeSeries
  have hterm : ∀ κ : Fin 5 → ℕ, ‖f κ * chargeMonomial ζ κ‖ ≤ Gt * (1 / 2 : ℝ) ^ (∑ i, κ i) := by
    intro κ
    have hmono : ‖chargeMonomial ζ κ‖ ≤ (3 / 4 * r) ^ (∑ i, κ i) := by
      unfold chargeMonomial
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) _
    have hpos : 0 < (2 * r) ^ (∑ i, κ i) := pow_pos (by linarith) _
    have h38 : (3 / 4 * r) ^ (∑ i, κ i) = (2 * r) ^ (∑ i, κ i) * (3 / 8 : ℝ) ^ (∑ i, κ i) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [norm_mul]
    calc ‖f κ‖ * ‖chargeMonomial ζ κ‖ ≤ (Gt / (2 * r) ^ (∑ i, κ i)) * (3 / 4 * r) ^ (∑ i, κ i) :=
          mul_le_mul (hf κ) hmono (norm_nonneg _) (div_nonneg hGt hpos.le)
      _ = Gt * (3 / 8 : ℝ) ^ (∑ i, κ i) := by
          rw [h38]
          field_simp
      _ ≤ Gt * (1 / 2 : ℝ) ^ (∑ i, κ i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hGt
  have hbound_sum : Summable (fun κ : Fin 5 → ℕ => Gt * (1 / 2 : ℝ) ^ (∑ i, κ i)) :=
    (summable_half_pow_sum 5).mul_left Gt
  have hnorm_sum : Summable (fun κ : Fin 5 → ℕ => ‖f κ * chargeMonomial ζ κ‖) :=
    Summable.of_nonneg_of_le (fun κ => norm_nonneg _) hterm hbound_sum
  calc ‖∑' κ, f κ * chargeMonomial ζ κ‖ ≤ ∑' κ, ‖f κ * chargeMonomial ζ κ‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' κ : Fin 5 → ℕ, Gt * (1 / 2 : ℝ) ^ (∑ i, κ i) :=
        Summable.tsum_le_tsum hterm hnorm_sum hbound_sum
    _ = Gt * ∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) := tsum_mul_left

/- Proof sketch. For `jQ, jq < B` and `w := chartBoundedOrd G y.2.2 ∈ X.room` (the middle room puts
`y.2.2` in `additiveGeomOrdDomain X G`; `additiveGeomOrdDomain_subset_target`), `X.formal_bound word sign n' π`
gives `G₂` with `‖X.formal … jQ jq κ w‖ ≤ G₂^(jQ+jq+1) jQ! jq! / (2 X.radius)^|κ|`; with
`‖additiveSmallArgs …‖ ≤ 3/4 X.radius` each term of `chargeSeries` is at most
`G₂^(jQ+jq+1) jQ! jq! (3/8)^|κ|`, summable over `Fin 5 → ℕ` (`summable_half_pow_sum` style, or a
product of geometric series), so `‖chargeSeries …‖ ≤ 2^5 G₂^(jQ+jq+1) jQ! jq!`
(`norm_tsum_le_tsum_norm`). The unit powers and logarithmic factors of `largePrefactorUnit` are
bounded on the middle room (`‖θ‖ ≤ 3/32`, backgrounds bounded on the target), and
`‖invClockQ‖, ‖invClockInner‖ ≤ ‖y.1‖^X.denominator · 32/29`. So `c := 2 X.denominator B`.
Source: `06-additive.tex:1350–1384`. -/
/-- The formal inner function of a primary inner clock grows at most polynomially in the slots on
the middle room. Source: `06-additive.tex:1350–1384`. -/
theorem exists_additiveFormalInner_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
      ‖additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B y‖ ≤
        M * (1 + ‖y.1‖) ^ c := by
  obtain ⟨Gc, hGc, hfb⟩ := X.formal_bound word sign n' π
  obtain ⟨Cu, hCu, hunit⟩ := formalInner_exists_prefactor_bound hmodel X G r0 π uExp vExp
    (Bg := |D.backgroundBound| + 1) (by positivity)
  have hT0 : 0 ≤ ∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) :=
    tsum_nonneg fun κ => by positivity
  have hr : 0 < X.radius := X.radius_positive
  have hS0 : 0 ≤ ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
      Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) *
        ∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) := by
    refine Finset.sum_nonneg fun jQ _ => Finset.sum_nonneg fun jq _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hGc.le _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) hT0
  refine ⟨Cu * (∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
      Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) *
        ∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * ((32 / 29 : ℝ) ^ B * (32 / 29 : ℝ) ^ B),
    ((X.denominator * B + X.denominator * B : ℕ) : ℝ),
    mul_nonneg (mul_nonneg hCu hS0)
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)),
    Nat.cast_nonneg _, ?_⟩
  intro y hmid
  have hball : y.2.2 ∈ additiveGeomOrdDomain X G := by
    unfold additiveGeomOrdDomain
    exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
  have htarget := additiveGeomOrdDomain_subset_target X G hball
  have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  have hbg : ∀ l : Fin m,
      ‖(additiveChartExtension G).background y.2.2 l‖ ≤ |D.backgroundBound| + 1 := by
    intro l
    have h1 : ‖(additiveChartExtension G).background y.2.2 l‖ < D.backgroundBound + 1 :=
      htarget.2.1 l
    linarith [le_abs_self D.backgroundBound]
  have hθQ : ‖additiveThetaQ hmodel G (y.1, y.2.2)‖ ≤ 3 / 32 := hmid.2.1
  have hθI : ‖additiveThetaInner G (y.1, y.2.2)‖ ≤ 3 / 32 := hmid.2.2.1
  have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ 3 / 4 * X.radius := hmid.2.2.2
  have hP : (1 : ℝ) ≤ 1 + ‖y.1‖ := by linarith [norm_nonneg y.1]
  have hP0 : (0 : ℝ) ≤ 1 + ‖y.1‖ := by linarith [norm_nonneg y.1]
  have hX0 : (0 : ℝ) ≤ (1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29 : ℝ) ^ B :=
    mul_nonneg (pow_nonneg hP0 _) (pow_nonneg (by norm_num) _)
  have hterm : ∀ jQ ∈ Finset.range B, ∀ jq ∈ Finset.range B,
      ‖chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ * invClockInner X G (y.1, y.2.2) ^ jq‖ ≤
      Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) *
          (∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) *
        ((1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29 : ℝ) ^ B) *
        ((1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29 : ℝ) ^ B) := by
    intro jQ hjQ jq hjq
    have hjQ' : jQ ≤ B := (Finset.mem_range.mp hjQ).le
    have hjq' : jq ≤ B := (Finset.mem_range.mp hjq).le
    have hGt : (0 : ℝ) ≤ Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg hGc.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hser := formalInner_norm_chargeSeries_le (r := X.radius)
      (Gt := Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)) hr hGt
      (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
      (fun κ => hfb jQ jq κ _ hroom) (additiveSmallArgs hmodel X G (y.1, y.2.2)) hζ
    have hinvQ : ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤
        (1 + ‖y.1‖) ^ X.denominator * (32 / 29) :=
      formalInner_norm_invClockQ_le hmodel X G (y.1, y.2.2) hθQ
    have hinvI : ‖invClockInner X G (y.1, y.2.2)‖ ≤
        (1 + ‖y.1‖) ^ X.denominator * (32 / 29) :=
      formalInner_norm_invClockInner_le X G (y.1, y.2.2) hθI
    have hQpow := formalInner_pow_le hP (by norm_num : (1 : ℝ) ≤ 32 / 29) hinvQ hjQ'
    have hIpow := formalInner_pow_le hP (by norm_num : (1 : ℝ) ≤ 32 / 29) hinvI hjq'
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hser hQpow (norm_nonneg _) (mul_nonneg hGt hT0))
      hIpow (norm_nonneg _) (mul_nonneg (mul_nonneg hGt hT0) hX0)
  have hsumF : ‖∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
        invClockQ hmodel X G (y.1, y.2.2) ^ jQ * invClockInner X G (y.1, y.2.2) ^ jq‖ ≤
      (∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
        Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) *
          (∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i))) *
        ((1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29 : ℝ) ^ B) *
        ((1 + ‖y.1‖) ^ (X.denominator * B) * (32 / 29 : ℝ) ^ B) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun jQ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun jQ hjQ => Finset.sum_le_sum fun jq hjq =>
      hterm jQ hjQ jq hjq).trans_eq ?_
    simp only [Finset.sum_mul]
  rw [Real.rpow_natCast]
  simp only [additiveFormalInner]
  rw [norm_mul]
  have hU := hunit (y.1, y.2.2) hθI hθQ hbg
  refine (mul_le_mul hU hsumF (norm_nonneg _) hCu).trans_eq ?_
  ring

end Hilbert16.AdditiveA
