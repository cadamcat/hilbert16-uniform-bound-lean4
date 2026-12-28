import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomArguments
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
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
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Bounds of the inner-binned formal kernels with the actual inner slot -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The inverse of `1 + θ` has norm at most `32/29` when `‖θ‖ ≤ 3/32`. -/
private lemma norm_inv_one_add_le_thirtytwo {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have htri : (1 : ℝ) ≤ ‖1 + θ‖ + ‖θ‖ := by
    simpa using norm_sub_le (1 + θ) θ
  have hpos : (29 / 32 : ℝ) ≤ ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc ‖1 + θ‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
    _ = 32 / 29 := by norm_num

/-- On the middle room, if the inner inverse slot is the presentation argument at a point `y` whose
inner lead logarithm satisfies `|16 Re L(y) - p| ≤ 4`, then the inner inverse clock is at most
`4 / exp (p/16)`. The inverse power of the slot is `exp (-Re L(y))`, and the correction factor
has norm at most `32/29`. -/
private lemma norm_invClockInner_midRoom_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (y : ComplexSpace (n + k)) (p : ℤ)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hp : |16 * (innerLeadLog G r₀ y).re - p| ≤ 4)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G)
    (hslot : y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y) :
    ‖invClockInner X G y'‖ ≤ 4 / binAnchor p := by
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHq m) y =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) :=
    ((additiveGeom_argument_formulas hmodel X G y).2.2.2.2 r₀ hc).1
  have hd : (X.denominator : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have hpow : ‖y'.1 (slotHq m) ^ X.denominator‖ =
      Real.exp (-(innerLeadLog G r₀ y).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) =
        -innerLeadLog G r₀ y := by
      field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  have hinv : ‖(1 + additiveThetaInner G y')⁻¹‖ ≤ 32 / 29 :=
    norm_inv_one_add_le_thirtytwo hmid.2.2.1
  have hnorm : ‖invClockInner X G y'‖ ≤
      Real.exp (-(innerLeadLog G r₀ y).re) * (32 / 29) := by
    unfold invClockInner
    rw [norm_mul, hpow]
    exact mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
  have hexp : Real.exp (1 / 4 : ℝ) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hdiff : -(innerLeadLog G r₀ y).re + (p : ℝ) / 16 ≤ 1 / 4 := by
    have h := (abs_le.mp hp).1
    linarith
  have hanchor : Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p ≤ 2 := by
    unfold binAnchor
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr hdiff).trans hexp
  rw [le_div_iff₀ (binAnchor_pos p)]
  calc ‖invClockInner X G y'‖ * binAnchor p
      ≤ (Real.exp (-(innerLeadLog G r₀ y).re) * (32 / 29)) * binAnchor p :=
        mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (32 / 29) * (Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p) := by ring
    _ ≤ (32 / 29) * 2 := mul_le_mul_of_nonneg_left hanchor (by norm_num)
    _ ≤ 4 := by norm_num

/-- On the middle room, the outer inverse clock is at most `(max Y 0)^d * (32/29)` when the
outer slot has norm at most `Y`. -/
private lemma norm_invClockQ_midRoom_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (Y : ℝ)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G) (hY : ‖y'.1‖ ≤ Y) :
    ‖invClockQ hmodel X G y'‖ ≤ (max Y 0) ^ X.denominator * (32 / 29) := by
  have hslot : ‖y'.1 (slotHQ m)‖ ≤ max Y 0 :=
    (norm_le_pi_norm y'.1 (slotHQ m)).trans (hY.trans (le_max_left _ _))
  unfold invClockQ
  rw [norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hslot _)
    (norm_inv_one_add_le_thirtytwo hmid.2.1) (norm_nonneg _)
    (pow_nonneg (le_max_right _ _) _)

/-- The inner-binned formal kernel of bin `p` is bounded on the points of the middle room whose inner inverse
slot `h_q` is the actual argument at an input `y` with `16 Re log (A₁ Z_l)(y)` within `4` of `p`.

Proof sketch: `invClockInner y' = y'_{hq}^d (1 + Θ_q y')⁻¹` (`PrefixShifts.lean`, `invClockInner`) with
`y'_{hq} = argument hq y = exp (-(1/d) innerLeadLog G r₀ y)` (`additiveGeom_argument_formulas`,
`Pending/PrefixLeadJets/GeomArguments.lean`, primary clause at `hc`), so `‖y'_{hq}^d‖ = exp (-Re innerLeadLog y)
≤ e^{1/4} / binAnchor p` (`binAnchor p = exp (p/16)`, `PrefixShifts.lean:2394`, and `p ≤ 16 Re innerLeadLog y + 4`),
and `‖(1 + Θ_q)⁻¹‖ ≤ 32/29` on the middle room (`‖Θ_q‖ ≤ 3/32`); so `‖invClockInner y'‖ ≤ 4 / binAnchor p`.
`‖invClockQ y'‖ ≤ (32/29) Y^d` (`‖y'_{hQ}‖ ≤ ‖y'.1‖ ≤ Y`). With `exists_frozenInnerFormalSum_bound`
(`PrefixColumnStructure/FrozenInnerFormalBound.lean:24`, `hπ`; `‖additiveSmallArgs y'‖ ≤ X.radius` and
`chartBoundedOrd G y'.2 ∈ X.room` on the middle room via `additiveOrdTarget`) the inner sums are at most
`C G^{r+1} r!`, and `exists_largePrefactorUnit_bound` (`PrefixColumnStructure/LargePrefactorUnitBound.lean:23`)
bounds the unit; take `Mk := M_U Σ_{r<B} C G^{r+1} r! ((32/29) Y^d)^r`. Source: `06-additive.tex:1400–1450`. -/
theorem additivePrefix_innerFormalKernel_late_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp B : ℕ) (Y : ℝ) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ (y : ComplexSpace (n + k)) (p : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
      |16 * (innerLeadLog G r₀ y).re - p| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Y →
      y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y →
      ‖additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p (y'.1, (0, y'.2))‖ ≤ Mk := by
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Cf, hCf, hformal⟩ := exists_frozenInnerFormalSum_bound X word sign n' π hπ
  have hG : 0 < (X.formal_bound word sign n' π).choose :=
    (X.formal_bound word sign n' π).choose_spec.1
  have hQ0 : 0 ≤ (max Y 0) ^ X.denominator * (32 / 29) :=
    mul_nonneg (pow_nonneg (le_max_right _ _) _) (by norm_num)
  refine ⟨M * ∑ r ∈ Finset.range B,
      ((max Y 0) ^ X.denominator * (32 / 29)) ^ r *
        (Cf * (X.formal_bound word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ)), ?_, ?_⟩
  · exact mul_nonneg hM (Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg hQ0 r)
      (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hG.le _)) (Nat.cast_nonneg _)))
  · intro y p y' hp hmid hY hslot
    have hQ : ‖invClockQ hmodel X G y'‖ ≤ (max Y 0) ^ X.denominator * (32 / 29) :=
      norm_invClockQ_midRoom_le hmodel X G Y y' hmid hY
    have hq : ‖invClockInner X G y'‖ ≤ 4 / binAnchor p :=
      norm_invClockInner_midRoom_le hmodel X G r₀ hc y p y' hp hmid hslot
    have hζ : ‖additiveSmallArgs hmodel X G y'‖ ≤ X.radius := by
      linarith [hmid.2.2.2, X.radius_positive]
    have hordmem : y'.2 ∈ additiveGeomOrdDomain X G := by
      unfold additiveGeomOrdDomain
      exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
    have htarget := additiveGeomOrdDomain_subset_target X G hordmem
    have hroom : chartBoundedOrd G y'.2 ∈ X.room := htarget.1.2
    have hrbound : ∀ r : ℕ,
        ‖∑ q ∈ Finset.range (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
            (additiveSmallArgs hmodel X G y') * invClockQ hmodel X G y' ^ r *
            invClockInner X G y' ^ q‖ ≤
          ((max Y 0) ^ X.denominator * (32 / 29)) ^ r *
            (Cf * (X.formal_bound word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ)) := by
      intro r
      have heq : (∑ q ∈ Finset.range (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
            (additiveSmallArgs hmodel X G y') * invClockQ hmodel X G y' ^ r *
            invClockInner X G y' ^ q) =
          invClockQ hmodel X G y' ^ r *
          ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
            chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y'.2))
              (additiveSmallArgs hmodel X G y') * invClockInner X G y' ^ q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [heq, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ r)
        (hformal r p _ _ _ hζ hroom hq) (norm_nonneg _) (pow_nonneg hQ0 r)
    unfold additivePrefix_innerFormalKernel
    rw [norm_mul]
    exact mul_le_mul (hU _ hmid)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hrbound r))
      (norm_nonneg _) hM

end Hilbert16.AdditiveA
