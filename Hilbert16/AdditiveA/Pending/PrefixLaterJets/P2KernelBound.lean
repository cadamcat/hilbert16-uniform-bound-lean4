import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenDoubleFormalBound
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
/-! # Bounds of the doubly binned formal kernels with the actual inverse slots -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The formal cap: for a prefactor `π` of the formal data, the formal bound constant times the
outer proportion is at most `1/8`. Source: `06-additive.tex:1436–1450`. -/
private lemma doubleKernel_formal_cap (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    (X.formal_bound word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8 := by
  classical
  let G₀ := (X.formal_bound word sign n' π).choose
  have hG₀pos : 0 < G₀ := (X.formal_bound word sign n' π).choose_spec.1
  have hprop_le : propOuter X G word sign n' ≤ 1 / (8 * max 1 G₀) := by
    unfold propOuter
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem : 1 / (8 * max 1 G₀) ∈
        (X.prefactors word sign n').image
          (fun π => 1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
  have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc G₀ * propOuter X G word sign n' ≤ G₀ * (1 / (8 * max 1 G₀)) :=
        mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
    _ ≤ 1 / 8 := by
        have hM : G₀ ≤ max 1 G₀ := le_max_right _ _
        rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
        linarith

/-- The outer inverse slot is bounded by `4 / binAnchor p` on the middle room when the outer lead
log lies within `4` of `p`, because its denominator power has norm `exp (-Re outerLeadLog)` and the
denominator factor has norm at most `32/29`. Source: `06-additive.tex:1209–1230,1436–1450`. -/
private lemma doubleKernel_norm_invClockQ_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : ComplexSpace (n + k)) (p : ℤ)
    (hp : |16 * (outerLeadLog hmodel G y).re - p| ≤ 4)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G)
    (hslot : y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y) :
    ‖invClockQ hmodel X G y'‖ ≤ 4 / binAnchor p := by
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHQ m) y =
      Complex.exp (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) :=
    (additiveGeom_argument_formulas hmodel X G y).1
  have hpow : ‖y'.1 (slotHQ m) ^ X.denominator‖ = Real.exp (-(outerLeadLog hmodel G y).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * outerLeadLog hmodel G y) =
        -outerLeadLog hmodel G y := by field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  have hθ : ‖additiveThetaQ hmodel G y'‖ ≤ 3 / 32 := hmid.2.1
  have hden : (29 / 32 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y'‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + additiveThetaQ hmodel G y'‖ + ‖additiveThetaQ hmodel G y'‖ := by
      simpa using norm_sub_le (1 + additiveThetaQ hmodel G y') (additiveThetaQ hmodel G y')
    linarith
  have hinv : ‖1 + additiveThetaQ hmodel G y'‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hden
  have hnorm : ‖invClockQ hmodel X G y'‖ ≤
      Real.exp (-(outerLeadLog hmodel G y).re) * (29 / 32 : ℝ)⁻¹ := by
    unfold invClockQ
    rw [norm_mul, norm_inv, hpow]
    exact mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
  have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    calc Real.exp (1 / 4 : ℝ) ≤ 1 / (1 - 1 / 4 : ℝ) :=
          Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
  have hE : Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p ≤ 2 := by
    unfold binAnchor
    rw [← Real.exp_add]
    have hdiff : -(outerLeadLog hmodel G y).re + (p : ℝ) / 16 ≤ 1 / 4 := by
      linarith [(abs_le.mp hp).1]
    exact (Real.exp_le_exp.mpr hdiff).trans he14
  rw [le_div_iff₀ (binAnchor_pos p)]
  calc ‖invClockQ hmodel X G y'‖ * binAnchor p
      ≤ (Real.exp (-(outerLeadLog hmodel G y).re) * (29 / 32 : ℝ)⁻¹) * binAnchor p :=
        mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (Real.exp (-(outerLeadLog hmodel G y).re) * binAnchor p) * (29 / 32 : ℝ)⁻¹ := by ring
    _ ≤ 2 * (29 / 32 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hE (by norm_num)
    _ ≤ 4 := by norm_num

/-- The inner inverse slot is bounded by `4 / binAnchor p'` on the middle room when the inner lead
log lies within `4` of `p'`. Same argument as `doubleKernel_norm_invClockQ_le`, with the primary
inner clock. Source: `06-additive.tex:1209–1230,1436–1450`. -/
private lemma doubleKernel_norm_invClockInner_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (y : ComplexSpace (n + k)) (p : ℤ)
    (hp : |16 * (innerLeadLog G r₀ y).re - p| ≤ 4)
    (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hmid : y' ∈ additiveGeomMidRoom hmodel X G)
    (hslot : y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y) :
    ‖invClockInner X G y'‖ ≤ 4 / binAnchor p := by
  have hd : (X.denominator : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt X.denominator_pos)
  have harg : (additiveGeomPresentation hmodel X G).argument (slotHq m) y =
      Complex.exp (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) :=
    ((additiveGeom_argument_formulas hmodel X G y).2.2.2.2 r₀ hc).1
  have hpow : ‖y'.1 (slotHq m) ^ X.denominator‖ = Real.exp (-(innerLeadLog G r₀ y).re) := by
    rw [hslot, harg, ← Complex.exp_nat_mul]
    have heq : (X.denominator : ℂ) * (-(1 / (X.denominator : ℂ)) * innerLeadLog G r₀ y) =
        -innerLeadLog G r₀ y := by field_simp
    rw [heq, Complex.norm_exp, Complex.neg_re]
  have hθ : ‖additiveThetaInner G y'‖ ≤ 3 / 32 := hmid.2.2.1
  have hden : (29 / 32 : ℝ) ≤ ‖1 + additiveThetaInner G y'‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + additiveThetaInner G y'‖ + ‖additiveThetaInner G y'‖ := by
      simpa using norm_sub_le (1 + additiveThetaInner G y') (additiveThetaInner G y')
    linarith
  have hinv : ‖1 + additiveThetaInner G y'‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hden
  have hnorm : ‖invClockInner X G y'‖ ≤
      Real.exp (-(innerLeadLog G r₀ y).re) * (29 / 32 : ℝ)⁻¹ := by
    unfold invClockInner
    rw [norm_mul, norm_inv, hpow]
    exact mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
  have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    calc Real.exp (1 / 4 : ℝ) ≤ 1 / (1 - 1 / 4 : ℝ) :=
          Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
  have hE : Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p ≤ 2 := by
    unfold binAnchor
    rw [← Real.exp_add]
    have hdiff : -(innerLeadLog G r₀ y).re + (p : ℝ) / 16 ≤ 1 / 4 := by
      linarith [(abs_le.mp hp).1]
    exact (Real.exp_le_exp.mpr hdiff).trans he14
  rw [le_div_iff₀ (binAnchor_pos p)]
  calc ‖invClockInner X G y'‖ * binAnchor p
      ≤ (Real.exp (-(innerLeadLog G r₀ y).re) * (29 / 32 : ℝ)⁻¹) * binAnchor p :=
        mul_le_mul_of_nonneg_right hnorm (binAnchor_pos p).le
    _ = (Real.exp (-(innerLeadLog G r₀ y).re) * binAnchor p) * (29 / 32 : ℝ)⁻¹ := by ring
    _ ≤ 2 * (29 / 32 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hE (by norm_num)
    _ ≤ 4 := by norm_num

/-- The doubly binned formal kernel of bins `p, p'` is bounded on the points of the middle room whose inverse slots
`h_Q, h_q` are the actual arguments at an input `y` with `16 Re outerLeadLog y` within `4` of `p` and
`16 Re innerLeadLog y` within `4` of `p'`.

Proof sketch: `invClockQ y' = y'_{hQ}^d (1 + Θ_Q y')⁻¹` with `y'_{hQ} = argument hQ y = exp (-(1/d) outerLeadLog y)`
(`additiveGeom_argument_formulas`, `Pending/PrefixLeadJets/GeomArguments.lean:118`), so `‖y'_{hQ}^d‖ = exp (-Re outerLeadLog y)
≤ e^{1/4} / binAnchor p`; `‖(1 + Θ_Q)⁻¹‖ ≤ 32/29` on the middle room; so `‖invClockQ y'‖ ≤ 4 / binAnchor p`, and the same
for `invClockInner` with `hq`, `innerLeadLog` and `p'` (the primary clause at `hc`). The cap `G₀ · propOuter ≤ 1/8` holds
for `π ∈ X.prefactors` as in `PrefixWeightedScale.lean:2449–2476`. Then `exists_frozenDoubleFormalSum_bound`
(`PrefixColumnStructure/FrozenDoubleFormalBound.lean:24`; `‖additiveSmallArgs‖ ≤ X.radius`, `chartBoundedOrd G y'.2 ∈ X.room`
on the middle room, as in `hkernel_bd`, `PrefixWeightedScale.lean:1422`) and `exists_largePrefactorUnit_bound`
(`PrefixColumnStructure/LargePrefactorUnitBound.lean:23`); `Mk := M_U · C`. Source: `06-additive.tex:1366–1450`. -/
theorem additivePrefix_doubleFormalKernel_late_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r₀ : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r₀)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp : ℕ) :
    ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ (y : ComplexSpace (n + k)) (p p' : ℤ)
      (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
      |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 → |16 * (innerLeadLog G r₀ y).re - p'| ≤ 4 →
      y' ∈ additiveGeomMidRoom hmodel X G →
      y'.1 (slotHQ m) = (additiveGeomPresentation hmodel X G).argument (slotHQ m) y →
      y'.1 (slotHq m) = (additiveGeomPresentation hmodel X G).argument (slotHq m) y →
      ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p' (y'.1, (0, y'.2))‖ ≤ Mk := by
  classical
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Cf, hCf, hformal⟩ :=
    exists_frozenDoubleFormalSum_bound X G word sign n' π hπ
      (doubleKernel_formal_cap X G word sign n' π hπ)
  refine ⟨M * Cf, mul_nonneg hM (by linarith), ?_⟩
  intro y p p' y' hp hp' hmid hQslot hqslot
  have hy : y' ∈ additiveGeomWideRoom hmodel X G := by
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1,
      lt_of_le_of_lt hmid.2.1 (by norm_num), lt_of_le_of_lt hmid.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hmid.2.2.2 (by nlinarith [X.radius_positive])
  have hζ : ‖additiveSmallArgs hmodel X G y'‖ ≤ X.radius :=
    (show ‖additiveSmallArgs hmodel X G y'‖ < X.radius by
      simpa only [Metric.mem_ball, dist_zero_right] using hy.2.2.2).le
  have htarget := additiveGeomOrdDomain_subset_target X G hy.1
  have hQ := doubleKernel_norm_invClockQ_le hmodel X G y p hp y' hmid hQslot
  have hq := doubleKernel_norm_invClockInner_le hmodel X G r₀ hc y p' hp' y' hmid hqslot
  unfold additivePrefix_doubleFormalKernel
  rw [norm_mul]
  exact mul_le_mul (hU y' hmid) (hformal p p' _ _ _ _ hζ htarget.1.2 hQ hq) (norm_nonneg _) hM

end Hilbert16.AdditiveA
