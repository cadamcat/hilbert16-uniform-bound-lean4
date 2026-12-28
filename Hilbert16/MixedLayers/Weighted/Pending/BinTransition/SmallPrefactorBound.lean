import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# Bounds of the clock-power prefactors

On small arguments of modulus at most one whose two clock corrections are at most `1/2`, the charge argument times the
sum of the clock-power prefactors of a charge is bounded by a constant of the charge.
Source: `08-mixed.tex:105–111,529–538,691–705`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallClock_norm_mul_one_add_le {a : ℝ} (ha : 0 < a) {θ : ℂ} (hθ : ‖θ‖ ≤ 1 / 2) :
    ‖(a : ℂ) * (1 + θ)‖ ≤ 2 * a := by
  have h1 : ‖1 + θ‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) θ
    rw [norm_one] at h
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc a * ‖1 + θ‖ ≤ a * 2 := mul_le_mul_of_nonneg_left h1 ha.le
    _ = 2 * a := by ring

private theorem smallClock_norm_inv_le {a : ℝ} (ha : 0 < a) {θ : ℂ} (hθ : ‖θ‖ ≤ 1 / 2) :
    ‖((a : ℂ) * (1 + θ))⁻¹‖ ≤ 2 / a := by
  have hlow : 1 / 2 ≤ ‖1 + θ‖ := by
    have h := norm_sub_le (1 + θ) θ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hpos : 0 < a * ‖1 + θ‖ := mul_pos ha (by linarith)
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_eq_one_div,
    div_le_div_iff₀ hpos ha]
  nlinarith [mul_le_mul_of_nonneg_left hlow ha.le]

private theorem smallClock_slot_norm_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {z : Fin (Fintype.card (FastSlotIndex g)) → ℂ} (hz : ∀ t, ‖z t‖ ≤ 1) (s : FastSlot m) (hs : s.Valid g) :
    ‖fastSlotAt g z s hs‖ ≤ 1 :=
  hz _

private theorem smallClockPrefactor_norm_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (l : ℕ) {z : Fin (Fintype.card (FastSlotIndex g)) → ℂ} (hz : ∀ t, ‖z t‖ ≤ 1)
    (h0 : ‖smallTheta g 0 z‖ ≤ 1 / 2) (h1 : ‖smallTheta g (otherMixedClock 0) z‖ ≤ 1 / 2) :
    ‖smallClockPrefactor g ν l z‖ ≤
      (1 + 2 * g.leadingCoeff 0) ^ (l + mixedSmallInverseShift S ν) *
        (1 + 2 / g.leadingCoeff (otherMixedClock 0)) ^ mixedSmallInverseShift S ν := by
  have hA0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hA1 : 0 < g.leadingCoeff (otherMixedClock 0) := g.leading_pos _
  have hB : 0 ≤ 1 + 2 * g.leadingCoeff 0 := by linarith
  have hC : 0 ≤ 1 + 2 / g.leadingCoeff (otherMixedClock 0) := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA1.le
    linarith
  have hX : ‖(g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z)‖ ^ (l + mixedSmallInverseShift S ν) ≤
      (1 + 2 * g.leadingCoeff 0) ^ (l + mixedSmallInverseShift S ν) :=
    pow_le_pow_left₀ (norm_nonneg _) ((smallClock_norm_mul_one_add_le hA0 h0).trans (by linarith)) _
  have hY : ‖fastSlotAt g z (.leadInverse 0) trivial‖ ^
      (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (smallClock_slot_norm_le g hz _ _)
  have hW : ‖((g.leadingCoeff (otherMixedClock 0) : ℂ) * (1 + smallTheta g (otherMixedClock 0) z))⁻¹ *
      fastSlotAt g z (.leadInverse (otherMixedClock 0)) trivial‖ ^ mixedSmallInverseShift S ν ≤
      (1 + 2 / g.leadingCoeff (otherMixedClock 0)) ^ mixedSmallInverseShift S ν := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [norm_mul]
    calc _ ≤ 2 / g.leadingCoeff (otherMixedClock 0) * 1 :=
          mul_le_mul (smallClock_norm_inv_le hA1 h1) (smallClock_slot_norm_le g hz _ _) (norm_nonneg _)
            (div_nonneg (by norm_num) hA1.le)
      _ ≤ 1 + 2 / g.leadingCoeff (otherMixedClock 0) := by linarith
  unfold smallClockPrefactor
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc _ ≤ (1 + 2 * g.leadingCoeff 0) ^ (l + mixedSmallInverseShift S ν) * 1 *
        (1 + 2 / g.leadingCoeff (otherMixedClock 0)) ^ mixedSmallInverseShift S ν :=
        mul_le_mul (mul_le_mul hX hY (pow_nonneg (norm_nonneg _) _) (pow_nonneg hB _)) hW
          (pow_nonneg (norm_nonneg _) _) (mul_nonneg (pow_nonneg hB _) zero_le_one)
    _ = _ := by ring

/-- The charge argument times the clock-power prefactors is bounded on small arguments of modulus at most one with
clock corrections at most `1/2`.

Proof sketch. `smallChargeFactor g ν z` is `1` or the charge slot (`Weighted/SmallPresentation.lean:68`), of modulus
`≤ 1`. `smallClockPrefactor g ν l z` (`SmallPresentation.lean:76`, dominant clock `0`, other clock `1`) is
`(A₀ (1 + θ₀))^(l+s) · (leadInverse 0)^(P-(l+s)) · ((A₁ (1 + θ₁))⁻¹ · leadInverse 1)^s` with `A_c = g.leadingCoeff c > 0`
(`g.leading_pos`), `θ_c = smallTheta g c z`, `‖θ_c‖ ≤ 1/2` and the slots at most one: so `‖A₀ (1 + θ₀)‖ ≤ 2 A₀`,
`‖(A₁ (1 + θ₁))⁻¹‖ ≤ 2 / A₁` (`‖1 + θ₁‖ ≥ 1/2`), and the prefactor is at most `(1 + 2 A₀)^(l+s) (1 + 2/A₁)^s`
(`norm_pow`, `pow_le_pow_left₀`, powers of numbers `≤ 1` are `≤ 1`). Take
`Kp := ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), (1 + 2 A₀)^(l+s) (1 + 2/A₁)^s` with
`s = mixedSmallInverseShift S ν`. Source: `08-mixed.tex:105–111,529–538,691–705`. -/
theorem smallBin_clockPrefactor_sum_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) :
    ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ z : Fin (Fintype.card (FastSlotIndex g)) → ℂ,
      (∀ t, ‖z t‖ ≤ 1) → ‖smallTheta g 0 z‖ ≤ 1 / 2 → ‖smallTheta g 1 z‖ ≤ 1 / 2 →
        ‖smallChargeFactor g ν z‖ *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z‖ ≤ Kp := by
  have hA0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hA1 : 0 < g.leadingCoeff (otherMixedClock 0) := g.leading_pos _
  have hB : 0 ≤ 1 + 2 * g.leadingCoeff 0 := by linarith
  have hC : 0 ≤ 1 + 2 / g.leadingCoeff (otherMixedClock 0) := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA1.le
    linarith
  have hoc : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
  refine ⟨∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
    (1 + 2 * g.leadingCoeff 0) ^ (l + mixedSmallInverseShift S ν) *
      (1 + 2 / g.leadingCoeff (otherMixedClock 0)) ^ mixedSmallInverseShift S ν, ?_, ?_⟩
  · exact Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hB _) (pow_nonneg hC _)
  · intro z hz h0 h1
    have h1' : ‖smallTheta g (otherMixedClock 0) z‖ ≤ 1 / 2 := by
      rw [hoc]
      exact h1
    have hc : ‖smallChargeFactor g ν z‖ ≤ 1 := by
      unfold smallChargeFactor
      split_ifs
      · simp
      · exact smallClock_slot_norm_le g hz _ _
    refine (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun l _ => norm_nonneg _)).trans ?_
    rw [one_mul]
    exact Finset.sum_le_sum fun l _ => smallClockPrefactor_norm_le g ν l hz h0 h1'

end Hilbert16.MixedLayers
