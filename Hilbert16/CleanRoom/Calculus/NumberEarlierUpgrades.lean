import Hilbert16.Separation.Pending.UniformChildEpsilon
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.TerminalDonorOnTail
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
/-! # The earlier upgrades of one level at precisions fixed by numbers

The upgrades of the earlier zero children of a uniform prefix family (as `exists_uniform_earlier_upgrades`) are built
in the order of the children; the upgrade of a child reads the precisions and angles of the upgrades below it
(`exists_uniform_child_upgrade_explicit`). The numbers `earlierBounds f g k` bound the precision and the angle of
the upgrade of a child with `k` earlier children: they start at `1` and take at each rank the least of the previous
bound and the bound of one step, `f` for the precision and `g` for the angle. The positivity of the step uses the
positivity of the stopped rate (`stoppedShape_pos`, `weightedUpgradeRate_pos`).
Source: `03-separation.tex:901–907,1065–1116,1240–1256,1336–1427`. -/

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The angular shape factor of the stopped rate is positive. -/
theorem stoppedShape_pos {ν : ℝ} (hν : 0 < ν) :
    0 < Real.sinh (rectangleKappa Real.pi ν / 2) * Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)) := by
  have hκ := rectangleKappa_pi_pos hν
  have hκle := rectangleKappa_pi_le ν
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (rectangleKappa Real.pi ν / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc : 0 < Real.cos (rectangleKappa Real.pi ν * (Real.pi + 1 / 2)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith
    · have h1 : rectangleKappa Real.pi ν * (Real.pi + 1 / 2) ≤
          Real.pi / (4 * (Real.pi + 1)) * (Real.pi + 1 / 2) :=
        mul_le_mul_of_nonneg_right hκle (by linarith)
      have h2 : Real.pi / (4 * (Real.pi + 1)) * (Real.pi + 1 / 2) < Real.pi / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  exact mul_pos hs hc

/-- The stopped rate is positive. -/
theorem stoppedRate_pos {σ elow ν r : ℝ} (hσ : 0 < σ) (he : 0 < elow) (hν : 0 < ν) (hr : 0 < r) :
    0 < stoppedRate σ elow ν r := by
  rw [stoppedRate_eq hσ he]
  exact mul_pos (lt_min (rectangleAmplitude_pos hσ he) (by positivity)) (stoppedShape_pos hν)

/-- The precision of the upgrade from the weighted estimate is positive. -/
theorem weightedUpgradeRate_pos (m : ℕ) {σ e c N acoef Sall εs : ℝ} (hσ : 0 < σ) (he : 0 < e) (hc : 0 < c)
    (hacoef : 0 < acoef) (hSall : 0 ≤ Sall) (hεs : 0 ≤ εs) :
    0 < weightedUpgradeRate m σ e c N acoef Sall εs := by
  unfold weightedUpgradeRate upgradeRate
  have hν : 0 < min (largeSlopeSourceFactor N c (1 / 4) acoef Sall) 1 / 2 :=
    half_pos (lt_min (largeSlopeSourceFactor_pos hc (by norm_num) hacoef hSall) one_pos)
  have hsrc := sourceRatioComparison_pos c
  refine lt_min (stoppedRate_pos hσ he hν ?_) ?_
  · exact div_pos (div_pos (mul_pos (half_pos hσ) (boundedCentralSlopeFactor_pos hσ hεs he)) hsrc) two_pos
  · exact div_pos (div_pos (mul_pos (half_pos hσ) (boundedSlopeFactor_pos hσ hεs he)) hsrc) two_pos

end Hilbert16.CleanRoom
