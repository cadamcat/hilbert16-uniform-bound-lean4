import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
/-! # Shift monomials under bounded motion of the late scales -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A tuple vanishing before a node has its first index at or after that node. -/
theorem firstIndex_ge_of_zero_before (ν : Space m) (j : Fin m)
    (hbefore : ∀ l : Fin m, l < j → ν l = 0) : j.val ≤ flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  split_ifs with hex
  · by_contra hnot
    have hlt : Nat.find hex < j.val := lt_of_not_ge hnot
    obtain ⟨hf, hne⟩ := Nat.find_spec hex
    exact hne (hbefore ⟨Nat.find hex, hf⟩ hlt)
  · exact j.isLt.le

/-- The norm of a shift is the exponential of its negative weighted real part. -/
theorem shift_norm {E : FlagChartExtension D} (ν : Space m) (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E 0 ν x‖ = Real.exp (-∑ l : Fin m, ν l * (flagScales E x l).re) := by
  unfold flagShiftFrom
  simp only [Nat.zero_le, if_true, Complex.norm_exp, Complex.neg_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem real_perturb (j : Fin m) (ν : Space m) (Z0 Z1 : Fin m → ℂ)
    (hbefore : ∀ l : Fin m, l < j → ν l = 0)
    (hmove : ∀ l : Fin m, j ≤ l → ‖Z1 l - Z0 l‖ ≤ 1) :
    |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤ ∑ l : Fin m, |ν l| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  by_cases hl : j ≤ l
  · rw [abs_mul]
    have hre : |(Z1 l).re - (Z0 l).re| ≤ ‖Z1 l - Z0 l‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (Z1 l - Z0 l)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hre.trans (hmove l hl)) (abs_nonneg (ν l))
  · simp only [hbefore l (lt_of_not_ge hl), zero_mul, abs_zero]
    exact le_rfl

/-- Unit motion of the late scales costs at most the exponential of the exponent mass. -/
theorem shift_norm_motion {E : FlagChartExtension D} (ν : Space m) (j : Fin m)
    (x0 x : ComplexSpace (n + k)) (hbefore : ∀ l : Fin m, l < j → ν l = 0)
    (hmove : ∀ l : Fin m, j ≤ l → ‖flagScales E x l - flagScales E x0 l‖ ≤ 1) :
    ‖flagShiftFrom E 0 ν x‖ ≤
      ‖flagShiftFrom E 0 ν x0‖ * Real.exp (∑ l : Fin m, |ν l|) := by
  have hp := real_perturb j ν (flagScales E x0) (flagScales E x) hbefore hmove
  have hsum : (∑ l : Fin m, ν l * ((flagScales E x l).re - (flagScales E x0 l).re)) =
      (∑ l : Fin m, ν l * (flagScales E x l).re) -
        ∑ l : Fin m, ν l * (flagScales E x0 l).re := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hsum] at hp
  rw [shift_norm, shift_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlow := (abs_le.mp hp).1
  linarith

/-- A small shift at the centre and a bounded factor keep an argument small after unit motion. -/
theorem argument_small_of_motion {E : FlagChartExtension D} (P : FlagPresentation E)
    (s : Fin P.count) (j : Fin m) (x0 x : ComplexSpace (n + k)) (K M δ : ℝ)
    (hK : 0 < K) (hmass : ∑ l : Fin m, |P.exponent s l| ≤ M)
    (hbefore : ∀ l : Fin m, l < j → P.exponent s l = 0)
    (hmove : ∀ l : Fin m, j ≤ l → ‖flagScales E x l - flagScales E x0 l‖ ≤ 1)
    (hshift : ‖flagShiftFrom E 0 (P.exponent s) x0‖ ≤ δ / (K * Real.exp M))
    (hfactor : ‖P.factor s (complexOrdinaryPart x)‖ ≤ K) :
    ‖P.argument s x‖ ≤ δ := by
  have hshiftmove : ‖flagShiftFrom E 0 (P.exponent s) x‖ ≤
      ‖flagShiftFrom E 0 (P.exponent s) x0‖ * Real.exp M :=
    (shift_norm_motion (P.exponent s) j x0 x hbefore hmove).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmass) (norm_nonneg _))
  have hpaid : ‖flagShiftFrom E 0 (P.exponent s) x0‖ * (K * Real.exp M) ≤ δ :=
    (le_div_iff₀ (mul_pos hK (Real.exp_pos M))).mp hshift
  rw [FlagPresentation.argument, norm_mul]
  calc ‖flagShiftFrom E 0 (P.exponent s) x‖ * ‖P.factor s (complexOrdinaryPart x)‖
      ≤ (‖flagShiftFrom E 0 (P.exponent s) x0‖ * Real.exp M) * K :=
        mul_le_mul hshiftmove hfactor (norm_nonneg _) (by positivity)
    _ = ‖flagShiftFrom E 0 (P.exponent s) x0‖ * (K * Real.exp M) := by ring
    _ ≤ δ := hpaid

end Hilbert16.MixedLayers.ChargeLeadTransition
