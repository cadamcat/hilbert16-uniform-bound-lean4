import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The lateral equation in principal form -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/- Proof sketch. Unfold `lateralSlowProfiles`, `additiveAArguments`, `additiveAEquation`,
`passageParameters`, `principalArguments`, `principalEquation`; `additiveSlowWeight S i`
is `S.slow.exponent i` on `Fin.castAdd 1 i` and `-1` on `Fin.last` (`Fin.append_left`,
`Fin.append_right`). Slow slot `i` with `e = exponent i`: if `e < 0`, the parameter is
`χ i` and the profile `χ i * exp (e (log w - log q))` (`hw`, `hq`); if `e > 0`, it is
`χ i * exp (-e log Q) * exp (e log w) = χ i * exp (e (log w - log Q))` (`Complex.exp_add`);
`e = 0` gives `χ i` on both sides. The last slot: `δ * exp (-(log w - log q)) = δ * q / w`
(`Complex.exp_sub`, `Complex.exp_log` with `hw0`, `hq0`). The parameter block is `η`. -/
/-- With principal lateral logarithms at the endpoint value and the inner clock,
the lateral field arguments and the lateral equation at the passage
parameters are the principal ones. Source: `06-additive.tex:28–61,206–213`. -/
theorem additiveAEquation_eq_principal (G : AdditiveLateralGeometry) (upper : Bool) (q' R : ℝ)
    {q Q w δ : ℂ} (χ : ComplexSpace S.slow.count) (η : ComplexSpace S.ordinaryDimension) (v : ℂ)
    (hq0 : q ≠ 0) (hw0 : w ≠ 0) (hw : G.logarithm upper q' R w = Complex.log w)
    (hq : G.logarithm upper q' R q = Complex.log q) :
    additiveAArguments G S upper q' R (q, w, passageParameters S Q δ χ η) v =
        principalArguments S q Q w χ η v ∧
      lateralSlowProfiles G S.slow upper q' R (q, w, passageParameters S Q δ χ η)
          (Fin.last S.slow.count) = δ * q / w ∧
      additiveAEquation G S upper q' R (q, w, passageParameters S Q δ χ η) v =
        principalEquation S q Q δ χ η w v := by
  have hslow :
      (fun i : Fin S.slow.count =>
        lateralSlowProfiles G S.slow upper q' R
          (q, w, passageParameters S Q δ χ η) (Fin.castAdd 1 i)) =
        principalSlowProfiles S q Q w χ := by
    funext i
    have he : S.slow.exponent i ≠ 0 := S.slow.nonzero i
    by_cases hi : S.slow.exponent i < 0
    · have hnot : ¬ 0 < S.slow.exponent i := not_lt.mpr (le_of_lt hi)
      simp only [lateralSlowProfiles, additiveSlowWeight, passageParameters,
        principalSlowProfiles, Fin.append_left, if_pos hi, if_neg hnot]
      rw [hw, hq]
      simp only [mul_one]
    · have hpos : 0 < S.slow.exponent i :=
        lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm he)
      simp only [lateralSlowProfiles, additiveSlowWeight, passageParameters,
        principalSlowProfiles, Fin.append_left, if_neg hi, if_pos hpos]
      rw [hw]
      calc
        χ i * Complex.exp (-((S.slow.exponent i : ℚ) : ℂ) * Complex.log Q) *
            Complex.exp (((S.slow.exponent i : ℚ) : ℂ) * Complex.log w) =
            χ i * Complex.exp
              (-((S.slow.exponent i : ℚ) : ℂ) * Complex.log Q +
                ((S.slow.exponent i : ℚ) : ℂ) * Complex.log w) := by
                  calc
                    _ = χ i * (Complex.exp
                        (-((S.slow.exponent i : ℚ) : ℂ) * Complex.log Q) *
                        Complex.exp (((S.slow.exponent i : ℚ) : ℂ) * Complex.log w)) := by
                          ring
                    _ = _ := by rw [← Complex.exp_add]
        _ = χ i * Complex.exp
              (((S.slow.exponent i : ℚ) : ℂ) * (Complex.log w - Complex.log Q)) := by
                congr 2
                ring
  have hargs :
      additiveAArguments G S upper q' R
          (q, w, passageParameters S Q δ χ η) v =
        principalArguments S q Q w χ η v := by
    funext i
    induction i using Fin.addCases with
    | left i =>
        induction i using Fin.addCases with
        | left j =>
            simpa only [additiveAArguments, principalArguments, Fin.append_left] using
              congrFun hslow j
        | right j =>
            simp only [additiveAArguments, principalArguments, Fin.append_left,
              Fin.append_right]
    | right i =>
        simp only [additiveAArguments, principalArguments, passageParameters,
          Fin.append_right]
  have hlast :
      lateralSlowProfiles G S.slow upper q' R
          (q, w, passageParameters S Q δ χ η) (Fin.last S.slow.count) = δ * q / w := by
    have hlastidx : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) :=
      Fin.ext (by simp)
    rw [hlastidx]
    simp only [lateralSlowProfiles, additiveSlowWeight, passageParameters,
      Fin.append_left, Fin.append_right]
    norm_num
    rw [hw, hq]
    have hexp : Complex.exp (Complex.log q - Complex.log w) = q / w := by
      rw [Complex.exp_sub, Complex.exp_log hq0, Complex.exp_log hw0]
    calc
      δ * Complex.exp (Complex.log q - Complex.log w) = δ * (q / w) := by rw [hexp]
      _ = δ * q / w := by ring
  refine ⟨hargs, hlast, ?_⟩
  simp only [additiveAEquation, additiveAFieldValue, principalEquation, hlast, hargs]

/- Proof sketch. Per slot `j` with `e = exponent j` and reference `r = q` or `Q` (both
positive): `Complex.log (w : ℂ) - Complex.log (r : ℂ) = ((Real.log w - Real.log r : ℝ) : ℂ)`
(`Complex.ofReal_log`), so `exp (e (log w - log r)) = ((Real.exp (e (log (w / r)))) : ℂ)`
(`Real.log_div`, `Complex.ofReal_exp`), which is `Real.rpow (w / r) e`
(`Real.rpow_def_of_pos`). -/
/-- At positive real clocks and endpoint values the principal slow profiles are
the real slow profiles. Source: `06-additive.tex:28–61`. -/
theorem principalSlowProfiles_real {q Q w : ℝ} (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w)
    (χ : Space S.slow.count) :
    principalSlowProfiles S q Q w (complexify χ) = complexify (slowProfiles S.slow q Q w χ) := by
  funext j
  change ((χ j : ℝ) : ℂ) *
      Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
        (Complex.log (w : ℂ) - Complex.log (if S.slow.exponent j < 0 then (q : ℂ) else (Q : ℂ)))) =
    ((χ j *
      (if S.slow.exponent j < 0 then w / q else w / Q) ^
        (S.slow.exponent j : ℝ) : ℝ) : ℂ)
  by_cases hj : S.slow.exponent j < 0
  · simp only [if_pos hj]
    have hpow : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
        (Complex.log (w : ℂ) - Complex.log (q : ℂ))) =
        (((w / q) ^ (S.slow.exponent j : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hw.le, ← Complex.ofReal_log hq.le]
      rw [Real.rpow_def_of_pos (div_pos hw hq), Complex.ofReal_exp]
      congr 1
      rw [Real.log_div (ne_of_gt hw) (ne_of_gt hq)]
      push_cast
      ring
    rw [hpow, Complex.ofReal_mul]
  · simp only [if_neg hj]
    have hpow : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
        (Complex.log (w : ℂ) - Complex.log (Q : ℂ))) =
        (((w / Q) ^ (S.slow.exponent j : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hw.le, ← Complex.ofReal_log hQ.le]
      rw [Real.rpow_def_of_pos (div_pos hw hQ), Complex.ofReal_exp]
      congr 1
      rw [Real.log_div (ne_of_gt hw) (ne_of_gt hQ)]
      push_cast
      ring
    rw [hpow, Complex.ofReal_mul]

end Hilbert16.AdditiveA
