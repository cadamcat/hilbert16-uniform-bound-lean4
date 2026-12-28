import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The real part of the charge exponent at a lead fringe point -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- If the later scales have positive real parts with total at most `Re Z_i / sw`, the real part of
the charge exponent `Q − q` is at least `A₀ Re Z_i − S Re Z_i / sw − Kd`, with `S` the mass of the later
coefficients of the charge shift and `Kd` a bound of the ordinary parts of the clocks.

Proof sketch: `clockDiff_eq_chargeBaseShift_sum_local` (`PrefixValues.lean:897`) writes `Q − q` as
`Σ_u c_u Z_u + (clock1Ord − clock0Ord)`. With `chargeBaseShift_leading_local`, `Re Σ_u c_u Z_u =
A₀ Re Z_i + Σ_{u > i} c_u Re Z_u` (as `hq_re` in `OneRateLayers/Pending/LeadFringeClock.lean`), and
`c_u Re Z_u ≥ −S Re Z_u` for `u > i` (`neg_abs_le`, `Re Z_u > 0`), so the later part is at least
`−S Σ_{u>i} Re Z_u ≥ −S Re Z_i / sw` (`hsum`, `div_le_div_of_nonneg_right`). The ordinary parts are bounded on
`ball (complexify b) (4 ρ) ⊆ additiveOrdTarget X G` (`ball_four_additiveOrdRadius_subset`; second and third
clauses of `additiveOrdTarget`): take `Kd := |clockOrdinaryPart_local (G.clockExpression 0) b| +
|clockOrdinaryPart_local (G.clockExpression 1) b| + 2` and `Complex.abs_re_le_norm`.
Source: `06-additive.tex:1300–1312`. -/
theorem chargeDiff_re_lower (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ∃ Kd : ℝ, 0 ≤ Kd ∧ ∀ (sw : ℝ) (x : ComplexSpace (n + k)), 0 < sw →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (∀ l : Fin m, additiveOuterLeadNode hmodel G < l →
        0 < (flagScales (additiveChartExtension G) x l).re) →
      sw * (∑ l ∈ Finset.univ.filter (fun l : Fin m => additiveOuterLeadNode hmodel G < l),
          (flagScales (additiveChartExtension G) x l).re) ≤
        (flagScales (additiveChartExtension G) x (additiveOuterLeadNode hmodel G)).re →
      additiveOuterLeadCoeff hmodel G *
          (flagScales (additiveChartExtension G) x (additiveOuterLeadNode hmodel G)).re -
        (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then |chargeBaseShift hmodel G u| else 0) *
          (flagScales (additiveChartExtension G) x (additiveOuterLeadNode hmodel G)).re / sw - Kd ≤
        (chartClock1Val G x - chartClock0Val G x).re := by
  classical
  let i := additiveOuterLeadNode hmodel G
  let E := additiveChartExtension G
  let S : ℝ := ∑ u : Fin m, if i < u then |chargeBaseShift hmodel G u| else 0
  let Kd : ℝ := |clockOrdinaryPart_local (G.clockExpression 0) b| +
    |clockOrdinaryPart_local (G.clockExpression 1) b| + 2
  obtain ⟨hci_pos, hci_eq, hcbefore⟩ := chargeBaseShift_leading_local hmodel G
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    refine Finset.sum_nonneg fun u _ => ?_
    split_ifs <;> positivity
  refine ⟨Kd, ?_, ?_⟩
  · dsimp [Kd]
    positivity
  · intro sw x hsw hx hscales hsum
    have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
    have hx4 : complexOrdinaryPart x ∈
        Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
      Metric.ball_subset_ball (by nlinarith) hx
    have hordTarget := ball_four_additiveOrdRadius_subset X G hx4
    have hord0 : ‖chartClock0Ord G (complexOrdinaryPart x)‖ <
        |clockOrdinaryPart_local (G.clockExpression 0) b| + 1 :=
      hordTarget.2.2.1
    have hord1 : ‖chartClock1Ord G (complexOrdinaryPart x)‖ <
        |clockOrdinaryPart_local (G.clockExpression 1) b| + 1 :=
      hordTarget.2.2.2.1
    have hord_diff : -Kd ≤
        (chartClock1Ord G (complexOrdinaryPart x) -
          chartClock0Ord G (complexOrdinaryPart x)).re := by
      have hbound : |(chartClock1Ord G (complexOrdinaryPart x) -
          chartClock0Ord G (complexOrdinaryPart x)).re| ≤ Kd := by
        dsimp [Kd]
        calc
          |(chartClock1Ord G (complexOrdinaryPart x) -
              chartClock0Ord G (complexOrdinaryPart x)).re|
              ≤ ‖chartClock1Ord G (complexOrdinaryPart x) -
                  chartClock0Ord G (complexOrdinaryPart x)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖chartClock1Ord G (complexOrdinaryPart x)‖ +
                ‖chartClock0Ord G (complexOrdinaryPart x)‖ := norm_sub_le _ _
          _ ≤ (|clockOrdinaryPart_local (G.clockExpression 1) b| + 1) +
                (|clockOrdinaryPart_local (G.clockExpression 0) b| + 1) :=
              add_le_add hord1.le hord0.le
          _ = |clockOrdinaryPart_local (G.clockExpression 0) b| +
                |clockOrdinaryPart_local (G.clockExpression 1) b| + 2 := by ring
      exact (abs_le.mp hbound).1
    let zLead : ℝ := (flagScales E x i).re
    let zsum : ℝ := ∑ u ∈ Finset.univ.filter (fun u : Fin m => i < u),
      (flagScales E x u).re
    have hsum_le : sw * zsum ≤ zLead := by
      simpa [zsum, zLead, E, i] using hsum
    have hzsum_le : zsum ≤ zLead / sw := by
      apply (le_div_iff₀ hsw).2
      dsimp [zsum] at hsum_le ⊢
      nlinarith [hsum_le]
    have hS_filter : S =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m => i < u),
          |chargeBaseShift hmodel G u| := by
      dsimp [S]
      rw [← Finset.sum_filter]
    have hmass_le (u : Fin m) (hu : i < u) :
        |chargeBaseShift hmodel G u| ≤ S := by
      calc
        |chargeBaseShift hmodel G u| ≤
            ∑ v ∈ Finset.univ.filter (fun v : Fin m => i < v),
              |chargeBaseShift hmodel G v| :=
          Finset.single_le_sum (f := fun v => |chargeBaseShift hmodel G v|)
            (fun v _ => abs_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        _ = S := hS_filter.symm
    have hterm (u : Fin m)
        (hu : u ∈ Finset.univ.filter (fun v : Fin m => i < v)) :
        -S * (flagScales E x u).re ≤
          chargeBaseShift hmodel G u * (flagScales E x u).re := by
      have hui : i < u := (Finset.mem_filter.mp hu).2
      have hzu : 0 < (flagScales E x u).re := hscales u hui
      calc
        -S * (flagScales E x u).re ≤
            -|chargeBaseShift hmodel G u| * (flagScales E x u).re :=
          mul_le_mul_of_nonneg_right (neg_le_neg (hmass_le u hui)) hzu.le
        _ ≤ chargeBaseShift hmodel G u * (flagScales E x u).re :=
          mul_le_mul_of_nonneg_right (neg_abs_le _) hzu.le
    have hlater :
        -S * zsum ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin m => i < u),
            chargeBaseShift hmodel G u * (flagScales E x u).re := by
      calc
        -S * zsum =
            ∑ u ∈ Finset.univ.filter (fun u : Fin m => i < u),
              -S * (flagScales E x u).re := by
                simp only [zsum]
                rw [← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun u hu => hterm u hu
    have hlater_lower :
        -(S * (zLead / sw)) ≤
          ∑ u ∈ Finset.univ.filter (fun u : Fin m => i < u),
            chargeBaseShift hmodel G u * (flagScales E x u).re := by
      have hmul : 0 ≤ S * (zLead / sw - zsum) :=
        mul_nonneg hS_nonneg (sub_nonneg.mpr hzsum_le)
      calc
        -(S * (zLead / sw)) ≤ -S * zsum :=
          by nlinarith [hmul]
        _ ≤ _ := hlater
    have hsplit :
        (∑ u : Fin m, chargeBaseShift hmodel G u * (flagScales E x u).re) =
          chargeBaseShift hmodel G i * (flagScales E x i).re +
            ∑ u ∈ Finset.univ.filter (fun u : Fin m => i < u),
              chargeBaseShift hmodel G u * (flagScales E x u).re := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : Fin m => i < u)
        (fun u => chargeBaseShift hmodel G u * (flagScales E x u).re)
      rw [← hsplit, add_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro u hu hne
        have hnot : ¬ i < u := (Finset.mem_filter.mp hu).2
        have hui : u < i := lt_of_le_of_ne (not_lt.mp hnot) hne
        rw [hcbefore u hui, zero_mul]
      · intro hi
        exfalso
        apply hi
        simp
    have hreal_sum :
        (∑ u : Fin m, (chargeBaseShift hmodel G u : ℂ) * flagScales E x u).re =
          ∑ u : Fin m, chargeBaseShift hmodel G u * (flagScales E x u).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro u hu
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hmain :
        additiveOuterLeadCoeff hmodel G * zLead - S * zLead / sw ≤
          (∑ u : Fin m, chargeBaseShift hmodel G u * (flagScales E x u).re) := by
      rw [hsplit, hci_eq]
      dsimp only [zLead] at hlater_lower ⊢
      rw [mul_div_assoc]
      linarith [hlater_lower]
    rw [clockDiff_eq_chargeBaseShift_sum_local hmodel G x, Complex.add_re]
    dsimp only [S, Kd, i, zLead] at hmain hord_diff ⊢
    rw [hreal_sum]
    dsimp [E] at hsum_le hmain hreal_sum ⊢
    calc
      _ ≤ (∑ u : Fin m, chargeBaseShift hmodel G u *
          (flagScales (additiveChartExtension G) x u).re) - Kd :=
        sub_le_sub_right hmain Kd
      _ ≤ (∑ u : Fin m, chargeBaseShift hmodel G u *
          (flagScales (additiveChartExtension G) x u).re) +
            (chartClock1Ord G (complexOrdinaryPart x) -
              chartClock0Ord G (complexOrdinaryPart x)).re := by
        linarith [hord_diff]

end Hilbert16.AdditiveA
