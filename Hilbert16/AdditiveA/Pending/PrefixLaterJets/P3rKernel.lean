import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
/-! # Holomorphy of the profile-truncated formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The monomial in the last three small arguments, written with the three coordinates explicitly. -/
private theorem chargeMonomial_chargeTail_fin3 (ζ : Fin 5 → ℂ) (κ : Fin 3 → ℕ) :
    chargeMonomial (chargeTail ζ) κ = ζ 2 ^ κ 0 * ζ 3 ^ κ 1 * ζ 4 ^ κ 2 := by
  simp [chargeMonomial, chargeTail, Fin.prod_univ_three]

/-- The charge series in the three tail arguments, with the two outer degrees `κ0, κ1` fixed, is
holomorphic on the wide room. Its terms are analytic, bounded on the wide room by a constant times
`(1/2)^|κ'|`, and summable, so the sum is analytic by `analyticOnNhd_tsum_of_bound`.
Source: `06-additive.tex:1385–1420`. -/
private theorem analyticOnNhd_tailChargeSeries_fixedOuter (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (jQ jq κ0 κ1 : ℕ) :
    let U : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
    AnalyticOnNhd ℂ
      (fun y => chargeSeries
        (fun κ' : Fin 3 → ℕ =>
          X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2))
        (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))) U := by
  intro U
  have hU : IsOpen U := by
    have hproj : Continuous
        (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage hproj
  obtain ⟨Gconst, hGpos, hfb⟩ := X.formal_bound word sign n' π
  have hr : 0 < X.radius := X.radius_positive
  have hrne : X.radius ≠ 0 := hr.ne'
  have hex : Nonempty ((Fin 3 → ℕ) ≃ ℕ) := ⟨equivFinPosNat 2⟩
  let e := (Classical.choice hex).symm
  let term : (Fin 3 → ℕ) → ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) → ℂ := fun κ' y =>
    X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2) *
      chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) κ'
  have hterm_an : ∀ κ' : Fin 3 → ℕ, AnalyticOnNhd ℂ (term κ') U := by
    intro κ' y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hbnd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
          chartBoundedOrd G z.2.2) y :=
      analyticAt_comp_of (analyticAt_proj22_local y)
        (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
    have hformal_at := analyticAt_comp_of hbnd
      (X.formal_analytic word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] _ hroom)
    have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hy.1
        (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
    have hmon : AnalyticAt ℂ
        (fun z => chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2))) κ') y := by
      simp only [chargeMonomial_chargeTail_fin3]
      exact (((analyticAt_pi_iff.mp hargs 2).pow (κ' 0)).mul
        ((analyticAt_pi_iff.mp hargs 3).pow (κ' 1))).mul
        ((analyticAt_pi_iff.mp hargs 4).pow (κ' 2))
    exact hformal_at.mul hmon
  have hsum_u : Summable (fun d : ℕ =>
      Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
        (1 / 2 : ℝ) ^ (∑ idx, e d idx)) :=
    (e.summable_iff.mpr (summable_half_pow_sum 3)).mul_left _
  have hterm_bd : ∀ d : ℕ, ∀ y ∈ U,
      ‖term (e d) y‖ ≤ Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (κ0 + κ1) * (1 / 2 : ℝ) ^ (∑ idx, e d idx) := by
    intro d y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hball : additiveSmallArgs hmodel X G (y.1, y.2.2) ∈ Metric.ball 0 X.radius := hy.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hc : ∀ j : Fin 5, ‖additiveSmallArgs hmodel X G (y.1, y.2.2) j‖ ≤ X.radius :=
      fun j => (norm_le_pi_norm _ j).trans hball.le
    have h1 := hfb jQ jq ![κ0, κ1, e d 0, e d 1, e d 2] _ hroom
    have hκ : ∑ i : Fin 5, (![κ0, κ1, e d 0, e d 1, e d 2] : Fin 5 → ℕ) i =
        κ0 + κ1 + ∑ idx, e d idx := by
      simp [Fin.sum_univ_five, Fin.sum_univ_three, add_assoc]
    rw [hκ] at h1
    have h2 : ‖chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (e d)‖ ≤
        X.radius ^ (∑ idx, e d idx) := by
      rw [chargeMonomial_chargeTail_fin3, Fin.sum_univ_three, norm_mul, norm_mul, norm_pow,
        norm_pow, norm_pow, pow_add, pow_add]
      gcongr <;> exact hc _
    calc ‖term (e d) y‖
        = ‖X.formal word sign n' π jQ jq ![κ0, κ1, e d 0, e d 1, e d 2] (chartBoundedOrd G y.2.2)‖ *
            ‖chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (e d)‖ :=
          norm_mul _ _
      _ ≤ Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (κ0 + κ1 + ∑ idx, e d idx) * X.radius ^ (∑ idx, e d idx) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (κ0 + κ1) * (1 / 2 : ℝ) ^ (∑ idx, e d idx) := by
          rw [pow_add (2 * X.radius) (κ0 + κ1) (∑ idx, e d idx)]
          have h12 : (1 / 2 : ℝ) ^ (∑ idx, e d idx) =
              X.radius ^ (∑ idx, e d idx) / (2 * X.radius) ^ (∑ idx, e d idx) := by
            rw [← div_pow]
            congr 1
            field_simp
          rw [h12]
          field_simp
  have han_nat := analyticOnNhd_tsum_of_bound hU (fun d => hterm_an (e d)) hsum_u hterm_bd
  refine han_nat.congr hU fun y _ => ?_
  unfold chargeSeries
  exact e.tsum_eq (fun κ => term κ y)

/-- The profile-truncated formal kernel of a primary inner clock is holomorphic where its small arguments lie
in the wide room.

Proof sketch: as `analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom` (`P4Kernel.lean`):
`analyticAt_largePrefactorUnit`, `analyticAt_invClockQ`, `analyticAt_invClockInner`, the small arguments by
`analyticAt_additiveSmallArgs` (`PrefixShiftsBase.lean`) and their powers; the charge series over `Fin 3 → ℕ`
of `κ' ↦ X.formal … ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2)` at `chargeTail` of the small arguments
as in the proof of `analyticOnNhd_formalSeries` (`PrefixShiftsBase.lean:2166`) with `Fin 3` in place of `Fin 5`:
termwise analytic (`X.formal_analytic`, `chartBoundedOrd` analytic), bounded by
`G^(jQ+jq+1) jQ! jq! (2 X.radius)^(-(κ0+κ1)) (1/2)^|κ'|` (`X.formal_bound`, `‖chargeTail ζ‖ ≤ ‖ζ‖ < X.radius` on
the wide room), summable (`summable_half_pow_sum 3` through an equivalence `(Fin 3 → ℕ) ≃ ℕ`), then
`analyticOnNhd_tsum_of_bound`. Source: `06-additive.tex:1385–1420`. -/
theorem analyticOnNhd_additiveInfiniteFormalKernel_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ) :
    AnalyticOnNhd ℂ (additiveInfiniteFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  have hy' : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G := hy
  unfold additiveInfiniteFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy').mul
    (Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ =>
      Finset.analyticAt_fun_sum _ fun κ0 _ => Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy'.1
      (lt_trans hy'.2.1 (by norm_num)) (lt_trans hy'.2.2.1 (by norm_num)))
  have h1 := analyticOnNhd_tailChargeSeries_fixedOuter hmodel X G word sign n' π jQ jq κ0 κ1 y hy'
  have h2 := (analyticAt_pi_iff.mp hargs 0).pow κ0
  have h3 := (analyticAt_pi_iff.mp hargs 1).pow κ1
  have h4 := (analyticAt_invClockQ hmodel X G hy').pow jQ
  have h5 := (analyticAt_invClockInner hmodel X G hy').pow jq
  exact ((((h1.mul h2).mul h3).mul h4).mul h5)

end Hilbert16.AdditiveA
