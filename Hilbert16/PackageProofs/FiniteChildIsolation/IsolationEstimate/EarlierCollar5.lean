import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar4
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_rate_exp_neg_tendsto (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    Tendsto (fun u => P.rate j u * Real.exp (-P.referenceLog j u)) atTop (𝓝 0) := by
  have hcomp := (ec_poly_exp_neg_tendsto geometry.polylogPower).comp (geometry.reference_diverges j)
  refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using hcomp.const_mul geometry.constant)
  · filter_upwards [eventually_gt_atTop geometry.commonStart] with u hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hrate := (geometry.rates_positive sign j u hstart).le
    exact mul_nonneg hrate (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop geometry.commonStart,
        (geometry.reference_diverges j).eventually_gt_atTop 1] with u hu hf
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hr := (geometry.real_rate_bounds sign j j u hstart).2
    have hexp : 0 ≤ Real.exp (-P.referenceLog j u) := (Real.exp_pos _).le
    calc P.rate j u * Real.exp (-P.referenceLog j u)
        ≤ (geometry.constant * P.referenceLog j u *
            (1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower) *
            Real.exp (-P.referenceLog j u) :=
          mul_le_mul_of_nonneg_right hr hexp
      _ = geometry.constant * (P.referenceLog j u *
            (1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower *
            Real.exp (-P.referenceLog j u)) := by ring

theorem ec_gap_rate_exp_neg_tendsto (geometry : AngularGeometry P) (sign : Bool)
    {j i : Fin m} (hij : j < i) :
    Tendsto (fun u => Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
        (P.rate j u - P.rate i u)) atTop (𝓝 0) := by
  have hgap := geometry.gap_diverges j i hij
  have hcomp := (ec_poly_exp_neg_tendsto geometry.polylogPower).comp hgap
  refine squeeze_zero' ?_ ?_ (by simpa [mul_zero] using hcomp.const_mul geometry.constant)
  · filter_upwards [eventually_gt_atTop geometry.commonStart] with u hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have horder := geometry.real_rate_order sign j j i u hstart hij
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr horder.le)
  · filter_upwards [eventually_gt_atTop geometry.commonStart, hgap.eventually_gt_atTop 1] with u hu hg
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hr := (geometry.real_gap_bounds sign j j i u hstart hij).2
    have hexp : 0 ≤ Real.exp (-(P.referenceLog j u - P.referenceLog i u)) := (Real.exp_pos _).le
    calc Real.exp (-(P.referenceLog j u - P.referenceLog i u)) * (P.rate j u - P.rate i u)
        ≤ Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
            (geometry.constant * (P.referenceLog j u - P.referenceLog i u) *
              (1 + Real.log (P.referenceLog j u - P.referenceLog i u)) ^ geometry.polylogPower) :=
          mul_le_mul_of_nonneg_left hr hexp
      _ = geometry.constant * ((P.referenceLog j u - P.referenceLog i u) *
            (1 + Real.log (P.referenceLog j u - P.referenceLog i u)) ^ geometry.polylogPower *
            Real.exp (P.referenceLog i u - P.referenceLog j u)) := by
          rw [← neg_sub (P.referenceLog j u) (P.referenceLog i u)]
          ring

theorem ec_rate_over_log_sq_tendsto (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) :
    Tendsto (fun u => P.rate j u / (P.referenceLog j u - 1) ^ 2) atTop (𝓝 0) := by
  have hcomp := (ec_log_poly_over_tendsto geometry.polylogPower).comp (geometry.reference_diverges j)
  have haux : Tendsto (fun u => geometry.constant * 4 *
      ((1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower / P.referenceLog j u))
      atTop (𝓝 0) := by
    have h := hcomp.const_mul (geometry.constant * 4)
    simpa [mul_zero] using h
  refine squeeze_zero' ?_ ?_ haux
  · filter_upwards [(geometry.reference_diverges j).eventually_gt_atTop 2,
        eventually_gt_atTop geometry.commonStart] with u hf hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hrate := (geometry.rates_positive sign j u hstart).le
    have hden : 0 < (P.referenceLog j u - 1) ^ 2 := pow_pos (by linarith) 2
    exact div_nonneg hrate hden.le
  · filter_upwards [(geometry.reference_diverges j).eventually_gt_atTop 2,
        eventually_gt_atTop geometry.commonStart] with u hf hu
    have hstart : (geometry.room sign j).start < u := by
      rwa [geometry.common_start sign j]
    have hr := (geometry.real_rate_bounds sign j j u hstart).2
    have hhalf : P.referenceLog j u / 2 ≤ P.referenceLog j u - 1 := by linarith
    have hden : (P.referenceLog j u / 2) ^ 2 ≤ (P.referenceLog j u - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hhalf 2
    have hposf : 0 < P.referenceLog j u := by linarith
    have hrate0 := (geometry.rates_positive sign j u hstart).le
    have hdiv : P.rate j u / (P.referenceLog j u - 1) ^ 2 ≤
        P.rate j u / (P.referenceLog j u / 2) ^ 2 := by
      exact div_le_div_of_nonneg_left hrate0 (by positivity) hden
    have hsq : (P.referenceLog j u / 2) ^ 2 = (P.referenceLog j u) ^ 2 / 4 := by ring
    calc P.rate j u / (P.referenceLog j u - 1) ^ 2
        ≤ P.rate j u / (P.referenceLog j u / 2) ^ 2 := hdiv
      _ = P.rate j u * 4 / (P.referenceLog j u) ^ 2 := by rw [hsq]; field_simp
      _ ≤ (geometry.constant * P.referenceLog j u *
            (1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower) * 4 /
            (P.referenceLog j u) ^ 2 := by
          gcongr
      _ = geometry.constant * 4 *
            ((1 + Real.log (P.referenceLog j u)) ^ geometry.polylogPower /
              P.referenceLog j u) := by field_simp

theorem ec_side_barrier_re_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) :
    |((geometry.determination sign j).barrier j geometry.sideWeight geometry.sidePower
        (atHeight sign u ((geometry.room sign j).side u))).re| ≤ geometry.error.value u := by
  have hgeometry := (Complex.abs_re_le_norm _).trans
    (geometry.side_approximation sign j (atHeight sign u ((geometry.room sign j).side u))
      (ec_side_height_mem_band _ hu))
  have hzero := geometry.side_equation sign j u hu
  simp only [Complex.sub_re, hzero, zero_sub, abs_neg] at hgeometry
  simpa [ec_atHeight_re] using hgeometry

theorem ec_later_gap_sum_tendsto (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    Tendsto (fun u => ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
      Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
        (P.rate j u - P.rate i u)) atTop (𝓝 0) := by
  simpa [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ.filter (fun i : Fin m => j < i))
      (fun i hi => ec_gap_rate_exp_neg_tendsto geometry sign
        (by simpa [Finset.mem_filter] using hi))

theorem ec_own_scale_re_ge (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u) (herr : geometry.error.value u ≤ 1) :
    Real.exp (P.referenceLog j u - 1) *
        Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) ≤
      ((geometry.determination sign j).scale j
        (atHeight sign u ((geometry.room sign j).side u))).re := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hη : 0 ≤ Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) :=
    (ec_cos_phase_pos geometry hz le_rfl).le
  have hscale : ((geometry.determination sign j).scale j z).re =
      Real.exp logj.re * Real.cos logj.im := by
    simp [BandDetermination.scale, Complex.exp_re, logj]
  have hcos : Real.cos logj.im =
      Real.cos (ecPhase geometry sign j j u ((geometry.room sign j).side u)) := by
    simpa [ecPhase, logj, z] using
      (ec_cos_phase geometry sign j j u ((geometry.room sign j).side u)).symm
  rw [hscale, hcos]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hη

theorem ec_side_div_le (geometry : AngularGeometry P) (sign : Bool) (j : Fin m)
    {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herr : geometry.error.value u ≤ 1) (hf : 2 < P.referenceLog j u) :
    ‖(geometry.determination sign j).scale j (atHeight sign u ((geometry.room sign j).side u)) /
        Complex.exp ((geometry.sidePower : ℂ) * Complex.log
          ((geometry.determination sign j).logarithm j
            (atHeight sign u ((geometry.room sign j).side u))))‖ ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 := by
  set z := atHeight sign u ((geometry.room sign j).side u)
  have hz : z ∈ (geometry.room sign j).domain := ec_side_height_mem_band _ hu
  set logj := (geometry.determination sign j).logarithm j z
  have hreal := geometry.angular_real sign j j z le_rfl hz
  rw [ec_atHeight_re] at hreal
  have hre_low : P.referenceLog j u - 1 ≤ logj.re := by
    linarith [(abs_le.mp hreal).1, herr]
  have hre_high : logj.re ≤ P.referenceLog j u + 1 := by
    linarith [(abs_le.mp hreal).2, herr]
  have hnorm_ge : P.referenceLog j u - 1 ≤ ‖logj‖ := by
    have habs : |logj.re| ≤ ‖logj‖ := Complex.abs_re_le_norm logj
    have hre0 : 0 ≤ logj.re := by linarith
    rw [abs_of_nonneg hre0] at habs
    exact habs.trans' hre_low
  have hbase : (1 : ℝ) ≤ P.referenceLog j u - 1 := by linarith
  have hpos : 0 < ‖logj‖ := by linarith
  have hw : ((geometry.sidePower : ℂ) * Complex.log logj).re =
      geometry.sidePower * Real.log ‖logj‖ := by
    rw [Complex.mul_re, Complex.log_re]
    simp [Complex.ofReal_re, Complex.ofReal_im]
  have hden : ‖Complex.exp ((geometry.sidePower : ℂ) * Complex.log logj)‖ =
      ‖logj‖ ^ geometry.sidePower := by
    rw [Complex.norm_exp, hw, mul_comm, ← Real.rpow_def_of_pos hpos]
  have hnum : ‖(geometry.determination sign j).scale j z‖ = Real.exp logj.re := by
    simp [BandDetermination.scale, Complex.norm_exp, logj]
  rw [norm_div, hnum, hden]
  have hexp : Real.exp logj.re ≤ Real.exp (P.referenceLog j u + 1) :=
    Real.exp_le_exp.mpr hre_high
  have hpow : (P.referenceLog j u - 1) ^ geometry.sidePower ≤ ‖logj‖ ^ geometry.sidePower :=
    Real.rpow_le_rpow (by linarith) hnorm_ge (by linarith [geometry.sidePower_lower])
  have hsq : (P.referenceLog j u - 1) ^ 2 ≤
      (P.referenceLog j u - 1) ^ geometry.sidePower := by
    rw [← Real.rpow_natCast (P.referenceLog j u - 1) 2]
    exact Real.rpow_le_rpow_of_exponent_le hbase geometry.sidePower_lower
  have hchain : (P.referenceLog j u - 1) ^ 2 ≤ ‖logj‖ ^ geometry.sidePower := hsq.trans hpow
  have hden_pos : 0 < (P.referenceLog j u - 1) ^ 2 := pow_pos (by linarith) 2
  have h1 : Real.exp logj.re / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower :=
    div_le_div_of_nonneg_right hexp (by positivity)
  have h2 : Real.exp (P.referenceLog j u + 1) / ‖logj‖ ^ geometry.sidePower ≤
      Real.exp (P.referenceLog j u + 1) / (P.referenceLog j u - 1) ^ 2 :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hchain
  exact h1.trans h2

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
