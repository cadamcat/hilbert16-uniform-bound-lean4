import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.VerticalLog
import Hilbert16.Separation.RateDefects
/-! # Derivatives of retained free inputs on angular rooms -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Holomorphy and the two angular speed bounds control retained free derivatives
without requiring a positive jet order. -/
theorem free_derivative_bound (T : ControlledPacketTests F b R ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ι) (sign : Bool) (j : Fin m) (l : Fin k) (z : ℂ),
      j ≤ F.freeNode l → z ∈ ((T.test t).geometry.room sign j).domain →
      (T.test t).geometry.error.value z.re ≤ 1 →
      (T.test t).path.referenceLog (F.freeNode l) z.re ≤ (T.test t).path.referenceLog j z.re →
      ‖deriv (fun w => Complex.exp ((T.test t).path.freeLog w l)) z‖ ≤
        Real.exp (C * (1 + (T.test t).path.referenceLog j z.re)) := by
  let M := T.commonBound
  let p := T.polylogBound
  let C := M + (p : ℝ) + 6
  have hM : 0 < M := T.commonBound_positive
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t sign j l z hjl hz herr horder
  let P := (T.test t).path
  let G := (T.test t).geometry
  let L := P.referenceLog j z.re
  let f : ℂ → ℂ := fun w => P.freeLog w l
  have hf : DifferentiableAt ℂ f z :=
    (analyticAt_pi_iff.mp (P.freeLog_analytic z (G.path_domain sign j hz)) l).differentiableAt
  have hfR := hf.restrictScalars ℝ
  have heq : f =ᶠ[nhds z] (G.determination sign j).logarithm (F.freeNode l) := by
    filter_upwards [(bandRoom_domain_isOpen (G.room sign j)).mem_nhds hz] with w hw
    exact ((G.determination sign j).free_identity w (G.domain_inside sign j hw) l).symm
  have hre_eq : (fun w => (f w).re) =ᶠ[nhds z]
      fun w => ((G.determination sign j).logarithm (F.freeNode l) w).re := heq.fun_comp Complex.re
  have him_eq : (fun w => (f w).im) =ᶠ[nhds z]
      fun w => ((G.determination sign j).logarithm (F.freeNode l) w).im := heq.fun_comp Complex.im
  let D := fderiv ℝ f z Complex.I
  have hre : fderiv ℝ (fun w => (f w).re) z Complex.I = D.re := by
    rw [show (fun w => (f w).re) = Complex.reCLM ∘ f from rfl,
      fderiv_comp z Complex.reCLM.differentiableAt hfR, Complex.reCLM.fderiv]
    rfl
  have him : fderiv ℝ (fun w => (f w).im) z Complex.I = D.im := by
    rw [show (fun w => (f w).im) = Complex.imCLM ∘ f from rfl,
      fderiv_comp z Complex.imCLM.differentiableAt hfR, Complex.imCLM.fderiv]
    rfl
  have hreal : |D.re| ≤ G.error.value z.re * P.rate (F.freeNode l) z.re := by
    rw [← hre, hre_eq.fderiv_eq]
    exact G.vertical_real_speed sign j (F.freeNode l) z hjl hz
  have himag : |D.im - P.rate (F.freeNode l) z.re| ≤ G.error.value z.re * P.rate (F.freeNode l) z.re := by
    rw [← him, him_eq.fderiv_eq]
    exact G.angular_speed sign j (F.freeNode l) z hjl hz
  have hratepos : 0 < P.rate (F.freeNode l) z.re :=
    G.rates_positive sign (F.freeNode l) z.re (by rw [G.common_start, ← G.common_start sign j]; exact hz.1)
  have hD : ‖D‖ ≤ 3 * P.rate (F.freeNode l) z.re := by
    have h1 := Complex.norm_le_abs_re_add_abs_im D
    have h2 := abs_add_le (D.im - P.rate (F.freeNode l) z.re) (P.rate (F.freeNode l) z.re)
    rw [sub_add_cancel, abs_of_pos hratepos] at h2
    have h3 := mul_le_mul_of_nonneg_right herr hratepos.le
    linarith
  have hDnorm : ‖D‖ = ‖deriv f z‖ := by
    dsimp [D]
    rw [hf.fderiv_restrictScalars ℝ]
    change ‖fderiv ℂ f z Complex.I‖ = ‖deriv f z‖
    rw [fderiv_eq_smul_deriv, norm_smul, Complex.norm_I, one_mul]
  have hL : 1 < L := G.reference_positive sign j j z.re hz.1
  have hrateorder : P.rate (F.freeNode l) z.re ≤ P.rate j z.re := by
    rcases eq_or_lt_of_le hjl with h | h
    · rw [h]
    · exact (G.real_rate_order sign j j (F.freeNode l) z.re hz.1 h).le
  have hpoly : (1 + Real.log L) ^ G.polylogPower ≤ L ^ p := by
    have hbase : 1 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL.le]
    exact (pow_le_pow_right₀ hbase (T.polylog_bound t)).trans
      (pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]) p)
  have hrate : P.rate j z.re ≤ M * L ^ (p + 1) := by
    have h := (G.real_rate_bounds sign j j z.re hz.1).2
    calc _ ≤ G.constant * L * L ^ p :=
        h.trans (mul_le_mul_of_nonneg_left hpoly (mul_nonneg G.constant_positive.le (by linarith)))
      _ ≤ M * L * L ^ p := by gcongr; exact T.geometry_bound t
      _ = M * L ^ (p + 1) := by rw [pow_succ]; ring
  have hleexp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hdf : ‖deriv f z‖ ≤ Real.exp (3 + M + ((p + 1 : ℕ) : ℝ) * L) := by
    rw [← hDnorm]
    calc _ ≤ 3 * (M * L ^ (p + 1)) :=
        hD.trans (mul_le_mul_of_nonneg_left (hrateorder.trans hrate) (by norm_num))
      _ ≤ Real.exp 3 * (Real.exp M * Real.exp L ^ (p + 1)) := by
        gcongr
        · exact hleexp 3
        · exact hleexp M
        · exact hleexp L
      _ = Real.exp (3 + M + ((p + 1 : ℕ) : ℝ) * L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfre : (f z).re ≤ L + 1 := by
    have h := G.angular_real sign j (F.freeNode l) z hjl hz
    have hfree := (G.determination sign j).free_identity z (G.domain_inside sign j hz) l
    rw [hfree] at h
    linarith [(abs_le.mp h).2]
  rw [show (fun w => Complex.exp (P.freeLog w l)) = fun w => Complex.exp (f w) from rfl,
    hf.hasDerivAt.cexp.deriv, norm_mul, Complex.norm_exp]
  calc _ ≤ Real.exp (L + 1) * Real.exp (3 + M + ((p + 1 : ℕ) : ℝ) * L) :=
      mul_le_mul (Real.exp_le_exp.mpr hfre) hdf (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (C * (1 + L)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [C]
      push_cast
      nlinarith

end Hilbert16.OneRateLayers.StableWeightedDefect
