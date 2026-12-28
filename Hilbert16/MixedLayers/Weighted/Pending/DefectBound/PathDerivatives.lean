import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.EarlyCoordinates
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.EnteringBudget
/-! # Derivatives of retained free inputs on a band room -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem append_hasDerivAt {n k : ℕ} {f : ℂ → ComplexSpace n}
    {g : ℂ → Fin k → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : ∀ l : Fin k, DifferentiableAt ℂ (fun w => g w l) z) :
    HasDerivAt (fun w => Fin.append (f w) (g w))
      (Fin.append (deriv f z) (fun l => deriv (fun w => g w l) z)) z := by
  rw [hasDerivAt_pi]
  intro j
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · have hfun : (fun w => Fin.append (f w) (g w) (Fin.castAdd k i)) = fun w => f w i := by
      ext w
      simp [Fin.append_left]
    have hval :
        Fin.append (deriv f z) (fun l => deriv (fun w => g w l) z) (Fin.castAdd k i) =
          deriv f z i := by
      simp [Fin.append_left]
    rw [hfun, hval]
    exact (hasDerivAt_pi.mp hf.hasDerivAt) i
  · have hfun : (fun w => Fin.append (f w) (g w) (Fin.natAdd n l)) = fun w => g w l := by
      ext w
      simp [Fin.append_right]
    have hval :
        Fin.append (deriv f z) (fun t => deriv (fun w => g w t) z) (Fin.natAdd n l) =
          deriv (fun w => g w l) z := by
      simp [Fin.append_right]
    rw [hfun, hval]
    exact (hg l).hasDerivAt

theorem freeDeriv_fderiv_parts {g : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt g d z) :
    fderiv ℝ (fun w => (g w).re) z Complex.I = (Complex.I * d).re ∧
      fderiv ℝ (fun w => (g w).im) z Complex.I = (Complex.I * d).im := by
  have hL : HasFDerivAt g ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) z :=
    h.hasFDerivAt.restrictScalars ℝ
  constructor
  · have hr := Complex.reCLM.hasFDerivAt.comp z hL
    rw [show (fun w => (g w).re) = Complex.reCLM ∘ g from rfl, hr.fderiv]
    simp
  · have hi := Complex.imCLM.hasFDerivAt.comp z hL
    rw [show (fun w => (g w).im) = Complex.imCLM ∘ g from rfl, hi.fderiv]
    simp

theorem freeDeriv_norm_le_parts {g : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt g d z) :
    ‖d‖ ≤ |fderiv ℝ (fun w => (g w).re) z Complex.I| +
      |fderiv ℝ (fun w => (g w).im) z Complex.I| := by
  obtain ⟨h1, h2⟩ := freeDeriv_fderiv_parts h
  rw [h1, h2]
  have hn : ‖d‖ = ‖Complex.I * d‖ := by simp
  rw [hn]
  exact Complex.norm_le_abs_re_add_abs_im (Complex.I * d)

set_option maxHeartbeats 800000 in
theorem retained_free_deriv_le {Rq : PacketRequest m n k b}
    (T : PacketTest F n b Rq) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (q : Fin k) (hjq : j ≤ F.freeNode q)
    (herr : T.geometry.error.value z.re ≤ 1 / 2)
    (hlogle : T.path.referenceLog (F.freeNode q) z.re ≤ T.path.referenceLog j z.re) :
    ‖deriv (fun ζ => Complex.exp (T.path.freeLog ζ q)) z‖ ≤
      Real.exp (T.path.referenceLog j z.re + 1 / 2) * (2 * T.geometry.constant) *
        T.path.referenceLog j z.re *
        (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
  have hz1 : (T.geometry.room sign j).start < z.re := hz.1
  have hdom : z ∈ T.path.domain := T.geometry.path_domain sign j hz
  have hfreeAn : AnalyticAt ℂ (fun ζ => T.path.freeLog ζ q) z :=
    (analyticAt_pi_iff.1 (T.path.freeLog_analytic z hdom)) q
  have hgd : HasDerivAt (fun ζ => T.path.freeLog ζ q) (deriv (fun ζ => T.path.freeLog ζ q) z) z :=
    hfreeAn.differentiableAt.hasDerivAt
  have hderiv : deriv (fun ζ => Complex.exp (T.path.freeLog ζ q)) z =
      Complex.exp (T.path.freeLog z q) * deriv (fun ζ => T.path.freeLog ζ q) z := hgd.cexp.deriv
  rw [hderiv, norm_mul, Complex.norm_exp]
  have hdetdom : z ∈ (T.geometry.determination sign j).domain := T.geometry.domain_inside sign j hz
  have hfreeEq : ∀ᶠ ζ in nhds z,
      (T.geometry.determination sign j).logarithm (F.freeNode q) ζ = T.path.freeLog ζ q :=
    Filter.eventually_of_mem ((T.geometry.determination sign j).domain_open.mem_nhds hdetdom)
      (fun ζ hζ => (T.geometry.determination sign j).free_identity ζ hζ q)
  have hre_eq : (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).re) =ᶠ[nhds z]
      (fun ζ => (T.path.freeLog ζ q).re) := hfreeEq.mono fun ζ hζ => by simp [hζ]
  have him_eq : (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).im) =ᶠ[nhds z]
      (fun ζ => (T.path.freeLog ζ q).im) := hfreeEq.mono fun ζ hζ => by simp [hζ]
  have hd : ‖deriv (fun ζ => T.path.freeLog ζ q) z‖ ≤
      |fderiv ℝ (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).re) z
        Complex.I| +
      |fderiv ℝ (fun ζ => ((T.geometry.determination sign j).logarithm (F.freeNode q) ζ).im) z
        Complex.I| := by
    rw [hre_eq.fderiv_eq, him_eq.fderiv_eq]
    exact freeDeriv_norm_le_parts hgd
  have hvre := T.geometry.vertical_real_speed sign j (F.freeNode q) z hjq hz
  have hvim := T.geometry.angular_speed sign j (F.freeNode q) z hjq hz
  have hnode1 : 1 < T.path.referenceLog (F.freeNode q) z.re :=
    T.geometry.reference_positive sign j (F.freeNode q) z.re hz1
  have hj1 : 1 < T.path.referenceLog j z.re :=
    T.geometry.reference_positive sign j j z.re hz1
  obtain ⟨-, hrhi⟩ := T.geometry.real_rate_bounds sign j (F.freeNode q) z.re hz1
  have hrate0 : 0 ≤ T.path.rate (F.freeNode q) z.re := by
    have hlow := (T.geometry.real_rate_bounds sign j (F.freeNode q) z.re hz1).1
    have hpos : 0 < T.path.referenceLog (F.freeNode q) z.re / T.geometry.constant :=
      div_pos (by linarith) T.geometry.constant_positive
    exact hpos.le.trans hlow
  have hΛ2 : ‖deriv (fun ζ => T.path.freeLog ζ q) z‖ ≤
      2 * T.path.rate (F.freeNode q) z.re := by
    have hvim_abs : |fderiv ℝ (fun w =>
        ((T.geometry.determination sign j).logarithm (F.freeNode q) w).im) z Complex.I| ≤
        (1 + T.geometry.error.value z.re) * T.path.rate (F.freeNode q) z.re := by
      have hsub := abs_le.mp hvim
      rw [abs_le]
      constructor <;> linarith
    have hε : T.geometry.error.value z.re * T.path.rate (F.freeNode q) z.re ≤
        T.path.rate (F.freeNode q) z.re / 2 := by
      have := mul_le_mul_of_nonneg_right herr hrate0
      linarith
    linarith
  have hmono : T.path.referenceLog (F.freeNode q) z.re *
      (1 + Real.log (T.path.referenceLog (F.freeNode q) z.re)) ^ T.geometry.polylogPower ≤
      T.path.referenceLog j z.re *
      (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
    have hlog0 : 0 ≤ Real.log (T.path.referenceLog (F.freeNode q) z.re) :=
      Real.log_nonneg hnode1.le
    have hlog : Real.log (T.path.referenceLog (F.freeNode q) z.re) ≤
        Real.log (T.path.referenceLog j z.re) :=
      Real.log_le_log (by linarith) hlogle
    have hbase : 1 + Real.log (T.path.referenceLog (F.freeNode q) z.re) ≤
        1 + Real.log (T.path.referenceLog j z.re) := by linarith
    have hpow := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 +
      Real.log (T.path.referenceLog (F.freeNode q) z.re)) hbase T.geometry.polylogPower
    exact mul_le_mul hlogle hpow (pow_nonneg (by linarith) _) (by linarith)
  have hrate : T.path.rate (F.freeNode q) z.re ≤ T.geometry.constant *
      T.path.referenceLog j z.re *
      (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
    calc T.path.rate (F.freeNode q) z.re
        ≤ T.geometry.constant * T.path.referenceLog (F.freeNode q) z.re *
            (1 + Real.log (T.path.referenceLog (F.freeNode q) z.re)) ^ T.geometry.polylogPower :=
          hrhi
      _ = T.geometry.constant * (T.path.referenceLog (F.freeNode q) z.re *
            (1 + Real.log (T.path.referenceLog (F.freeNode q) z.re)) ^ T.geometry.polylogPower) :=
          by ring
      _ ≤ T.geometry.constant * (T.path.referenceLog j z.re *
            (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower) :=
          mul_le_mul_of_nonneg_left hmono T.geometry.constant_positive.le
      _ = T.geometry.constant * T.path.referenceLog j z.re *
            (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by ring
  have hfz : (T.geometry.determination sign j).logarithm (F.freeNode q) z = T.path.freeLog z q :=
    (T.geometry.determination sign j).free_identity z hdetdom q
  have hreal := T.geometry.angular_real sign j (F.freeNode q) z hjq hz
  have hre : (T.path.freeLog z q).re ≤ T.path.referenceLog j z.re + 1 / 2 := by
    have hlogre : (T.path.freeLog z q).re =
        ((T.geometry.determination sign j).logarithm (F.freeNode q) z).re := by rw [hfz]
    rw [hlogre]
    have hupper := (abs_le.mp hreal).2
    linarith [hlogle, herr, hupper]
  have hexp_le : Real.exp (T.path.freeLog z q).re ≤
      Real.exp (T.path.referenceLog j z.re + 1 / 2) := Real.exp_le_exp.mpr hre
  have hmul : Real.exp (T.path.freeLog z q).re * ‖deriv (fun ζ => T.path.freeLog ζ q) z‖ ≤
      Real.exp (T.path.referenceLog j z.re + 1 / 2) *
        (2 * T.path.rate (F.freeNode q) z.re) := by
    exact mul_le_mul hexp_le hΛ2 (norm_nonneg _) (Real.exp_pos _).le
  have hrate2 : 2 * T.path.rate (F.freeNode q) z.re ≤
      (2 * T.geometry.constant) * T.path.referenceLog j z.re *
        (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by
    have h := mul_le_mul_of_nonneg_left hrate (by norm_num : (0 : ℝ) ≤ 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  calc Real.exp (T.path.freeLog z q).re * ‖deriv (fun ζ => T.path.freeLog ζ q) z‖
      ≤ Real.exp (T.path.referenceLog j z.re + 1 / 2) * (2 * T.path.rate (F.freeNode q) z.re) :=
        hmul
    _ ≤ Real.exp (T.path.referenceLog j z.re + 1 / 2) *
          ((2 * T.geometry.constant) * T.path.referenceLog j z.re *
            (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower) :=
        mul_le_mul_of_nonneg_left hrate2 (Real.exp_pos _).le
    _ = Real.exp (T.path.referenceLog j z.re + 1 / 2) * (2 * T.geometry.constant) *
          T.path.referenceLog j z.re *
          (1 + Real.log (T.path.referenceLog j z.re)) ^ T.geometry.polylogPower := by ring

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
