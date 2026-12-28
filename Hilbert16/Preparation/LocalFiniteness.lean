import Mathlib.Analysis.Analytic.ChangeOrigin
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Refinement
import Hilbert16.Preparation.Statements
/-!
# Local isolated-zero finiteness from analytic cell refinement

An affine rescaling puts a closed cube inside a neighborhood of analyticity.
Isolated zeros transfer through the inverse affine map, so finiteness on that
cube gives local finiteness at the original point.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology

/-- Analytic cell refinement implies local finiteness of isolated zeros of finite analytic systems. -/
theorem AnalyticCellRefinement.localIsolatedZeroFiniteness
    (h : AnalyticCellRefinement) : LocalIsolatedZeroFiniteness := by
  intro n m F a hF
  obtain ⟨R, hR, hFa⟩ := hF.exists_ball_analyticOnNhd
  let c : ℝ := R / 2
  have hc : 0 < c := half_pos hR
  let T : Space n → Space n := fun x => a + c • x
  let Q : Space n → Space n := fun y => c⁻¹ • (y - a)
  have hTQ (y : Space n) : T (Q y) = y := by
    simp [T, Q, smul_smul, hc.ne']
  have hQT (x : Space n) : Q (T x) = x := by
    simp [T, Q, smul_smul, hc.ne']
  have hTa (x : Space n) : AnalyticAt ℝ T x :=
    (analyticAt_const (v := a)).add
      ((analyticAt_const (v := c)).smul analyticAt_id)
  have hcubeNorm (x : Space n) (hx : x ∈ argumentCube n) : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)).mpr
    intro j
    simpa only [Real.norm_eq_abs] using hx j
  have hTcube (x : Space n) (hx : x ∈ argumentCube n) : T x ∈ Metric.ball a R := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [T]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖x‖ ≤ c * 1 := mul_le_mul_of_nonneg_left (hcubeNorm x hx) hc.le
      _ = c := mul_one c
      _ < R := half_lt_self hR
  let G : Space n → Space m := fun x => F (T x)
  have hG : AnalyticOnNhd ℝ G (argumentCube n) := by
    intro x hx
    exact (hFa _ (hTcube x hx)).comp (hTa x)
  have hQcube (y : Space n) (hy : y ∈ Metric.ball a c) : Q y ∈ argumentCube n := by
    have hnorm : ‖Q y‖ < 1 := by
      dsimp only [Q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_div]
      apply (div_lt_one hc).mpr
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    intro j
    have hbound : ‖Q y j‖ ≤ 1 := (norm_le_pi_norm (Q y) j).trans hnorm.le
    simpa only [Real.norm_eq_abs] using hbound
  have hisoQ (y : Space n) (hy : IsIsolatedZeroWithin F univ y) :
      IsIsolatedZeroWithin G univ (Q y) := by
    obtain ⟨_, hFy, U, hU, hiso⟩ := hy
    have hU' : U ∈ 𝓝 (T (Q y)) := by
      rw [hTQ]
      exact hU
    refine ⟨mem_univ _, ?_, T ⁻¹' U,
      (hTa (Q y)).continuousAt.preimage_mem_nhds hU', ?_⟩
    · change F (T (Q y)) = 0
      rw [hTQ]
      exact hFy
    · intro z hz _ hGz
      have he : T z = y := hiso (T z) hz (mem_univ _) hGz
      have he' := congrArg Q he
      simpa only [hQT] using he'
  have hfin := (h.finite_restrictedIsolatedZeros G hG).image T
  refine ⟨c, hc, hfin.subset ?_⟩
  rintro y ⟨hy, hiso⟩
  exact ⟨Q y, ⟨hQcube y hy, hisoQ y hiso⟩, hTQ y⟩

/-- Analytic cell refinement excludes accumulating isolated zeros in retained open domains. -/
theorem AnalyticCellRefinement.analyticExtensionNoAccumulation
    (h : AnalyticCellRefinement) : AnalyticExtensionNoAccumulation :=
  analyticExtensionNoAccumulation_of_localIsolatedZeroFiniteness h.localIsolatedZeroFiniteness

end Hilbert16.Preparation
