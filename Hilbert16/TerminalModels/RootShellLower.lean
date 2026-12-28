import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.RootShellBoxes
/-! # Lower bounds for factors on state shells around a simple root

When a factor vanishes at a genuine root `ρX` and its derivative keeps a
lower bound on a ball about a chart center `ρc`, a state `z` on a shell
`σ ≤ |z - ρc| ≤ 2σ` keeps a lower bound proportional to `σ`, provided the
root is within `σ/4` of the center. The root proximity itself bootstraps
from an a priori bound (putting the root segment inside the controlled
ball) and a small factor value at the center.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Mean value lower bound: a derivative lower bound on an interval gives a
lower bound on the image distance. -/
theorem mvt_abs_lower_bound {g : ℝ → ℝ} {a b m : ℝ}
    (hcont : ContinuousOn g (uIcc a b))
    (hdiff : DifferentiableOn ℝ g (interior (uIcc a b)))
    (hderiv : ∀ w ∈ interior (uIcc a b), m ≤ |deriv g w|) :
    m * |b - a| ≤ |g b - g a| := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [uIcc_of_le hlt.le] at hcont hdiff hderiv
    rw [interior_Icc] at hdiff hderiv
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
    have hξm := hderiv ξ hξ
    have hba : (0 : ℝ) < b - a := sub_pos.mpr hlt
    have heq : g b - g a = deriv g ξ * (b - a) := by
      rw [hslope]
      field_simp
    rw [heq, abs_mul, abs_of_pos hba]
    exact mul_le_mul_of_nonneg_right hξm hba.le
  · rw [uIcc_of_ge hgt.le] at hcont hdiff hderiv
    rw [interior_Icc] at hdiff hderiv
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hgt hcont hdiff
    have hξm := hderiv ξ hξ
    have hab : (0 : ℝ) < a - b := sub_pos.mpr hgt
    have heq : g b - g a = -(deriv g ξ * (a - b)) := by
      rw [hslope]
      field_simp
      ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hab, abs_sub_comm b a, abs_of_pos hab]
    exact mul_le_mul_of_nonneg_right hξm hab.le

/-- The factor as a function of the state is differentiable wherever its
complex arguments stay inside the field domain. -/
theorem factor_value_differentiableOn_state {k n : ℕ}
    (F : BoundedAnalyticField (k + n + 1)) (β : Space k) (X : Space n)
    {s : Set ℝ} (hmem : ∀ w ∈ s, complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w)) ∈ F.domain) :
    DifferentiableOn ℝ (fun w => F.realValue (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w))) s := by
  intro w hw
  have hline : DifferentiableAt ℝ (fun w : ℝ => complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w))) w := by
    refine differentiableAt_pi.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [complexify, Fin.append_left]
        exact differentiableAt_const _
      · simp only [complexify, Fin.append_left, Fin.append_right]
        exact differentiableAt_const _
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [complexify, Fin.append_right]
      exact Complex.ofRealCLM.differentiableAt.comp w differentiableAt_id
  have hanal : AnalyticAt ℂ F.value (complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w))) :=
    F.analytic _ (hmem w hw)
  have hval : DifferentiableAt ℂ F.value (complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w))) :=
    hanal.differentiableAt
  have hre : DifferentiableAt ℝ (fun z : ℂ => z.re) (F.value (complexify
      (Fin.append (Fin.append β X) (fun _ : Fin 1 => w)))) :=
    Complex.reCLM.differentiableAt
  have hcomp := hre.comp w ((hval.restrictScalars ℝ).comp w hline)
  exact hcomp.differentiableWithinAt

/-- The factor as a function of the state is continuous wherever its complex
arguments stay inside the field domain. -/
theorem factor_value_continuousOn_state {k n : ℕ}
    (F : BoundedAnalyticField (k + n + 1)) (β : Space k) (X : Space n)
    {s : Set ℝ} (hmem : ∀ w ∈ s, complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w)) ∈ F.domain) :
    ContinuousOn (fun w => F.realValue (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w))) s :=
  (factor_value_differentiableOn_state F β X hmem).continuousOn

/-- A closed real segment whose endpoints lie in a ball stays inside it. -/
theorem uIcc_subset_ball_of_mem {ρc R : ℝ} {u v : ℝ}
    (hu : u ∈ Metric.ball ρc R) (hv : v ∈ Metric.ball ρc R) :
    uIcc u v ⊆ Metric.ball ρc R := by
  have hconv : Convex ℝ (Metric.ball ρc R) := convex_ball ρc R
  intro w hw
  rcases le_total u v with hle | hle
  · rw [uIcc_of_le hle] at hw
    have hseg : w ∈ segment ℝ u v := by
      rw [segment_eq_Icc hle]
      exact hw
    exact hconv.segment_subset hu hv hseg
  · rw [uIcc_of_ge hle] at hw
    have hseg : w ∈ segment ℝ v u := by
      rw [segment_eq_Icc hle]
      exact hw
    exact hconv.segment_subset hv hu hseg

/-- Root proximity bootstrap: a small factor value at the center and a
derivative lower bound on a ball containing the root a priori give a refined
root bound. -/
theorem root_proximity_of_center_bound {k n : ℕ}
    (F : BoundedAnalyticField (k + n + 1)) (β : Space k) (X : Space n)
    (ρX ρc R : ℝ) {c bound : ℝ} (hc : 0 < c)
    (hzero : F.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => ρX)) = 0)
    (hmem : ∀ w ∈ Metric.ball ρc R, complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w)) ∈ F.domain)
    (hderiv : ∀ w ∈ Metric.ball ρc R, c / 2 ≤ |deriv (fun w =>
      F.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => w))) w|)
    (hprior : ρX ∈ Metric.ball ρc R)
    (hcenter : |F.realValue (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => ρc))| ≤ bound) :
    |ρX - ρc| ≤ 2 * bound / c := by
  have hsub : uIcc ρX ρc ⊆ Metric.ball ρc R :=
    uIcc_subset_ball_of_mem hprior (mem_ball_self (by
      have := pos_of_mem_ball hprior
      linarith))
  have hmem' : ∀ w ∈ uIcc ρX ρc, complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w)) ∈ F.domain :=
    fun w hw => hmem w (hsub hw)
  have hbound := mvt_abs_lower_bound (m := c / 2)
    (factor_value_continuousOn_state F β X hmem')
    ((factor_value_differentiableOn_state F β X hmem').mono interior_subset)
    (fun w hw => hderiv w (hsub (interior_subset hw)))
  rw [hzero, sub_zero, abs_sub_comm _ ρX] at hbound
  have hX : c / 2 * |ρX - ρc| ≤ bound := hbound.trans hcenter
  rw [le_div_iff₀ hc]
  nlinarith [hX, hc, abs_nonneg (ρX - ρc)]

/-- Shell lower bound: on a shell `σ ≤ |z - ρc| ≤ 2σ` about the chart center,
with the genuine root within `σ/4` of the center and the derivative margin on
the `3σ` ball, the factor keeps margin `cσ/4`. -/
theorem shell_factor_lower_bound {k n : ℕ}
    (F : BoundedAnalyticField (k + n + 1)) (β : Space k) (X : Space n)
    (ρX ρc z σ : ℝ) {c : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (hzero : F.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => ρX)) = 0)
    (hmem : ∀ w ∈ Metric.ball ρc (3 * σ), complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w)) ∈ F.domain)
    (hderiv : ∀ w ∈ Metric.ball ρc (3 * σ), c / 2 ≤ |deriv (fun w =>
      F.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => w))) w|)
    (hprox : |ρX - ρc| ≤ σ / 4)
    (hlo : σ ≤ |z - ρc|) (hhi : |z - ρc| ≤ 2 * σ) :
    c * σ / 4 ≤ |F.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => z))| := by
  have hρX : ρX ∈ Metric.ball ρc (3 * σ) := by
    rw [mem_ball, dist_eq_norm, Real.norm_eq_abs]
    linarith
  have hz : z ∈ Metric.ball ρc (3 * σ) := by
    rw [mem_ball, dist_eq_norm, Real.norm_eq_abs]
    linarith
  have hsub : uIcc ρX z ⊆ Metric.ball ρc (3 * σ) :=
    uIcc_subset_ball_of_mem hρX hz
  have hmem' : ∀ w ∈ uIcc ρX z, complexify (Fin.append (Fin.append β X)
      (fun _ : Fin 1 => w)) ∈ F.domain :=
    fun w hw => hmem w (hsub hw)
  have hbound := mvt_abs_lower_bound (m := c / 2)
    (factor_value_continuousOn_state F β X hmem')
    ((factor_value_differentiableOn_state F β X hmem').mono interior_subset)
    (fun w hw => hderiv w (hsub (interior_subset hw)))
  rw [hzero, sub_zero] at hbound
  have hdist : 3 * σ / 4 ≤ |z - ρX| := by
    -- |z - ρX| ≥ |z - ρc| - |ρX - ρc|
    have htri : |z - ρc| ≤ |z - ρX| + |ρX - ρc| := by
      have h : (z - ρc : ℝ) = (z - ρX) + (ρX - ρc) := by ring
      rw [h]
      have h2 := norm_add_le (z - ρX) (ρX - ρc)
      simpa [Real.norm_eq_abs] using h2
    linarith
  calc c * σ / 4 ≤ c / 2 * |z - ρX| := by nlinarith [abs_nonneg (z - ρX)]
    _ ≤ |F.realValue (Fin.append (Fin.append β X) (fun _ : Fin 1 => z))| := hbound

/-- Factor arguments near admitted arguments stay inside the doubled ball:
room for baseline and nearby-state arguments from room at realized ones. -/
theorem factor_args_mem_double_ball {a r : ℕ} (f : ScalarFactor a r)
    (p : Space a) (X X' : Space r) (z z' : ℝ)
    (hroom : complexify (f.arguments p X z) ∈ ball f.center f.radius)
    (hclose : dist (complexify (f.arguments p X' z')) (complexify (f.arguments p X z)) ≤
      f.radius) :
    complexify (f.arguments p X' z') ∈ ball f.center (2 * f.radius) := by
  have hroom' : dist (complexify (f.arguments p X z)) f.center < f.radius := hroom
  have h := dist_triangle (complexify (f.arguments p X' z'))
    (complexify (f.arguments p X z)) f.center
  show dist (complexify (f.arguments p X' z')) f.center < 2 * f.radius
  linarith [h, hclose, hroom']

end Hilbert16.TerminalModels
