import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Real affine images of ordinary strip tests

An affine change, a passive projection and a zero section of the ordinary coordinates are all real
affine maps. The image of a family of strip tests under such a map is again a family of strip tests,
with a base bound and all jet bounds multiplied by the size of the matrix.
Source: `04-calculus.tex:46–57,705–711,747–786,1089–1137`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {n l k : ℕ} {b : Space n} {c : Space l} {ι : Type}

/-- A real affine map of ordinary coordinates which carries one germ point to another. -/
structure OrdinaryImage (b : Space n) (c : Space l) where
  base : Space n
  matrix : Fin n → Fin l → ℝ
  germ : ∀ i, base i + ∑ j, matrix i j * c j = b i

namespace OrdinaryImage

variable (M : OrdinaryImage b c)

def real (t : Space l) : Space n := fun i => M.base i + ∑ j, M.matrix i j * t j

def complex (z : ComplexSpace l) : ComplexSpace n :=
  fun i => (M.base i : ℂ) + ∑ j, (M.matrix i j : ℂ) * z j

/-- The size of the linear part. -/
def size : ℝ := ∑ i, ∑ j, |M.matrix i j|

theorem size_nonneg : 0 ≤ M.size := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem row_le (i : Fin n) : ∑ j, |M.matrix i j| ≤ M.size :=
  Finset.single_le_sum (f := fun i => ∑ j, |M.matrix i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem real_germ : M.real c = b := funext M.germ

theorem complex_real (t : Space l) : M.complex (fun j => (t j : ℂ)) = fun i => (M.real t i : ℂ) := by
  funext i
  simp [complex, real]

theorem complex_star (z : ComplexSpace l) : M.complex (fun j => star (z j)) = fun i => star (M.complex z i) := by
  funext i
  simp [complex]

theorem complex_continuous : Continuous M.complex := by
  unfold complex; fun_prop

theorem real_continuous : Continuous M.real := by
  unfold real; fun_prop

theorem row_bound (i : Fin n) {v : Fin l → ℂ} {r : ℝ} (hr : ∀ j, ‖v j‖ ≤ r) (r0 : 0 ≤ r) :
    ‖∑ j, (M.matrix i j : ℂ) * v j‖ ≤ M.size * r := by
  calc ‖∑ j, (M.matrix i j : ℂ) * v j‖ ≤ ∑ j, ‖(M.matrix i j : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |M.matrix i j| * r := Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
    _ = (∑ j, |M.matrix i j|) * r := by rw [Finset.sum_mul]
    _ ≤ M.size * r := mul_le_mul_of_nonneg_right (M.row_le i) r0

theorem complex_bound {z : ComplexSpace l} {r : ℝ} (hz : ‖z‖ ≤ r) : ‖M.complex z‖ ≤ ‖M.base‖ + M.size * r := by
  have r0 := (norm_nonneg z).trans hz
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg M.size_nonneg r0))).mpr fun i => ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ (M.row_bound i (fun j => (norm_le_pi_norm z j).trans hz) r0))
  rw [Complex.norm_real]
  exact norm_le_pi_norm M.base i

theorem hasDerivAt_complex {f : ℂ → ComplexSpace l} {f' : ComplexSpace l} {z : ℂ} (h : HasDerivAt f f' z) :
    HasDerivAt (fun w => M.complex (f w)) (fun i => ∑ j, (M.matrix i j : ℂ) * f' j) z := by
  rw [hasDerivAt_pi] at h ⊢
  intro i
  exact (HasDerivAt.fun_sum fun j _ => (h j).const_mul (M.matrix i j : ℂ)).const_add (M.base i : ℂ)

theorem analytic {f : ℂ → ComplexSpace l} {z : ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => M.complex (f w)) z := by
  rw [analyticAt_pi_iff] at h ⊢
  intro i
  exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (h j))

/-- Each real jet of the image of a smooth real curve. -/
theorem realJet_image {r : ℝ → Space l} (smooth : ∀ j, ContDiff ℝ ∞ fun v => (r v j : ℂ)) (i : Fin n) (a : ℕ)
    (u : ℝ) : realJet a (fun v => ((M.real (r v) i : ℝ) : ℂ)) u =
      (if a = 0 then (M.base i : ℂ) else 0) + ∑ j, (M.matrix i j : ℂ) * realJet a (fun v => (r v j : ℂ)) u := by
  have expand : (fun v => ((M.real (r v) i : ℝ) : ℂ)) =
      fun v => (M.base i : ℂ) + ∑ j, (M.matrix i j : ℂ) * (r v j : ℂ) := by
    funext v; simp [real]
  rw [expand]
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  have smoothAt (j : Fin l) : ContDiffAt ℝ a (fun v => (M.matrix i j : ℂ) * (r v j : ℂ)) u :=
    contDiffAt_const.mul ((smooth j).contDiffAt.of_le (by exact_mod_cast le_top))
  have linear : iteratedDeriv a (fun v => ∑ j, (M.matrix i j : ℂ) * (r v j : ℂ)) u =
      ∑ j, (M.matrix i j : ℂ) * iteratedDeriv a (fun v => (r v j : ℂ)) u := by
    rw [iteratedDeriv_fun_sum fun j _ => smoothAt j]
    exact Finset.sum_congr rfl fun j _ => iteratedDeriv_const_mul_field (M.matrix i j : ℂ) _
  rcases Nat.eq_zero_or_pos a with rfl | positive
  · simp
  · rw [iteratedDeriv_const_add positive, linear, if_neg positive.ne', zero_add]

end OrdinaryImage

namespace StripTests

variable (O : StripTests l c ι)

/-- The image of a family of strip tests under a real affine map, on the inner half of the strip.
Source: `04-calculus.tex:46–57,705–711,747–786`. -/
def image (M : OrdinaryImage b c) : StripTests n b ι where
  width := O.width / 2
  width_positive := half_pos O.width_positive
  value i z := M.complex (O.value i z)
  reference i t := M.real (O.reference i t)
  start := O.start
  test N i :=
    { domain := interpolationStrip (O.width / 2)
      domain_open := isOpen_lt (Complex.continuous_im.abs) continuous_const
      value := fun z => M.complex (O.value i z)
      holomorphic := fun z hz => M.analytic (O.holomorphic i z (O.half_subset hz))
      real_symmetric := fun z hz hz' => by
        have h := (O.test 0 i).real_symmetric z (by rw [O.test_domain]; exact O.half_subset hz)
          (by rw [O.test_domain]; exact O.half_subset hz')
        rw [O.test_value] at h
        change M.complex (O.value i (star z)) = _
        rw [h, M.complex_star]
      start := O.start i
      halfWidth := O.width / 2
      halfWidth_positive := half_pos O.width_positive
      forward_domain := fun z _ hz => hz
      real_reference := fun t => M.real (O.reference i t)
      real_agreement := fun t _ => by
        change M.complex (O.value i t) = _
        rw [O.real_value, M.complex_real]
      return_to_germ := by
        have h := (O.test 0 i).return_to_germ
        rw [O.test_value] at h
        have g := (M.complex_continuous.tendsto _).comp h
        rw [M.complex_real, M.real_germ] at g
        exact g
      slow_jets := fun j a positive ha => by
        have h (i' : Fin l) : Tendsto (realJet a (fun u => (O.reference i u i' : ℂ))) atTop (𝓝 0) := by
          have := (O.test N i).slow_jets i' a positive ha
          rwa [O.test_reference] at this
        have total := tendsto_finset_sum (Finset.univ : Finset (Fin l))
          fun i' _ => (h i').const_mul (M.matrix j i' : ℂ)
        simp only [mul_zero, Finset.sum_const_zero] at total
        refine total.congr fun u => ?_
        rw [M.realJet_image (O.reference_smooth i) j a u, if_neg positive.ne', zero_add] }
  test_value _ _ := rfl
  test_reference _ _ := rfl
  test_start _ _ := rfl
  test_domain _ _ := rfl
  test_width _ _ := rfl
  bound := ‖M.base‖ + (M.size + 1) * O.bound
  bound_positive := by
    have := M.size_nonneg
    have := O.bound_positive
    positivity
  value_bound i z hz := by
    refine (M.complex_bound (O.value_bound i z (O.half_subset hz))).trans ?_
    linarith [O.bound_positive]
  slope_bound i z hz := by
    have h := (O.holomorphic i z (O.half_subset hz)).differentiableAt.hasDerivAt
    rw [(M.hasDerivAt_complex h).deriv]
    refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j => ?_
    · have := M.size_nonneg
      have := O.bound_positive
      positivity
    · refine (M.row_bound j (fun i' => (norm_le_pi_norm _ i').trans (O.slope_bound i z (O.half_subset hz)))
        O.bound_positive.le).trans ?_
      linarith [O.bound_positive, norm_nonneg M.base]
  jetBound a := ‖M.base‖ + M.size * |O.jetBound a|
  jet_bound i j a u := by
    change ‖realJet a (fun v => ((M.real (O.reference i v) j : ℝ) : ℂ)) u‖ ≤ _
    rw [M.realJet_image (O.reference_smooth i) j a u]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (M.row_bound j (fun i' => (O.jet_bound i i' a u).trans (le_abs_self _)) (abs_nonneg _)))
    split
    · rw [Complex.norm_real]; exact norm_le_pi_norm M.base j
    · rw [norm_zero]; exact norm_nonneg _

/-- The image keeps small jets near the anchors. -/
theorem SlowAbout.image {O : StripTests l c ι} {anchor start : ι → ℝ} (h : O.SlowAbout anchor start)
    (M : OrdinaryImage b c) : (O.image M).SlowAbout anchor start := by
  intro L a positive
  obtain ⟨small, bound⟩ := h L a positive
  refine ⟨⟨fun u => M.size * small.value u, fun u => mul_nonneg M.size_nonneg (small.nonnegative u), by
    simpa only [mul_zero] using small.tends_zero.const_mul M.size⟩, fun i j u past near => ?_⟩
  change ‖realJet a (fun w => ((M.real (O.reference i w) j : ℝ) : ℂ)) u‖ ≤ _
  rw [M.realJet_image (O.reference_smooth i) j a u, if_neg positive.ne', zero_add]
  exact M.row_bound j (fun i' => bound i i' u past near) (small.nonnegative u)

theorem SlowAfter.image {O : StripTests l c ι} {start : ι → ℝ} (h : O.SlowAfter start) (M : OrdinaryImage b c) :
    (O.image M).SlowAfter start := by
  intro a positive
  obtain ⟨small, bound⟩ := h a positive
  refine ⟨⟨fun u => M.size * small.value u, fun u => mul_nonneg M.size_nonneg (small.nonnegative u), by
    simpa only [mul_zero] using small.tends_zero.const_mul M.size⟩, fun i j u past => ?_⟩
  change ‖realJet a (fun w => ((M.real (O.reference i w) j : ℝ) : ℂ)) u‖ ≤ _
  rw [M.realJet_image (O.reference_smooth i) j a u, if_neg positive.ne', zero_add]
  exact M.row_bound j (fun i' => bound i i' u past) (small.nonnegative u)

end StripTests

#print axioms StripTests.image
#print axioms StripTests.SlowAbout.image
#print axioms StripTests.SlowAfter.image

end Hilbert16.CleanRoom
