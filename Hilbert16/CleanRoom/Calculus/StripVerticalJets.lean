import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Vertical jets of strip tests

On the inner half of the strip the derivatives of the tests have Cauchy bounds from the common bound of their values,
so their vertical jets follow the Taylor polynomials of their real references, with one constant for the family.
Source: `04-calculus.tex:46–57,729–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {n : ℕ} {b : Space n} {ι : Type}

namespace StripTests

variable (O : StripTests n b ι)

/-- A closed disc of half the width about a point of the inner half of the strip lies in the strip. -/
theorem closedBall_subset {z : ℂ} (hz : |z.im| < O.width / 2) :
    closedBall z (O.width / 2) ⊆ interpolationStrip O.width := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im] at h1
  have h2 := abs_sub_abs_le_abs_sub w.im z.im
  change |w.im| < O.width
  linarith

/-- Cauchy bounds of the derivatives of the tests on the inner half of the strip. -/
theorem iteratedDeriv_le (i : ι) (l : Fin n) (r : ℕ) {z : ℂ} (hz : |z.im| < O.width / 2) :
    ‖iteratedDeriv r (fun w => O.value i w l) z‖ ≤ (r.factorial : ℝ) * O.bound / (O.width / 2) ^ r := by
  have R0 : 0 < O.width / 2 := half_pos O.width_positive
  have inside := O.closedBall_subset hz
  have diff : DifferentiableOn ℂ (fun w => O.value i w l) (interpolationStrip O.width) :=
    differentiableOn_pi.mp (O.holomorphic i).differentiableOn l
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r R0 (diff.diffContOnCl_ball inside)
    fun w hw => ?_
  exact (norm_le_pi_norm (O.value i w) l).trans (O.value_bound i w (inside (sphere_subset_closedBall hw)))

/-- The vertical jets of the tests follow the Taylor polynomials of their real references on the inner half of the
strip, with one constant. Source: `04-calculus.tex:46–57,729–786`. -/
theorem vertical_taylor (J : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i l (x v : ℝ), |v| < O.width / 2 → ∀ e ≤ J,
      ‖realJet e (fun w : ℝ => O.value i ((x : ℂ) + Complex.I * w) l) v -
        realJet e (realTaylor J (fun t => (O.reference i t l : ℂ)) x) v‖ ≤ D * |v| ^ (J + 1 - e) := by
  have R0 : 0 < O.width / 2 := half_pos O.width_positive
  refine ⟨((J + 1).factorial : ℝ) * O.bound / (O.width / 2) ^ (J + 1),
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) O.bound_positive.le) (pow_nonneg R0.le _),
    fun i l x v small e he => ?_⟩
  have diff : DifferentiableOn ℂ (fun w => O.value i w l) (interpolationStrip O.width) :=
    differentiableOn_pi.mp (O.holomorphic i).differentiableOn l
  have segment (t : ℝ) (ht : t ∈ uIcc 0 v) : |((x : ℂ) + Complex.I * t).im| < O.width / 2 := by
    have bound : |t| ≤ |v| := by
      rcases le_total 0 v with hv | hv
      · rw [uIcc_of_le hv] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hv]
        exact ht.2
      · rw [uIcc_of_ge hv] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hv]
        linarith [ht.1]
    simpa using bound.trans_lt small
  have real : (fun t : ℝ => (O.reference i t l : ℂ)) =ᶠ[𝓝 x] fun w : ℝ => O.value i (w : ℂ) l :=
    Eventually.of_forall fun t => by
      show (O.reference i t l : ℂ) = O.value i (t : ℂ) l
      rw [O.real_value i t]
  have stripOpen : IsOpen (interpolationStrip O.width) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have half : O.width / 2 < O.width := half_lt_self O.width_positive
  exact holomorphic_taylor_comparison stripOpen diff real J
    (fun t ht => show |((x : ℂ) + Complex.I * t).im| < O.width from (segment t ht).trans half)
    (fun t ht => O.iteratedDeriv_le i l (J + 1) (segment t ht)) e he

end StripTests

end Hilbert16.CleanRoom
