import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.SourceRatios.RealRateIdentities
/-!
# Real Taylor errors at the first retained child

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Once all earlier coefficients vanish, every extra child-rate factor
is bounded by the first retained child's rate, even across skipped indices. -/
theorem dependent_rate_power_sum_le_first_child {i : ι} {r child : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hbudget : (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
      (A.test i).path.rate l u) ≤ 6 * (A.test i).path.rate r u) (s : ℕ) :
    (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
      (A.test i).path.rate l u ^ (s + 1)) ≤
      6 * (A.test i).path.rate r u * (A.test i).path.rate child u ^ s := by
  have hroom : ((A.test i).geometry.room true child).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hchildRate := (A.test i).geometry.rates_positive true child u hroom
  calc
    _ ≤ ∑ l, (|F.coefficient r l| * (A.test i).path.scale l u *
        (A.test i).path.rate l u) * (A.test i).path.rate child u ^ s := by
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l < child
      · simp only [hbefore l hl, abs_zero, zero_mul, le_refl]
      · have hcl : child ≤ l := le_of_not_gt hl
        have hrate := (A.test i).geometry.rates_positive true l u
          (by rwa [(A.test i).geometry.common_start])
        have horder : (A.test i).path.rate l u ≤ (A.test i).path.rate child u := by
          rcases eq_or_lt_of_le hcl with rfl | hlt
          · exact le_rfl
          · exact ((A.test i).geometry.real_rate_order true child child l u hroom hlt).le
        calc
          _ = (|F.coefficient r l| * (A.test i).path.scale l u *
              (A.test i).path.rate l u) * (A.test i).path.rate l u ^ s := by
            rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hrate.le horder s)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hrate.le)
    _ = (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
        (A.test i).path.rate l u) * (A.test i).path.rate child u ^ s := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (pow_nonneg hchildRate.le s)

/-- Imaginary linear child terms cancel in the exact real triangular
equation, leaving the two weighted Taylor budgets and the actual background. -/
theorem abs_band_dependent_log_real_error_le_of_scale_bounds
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ}
    (hr : r ∉ Set.range F.freeNode)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) {K ε B : ℝ}
    (hbackground : |(((A.test i).geometry.determination sign j).background z r).re -
      (A.test i).path.referenceBackground z.re r| ≤ B)
    (hscale : ∀ l, child ≤ l →
      ‖((A.test i).geometry.determination sign j).scale l z -
          ((A.test i).path.scale l z.re : ℂ) - Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)‖ ≤
        K * z.im ^ 2 * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re ^ 2 +
          ε * |z.im| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) :
    |(((A.test i).geometry.determination sign j).logarithm r z).re -
        (A.test i).path.referenceLog r z.re| ≤
      K * z.im ^ 2 * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re ^ 2) +
      ε * |z.im| * (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
        (A.test i).path.rate l z.re) + B := by
  classical
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let e : Fin m → ℝ := fun l => (D.scale l z).re - P.scale l z.re
  have hterms (l : Fin m) : |F.coefficient r l * e l| ≤
      K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
        ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) := by
    by_cases hl : l < child
    · simp only [hbefore l hl, zero_mul, abs_zero, mul_zero, add_zero, le_refl]
    · have hraw := hscale l (le_of_not_gt hl)
      have hreal : |e l| ≤ K * z.im ^ 2 * P.scale l z.re * P.rate l z.re ^ 2 +
          ε * |z.im| * P.scale l z.re * P.rate l z.re := by
        simpa [e] using (Complex.abs_re_le_norm _).trans hraw
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hreal (abs_nonneg _)).trans_eq (by ring)
  have heq : (D.logarithm r z).re - P.referenceLog r z.re =
      (∑ l, F.coefficient r l * e l) + ((D.background z r).re - P.referenceBackground z.re r) := by
    rw [dependent_real_equation (A.test i).geometry hz hr,
      P.dependent_agreement r z.re (path_start_lt_of_band_mem (A.test i).geometry hz) hr]
    simp only [e, FreePath.scale, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ |∑ l, F.coefficient r l * e l| +
        |(D.background z r).re - P.referenceBackground z.re r| := abs_add_le _ _
    _ ≤ (∑ l, |F.coefficient r l * e l|) + B :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) hbackground
    _ ≤ (∑ l, (K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
        ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re))) + B :=
      add_le_add (Finset.sum_le_sum fun l _ => hterms l) le_rfl
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end Hilbert16.PackageProofs.SourceRatios
