import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceRatios.DerivativeBudgets
import Hilbert16.PackageProofs.SourceRatios.RealRateIdentities
import Hilbert16.PackageProofs.SourceRatios.TriangularBounds
/-!
# Linear remainders through triangular logarithms

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- Exponential comparison with an imaginary linear term uses only a
real-part upper bound at the selected endpoint. -/
theorem norm_exp_sub_real_linear_le {x : ℂ} {a t : ℝ}
    (hx : x.re ≤ a + 1) (ht : |t| ≤ 1) :
    ‖Complex.exp x - (Real.exp a : ℂ) - Complex.I * (t : ℂ) * (Real.exp a : ℂ)‖ ≤
      Real.exp (a + 1) * ‖x - (a : ℂ) - Complex.I * (t : ℂ)‖ + Real.exp a * t ^ 2 := by
  let y : ℂ := (a : ℂ) + Complex.I * (t : ℂ)
  have hy : y.re ≤ a + 1 := by simp [y]
  have hdiff := norm_exp_sub_exp_le_of_re_le hx hy
  have hsmall : ‖Complex.I * (t : ℂ)‖ ≤ 1 := by simpa using ht
  have hrem := Complex.norm_exp_sub_one_sub_id_le hsmall
  have heq : Complex.exp y - (Real.exp a : ℂ) -
      Complex.I * (t : ℂ) * (Real.exp a : ℂ) =
      (Real.exp a : ℂ) * (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)) := by
    rw [show Complex.exp y = (Real.exp a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) by
      dsimp only [y]
      rw [Complex.exp_add, ← Complex.ofReal_exp]]
    ring
  have htail : ‖Complex.exp y - (Real.exp a : ℂ) -
      Complex.I * (t : ℂ) * (Real.exp a : ℂ)‖ ≤ Real.exp a * t ^ 2 := by
    rw [heq, norm_mul, Complex.norm_of_nonneg (Real.exp_pos a).le]
    simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs] using
      mul_le_mul_of_nonneg_left hrem (Real.exp_pos a).le
  have hsum := (norm_add_le (Complex.exp x - Complex.exp y)
    (Complex.exp y - (Real.exp a : ℂ) - Complex.I * (t : ℂ) * (Real.exp a : ℂ))).trans
    (add_le_add hdiff htail)
  have heqmain : Complex.exp x - (Real.exp a : ℂ) - Complex.I * (t : ℂ) * (Real.exp a : ℂ) =
      (Complex.exp x - Complex.exp y) +
        (Complex.exp y - (Real.exp a : ℂ) - Complex.I * (t : ℂ) * (Real.exp a : ℂ)) := by ring
  rw [heqmain]
  simpa only [y, sub_add_eq_sub_sub] using hsum


variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Weighted child Taylor errors pass through the actual raw triangular
logarithm. Both derivative budgets keep each child's own scale and rate. -/
theorem norm_band_dependent_log_linear_remainder_le {i : ι} {sign : Bool} {j r : Fin m}
    (hr : r ∉ Set.range F.freeNode) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    {K ε δ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hfirst : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re) ≤ 6 * (A.test i).path.rate r z.re)
    (hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
      (A.test i).path.rate l z.re ^ 2) ≤ 6 * (A.test i).path.rate r z.re ^ 2)
    (hbackground : ‖((A.test i).geometry.determination sign j).background z r -
      ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
        ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
      δ * |z.im| * (A.test i).path.rate r z.re)
    (hscale : ∀ l, r < l →
      ‖((A.test i).geometry.determination sign j).scale l z - ((A.test i).path.scale l z.re : ℂ) -
        Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale l z.re * (A.test i).path.rate l z.re : ℝ) : ℂ)‖ ≤
        K * z.im ^ 2 * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re ^ 2 +
          ε * |z.im| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) :
    ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).path.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
      6 * K * z.im ^ 2 * (A.test i).path.rate r z.re ^ 2 +
        (6 * ε + δ) * |z.im| * (A.test i).path.rate r z.re := by
  classical
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let e : Fin m → ℂ := fun l => D.scale l z - (P.scale l z.re : ℂ) -
    Complex.I * (z.im : ℂ) * ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ)
  let bg : ℂ := D.background z r - (P.referenceBackground z.re r : ℂ) -
    Complex.I * (z.im : ℂ) * ((deriv (fun u : ℝ => P.referenceBackground u r) z.re : ℝ) : ℂ)
  have hterms (l : Fin m) : ‖(F.coefficient r l : ℂ) * e l‖ ≤
      K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
        ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) := by
    by_cases hl : l ≤ r
    · simp only [F.triangular r l hl, Complex.ofReal_zero, zero_mul, norm_zero, abs_zero,
        mul_zero, add_zero, le_refl]
    · have h := mul_le_mul_of_nonneg_left (hscale l (lt_of_not_ge hl)) (abs_nonneg (F.coefficient r l))
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_add] using
        h.trans_eq (by dsimp only [e, P, D]; ring)
  have hsum : ‖∑ l, (F.coefficient r l : ℂ) * e l‖ ≤
      6 * K * z.im ^ 2 * P.rate r z.re ^ 2 + 6 * ε * |z.im| * P.rate r z.re := by
    calc
      _ ≤ ∑ l, ‖(F.coefficient r l : ℂ) * e l‖ := norm_sum_le _ _
      _ ≤ ∑ l, (K * z.im ^ 2 * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
          ε * |z.im| * (|F.coefficient r l| * P.scale l z.re * P.rate l z.re)) :=
        Finset.sum_le_sum fun l _ => hterms l
      _ = K * z.im ^ 2 * (∑ l, |F.coefficient r l| * P.scale l z.re * P.rate l z.re ^ 2) +
          ε * |z.im| * (∑ l, |F.coefficient r l| * P.scale l z.re * P.rate l z.re) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hsecond (mul_nonneg hK (sq_nonneg z.im))
        have h₂ := mul_le_mul_of_nonneg_left hfirst (mul_nonneg hε (abs_nonneg z.im))
        dsimp only [P]
        nlinarith only [h₁, h₂]
  have hpath := path_start_lt_of_band_mem (A.test i).geometry hz
  have hvalue : (P.referenceLog r z.re : ℂ) =
      (∑ l, (F.coefficient r l : ℂ) * (P.scale l z.re : ℂ)) + (P.referenceBackground z.re r : ℂ) := by
    rw [P.dependent_agreement r z.re hpath hr]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      FreePath.scale, Complex.ofReal_exp]
  have hrate : (P.rate r z.re : ℂ) =
      (∑ l, (F.coefficient r l : ℂ) * ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ)) +
        ((deriv (fun u : ℝ => P.referenceBackground u r) z.re : ℝ) : ℂ) := by
    rw [path_rate_dependent_identity P r hr hpath]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc]
  have heq : D.logarithm r z - (P.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * (P.rate r z.re : ℂ) =
      (∑ l, (F.coefficient r l : ℂ) * e l) + bg := by
    rw [D.dependency_identity z ((A.test i).geometry.domain_inside sign j hz) r hr,
      hvalue, hrate]
    simp only [e, bg, BandDetermination.scale, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have hcomm : (∑ l, (F.coefficient r l : ℂ) * (Complex.I * (z.im : ℂ) *
        ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ))) =
        ∑ l, Complex.I * (z.im : ℂ) * ((F.coefficient r l : ℂ) *
          ((P.scale l z.re * P.rate l z.re : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hcomm]
    ring
  rw [heq]
  have h := (norm_add_le _ _).trans (add_le_add hsum hbackground)
  exact h.trans_eq (by ring)

/-- Passing from a raw logarithm to its scale preserves a weighted
first-order error. No derivative of the raw logarithm is used. -/
theorem norm_band_scale_linear_remainder_le {i : ι} {sign : Bool} {j r : Fin m}
    (hjr : j ≤ r) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hheight : |z.im * (A.test i).path.rate r z.re| ≤ 1) {K ε : ℝ}
    (hlog : ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).path.referenceLog r z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate r z.re : ℂ)‖ ≤
      K * z.im ^ 2 * (A.test i).path.rate r z.re ^ 2 +
        ε * |z.im| * (A.test i).path.rate r z.re) :
    ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
      Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
      (Real.exp 1 * K + 1) * z.im ^ 2 * (A.test i).path.scale r z.re *
        (A.test i).path.rate r z.re ^ 2 +
      (Real.exp 1 * ε) * |z.im| * (A.test i).path.scale r z.re * (A.test i).path.rate r z.re := by
  have hreal := (abs_le.mp ((A.test i).geometry.angular_real sign j r z hjr hz)).2
  have hx : (((A.test i).geometry.determination sign j).logarithm r z).re ≤
      (A.test i).path.referenceLog r z.re + 1 := by linarith only [hreal, herror]
  have h := norm_exp_sub_real_linear_le hx hheight
  have hlog' : ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).path.referenceLog r z.re : ℂ) -
      Complex.I * ((z.im * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
      K * z.im ^ 2 * (A.test i).path.rate r z.re ^ 2 +
        ε * |z.im| * (A.test i).path.rate r z.re := by
    simpa only [Complex.ofReal_mul, mul_assoc] using hlog
  have hbound := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left hlog' (Real.exp_pos _).le) le_rfl)
  have heq : ((A.test i).geometry.determination sign j).scale r z -
      ((A.test i).path.scale r z.re : ℂ) - Complex.I * (z.im : ℂ) *
        (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ) =
      Complex.exp (((A.test i).geometry.determination sign j).logarithm r z) -
        (Real.exp ((A.test i).path.referenceLog r z.re) : ℂ) -
        Complex.I * ((z.im * (A.test i).path.rate r z.re : ℝ) : ℂ) *
          (Real.exp ((A.test i).path.referenceLog r z.re) : ℂ) := by
    simp only [BandDetermination.scale, FreePath.scale, Complex.ofReal_mul]
    ring
  rw [heq]
  exact hbound.trans_eq (by rw [Real.exp_add]; dsimp only [FreePath.scale]; ring)

end Hilbert16.PackageProofs.SourceRatios
