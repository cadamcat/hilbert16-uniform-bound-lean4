import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.SourceRatios.DerivativeBudgets
import Hilbert16.PackageProofs.SourceRatios.RawTaylorLinear
import Hilbert16.PackageProofs.SourceRatios.RealRateIdentities
/-!
# Taylor bounds through finite triangular induction

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Finite descending induction propagates actual raw Taylor bounds
from the free exponentials through every retained dependent scale. -/
theorem norm_band_scale_linear_remainder_le_of_free_bounds
    {i : ι} {sign : Bool} {j owner : Fin m} (hj : j ≤ owner) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (herror : (A.test i).geometry.error.value z.re ≤ 1)
    (hheight : ∀ r : Fin m, owner ≤ r → |z.im * (A.test i).path.rate r z.re| ≤ 1)
    {K₀ δ : ℝ} (hK₀ : 1 ≤ K₀) (hδ : 0 ≤ δ)
    (hfree : ∀ t : Fin k, owner ≤ F.freeNode t →
      ‖Complex.exp ((A.test i).path.freeLog z t) - ((A.test i).path.scale (F.freeNode t) z.re : ℂ) -
        Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale (F.freeNode t) z.re * (A.test i).path.rate (F.freeNode t) z.re : ℝ) : ℂ)‖ ≤
        K₀ * z.im ^ 2 * (A.test i).path.scale (F.freeNode t) z.re *
          (A.test i).path.rate (F.freeNode t) z.re ^ 2)
    (hbudget : ∀ r : Fin m, owner ≤ r → r ∉ Set.range F.freeNode →
      (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) ≤
        6 * (A.test i).path.rate r z.re)
    (hbackground : ∀ r : Fin m, owner ≤ r →
      ‖((A.test i).geometry.determination sign j).background z r -
        ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
          ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
        δ * |z.im| * (A.test i).path.rate r z.re) :
    ∀ r : Fin m, owner ≤ r →
      ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
        Complex.I * (z.im : ℂ) *
          (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
        ((8 * (1 + Real.exp 1)) ^ m * K₀) * z.im ^ 2 * (A.test i).path.scale r z.re *
          (A.test i).path.rate r z.re ^ 2 +
        ((8 * (1 + Real.exp 1)) ^ m * δ) * |z.im| * (A.test i).path.scale r z.re *
          (A.test i).path.rate r z.re := by
  let P := (A.test i).path
  let D := (A.test i).geometry.determination sign j
  let c : ℝ := 8 * (1 + Real.exp 1)
  have hc : 1 ≤ c := by dsimp only [c]; linarith only [Real.exp_pos 1]
  have hKpos : 0 ≤ K₀ := zero_le_one.trans hK₀
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hrate (r : Fin m) : 0 < P.rate r z.re :=
    (A.test i).geometry.rates_positive sign r z.re (by rwa [(A.test i).geometry.common_start])
  have h : ∀ a : ℕ, ∀ r : Fin m, owner ≤ r → m - r.val ≤ a →
      ‖D.scale r z - (P.scale r z.re : ℂ) - Complex.I * (z.im : ℂ) *
        ((P.scale r z.re * P.rate r z.re : ℝ) : ℂ)‖ ≤
        (c ^ a * K₀) * z.im ^ 2 * P.scale r z.re * P.rate r z.re ^ 2 +
          (c ^ a * δ) * |z.im| * P.scale r z.re * P.rate r z.re := by
    intro a
    induction a with
    | zero => intro r _ hdepth; have := r.isLt; omega
    | succ a ih =>
      intro r hor hdepth
      have ha : 1 ≤ c ^ a := one_le_pow₀ hc
      have han : 0 ≤ c ^ a := zero_le_one.trans ha
      have hnext : 1 ≤ c ^ (a + 1) := one_le_pow₀ hc
      have hscalePos : 0 ≤ P.scale r z.re := (Real.exp_pos _).le
      by_cases hr : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hr
        rw [BandDetermination.scale, D.free_identity z ((A.test i).geometry.domain_inside sign j hz) t]
        have hfree' := hfree t hor
        have hcoeff : K₀ ≤ c ^ (a + 1) * K₀ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hnext hKpos
        have hmain := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg z.im)) hscalePos)
          (sq_nonneg (P.rate (F.freeNode t) z.re))
        have hnonneg : 0 ≤ (c ^ (a + 1) * δ) * |z.im| * P.scale (F.freeNode t) z.re *
            P.rate (F.freeNode t) z.re :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hnext) hδ)
            (abs_nonneg z.im)) hscalePos) (hrate _).le
        exact hfree'.trans (by dsimp only [P] at *; linarith only [hmain, hnonneg])
      · have hfirst := hbudget r hor hr
        have hsecond : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re *
            (A.test i).path.rate l z.re ^ 2) ≤ 6 * (A.test i).path.rate r z.re ^ 2 := by
          simpa only [Nat.reduceAdd, pow_one, pow_two, mul_assoc] using
            dependent_rate_power_sum_le hu (owner := r) (by omega) hfirst 1
        have hchildren (l : Fin m) (hl : r < l) := ih l (hor.trans hl.le) (by
          have := l.isLt
          change r.val < l.val at hl
          omega)
        have hlog := norm_band_dependent_log_linear_remainder_le hr hz
          (mul_nonneg han hKpos) (mul_nonneg han hδ) hfirst hsecond (hbackground r hor) hchildren
        have hraw := norm_band_scale_linear_remainder_le (hj.trans hor) hz herror (hheight r hor) hlog
        have hx : 1 ≤ c ^ a * K₀ := one_le_mul_of_one_le_of_one_le ha hK₀
        have hxpos : 0 ≤ c ^ a * K₀ := zero_le_one.trans hx
        have hcoeffK : Real.exp 1 * (6 * (c ^ a * K₀)) + 1 ≤ c ^ (a + 1) * K₀ := by
          rw [pow_succ]
          dsimp only [c]
          nlinarith only [hx, mul_nonneg (Real.exp_pos 1).le hxpos]
        have hδamp : δ ≤ c ^ a * δ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hδ
        have hcoeffδ : Real.exp 1 * (6 * (c ^ a * δ) + δ) ≤ c ^ (a + 1) * δ := by
          have he := mul_le_mul_of_nonneg_left hδamp (Real.exp_pos 1).le
          have hnonneg := mul_nonneg han hδ
          rw [pow_succ]
          dsimp only [c]
          nlinarith only [he, hnonneg, mul_nonneg (Real.exp_pos 1).le hnonneg]
        have hmain := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeffK (sq_nonneg z.im)) hscalePos)
          (sq_nonneg (P.rate r z.re))
        have herrorPay := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeffδ (abs_nonneg z.im)) hscalePos)
          (hrate r).le
        exact hraw.trans (by dsimp only [P] at *; linarith only [hmain, herrorPay])
  intro r hor
  exact h m r hor (Nat.sub_le _ _)

/-- Every actual real rate dominates the normalized final exponential
rate on the original common forward ray. -/
theorem path_rate_ge_exp_of_common_start {P : FreePath F} (geometry : AngularGeometry P)
    (r : Fin m) {u : ℝ} (hu : geometry.commonStart < u) : Real.exp u ≤ P.rate r u := by
  have hlast : r ≤ P.smallestNode := by
    have h := P.smallest_last
    have hr := r.isLt
    change r.val ≤ P.smallestNode.val
    omega
  have hfinal := smallest_rate_eq_exp P (geometry.path_start.trans_lt hu)
  rcases eq_or_lt_of_le hlast with hr | hr
  · rw [hr, hfinal]
  · exact hfinal ▸ (geometry.real_rate_order true r r P.smallestNode u
      (by rwa [geometry.common_start]) hr).le


end Hilbert16.PackageProofs.SourceRatios
