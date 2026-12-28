import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BackgroundSensitivity
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.FinalMargins
import Hilbert16.Separation.FreeScaleTaylor
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.RealAnchors
import Hilbert16.Separation.RemainderOscillation
/-!
Raw triangular scales retain quadratic Taylor control with a weighted
first-order background error. Exponential comparison uses only endpoint
real parts, so the raw determinations need no complex differentiability.
Source: §3, lines 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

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

/-- The finite background Taylor comparison bounds its linear remainder
by height times one common constant, including Taylor order zero. -/
theorem norm_band_background_linear_remainder_le (i : ι) (sign : Bool) (j r : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r -
      ((A.test i).path.referenceBackground z.re r : ℂ) - Complex.I * (z.im : ℂ) *
        ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  let reference : ℝ → ℂ := fun u => ((A.test i).path.referenceBackground u r : ℂ)
  have href : (A.backgroundControl i true r r).reference = reference := by
    funext u
    exact A.background_reference i true r r u
  have hjet (a : ℕ) (ha : a ≤ R.taylorOrder) : ‖realJet a reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact controlled_background_reference_jet_bound A i true r r (by omega) hu
  have htaylor := norm_realTaylor_sub_reference_le (v := z.im) hjet
  have hpower (a : ℕ) : |z.im| ^ (a + 1) ≤ |z.im| :=
    pow_le_of_le_one (abs_nonneg _) hv (Nat.succ_ne_zero _)
  have hpoly : (∑ h ∈ Finset.range R.taylorOrder, |z.im| ^ (h + 1) * A.commonBound) ≤
      R.taylorOrder * A.commonBound * |z.im| := by
    calc
      _ ≤ ∑ _h ∈ Finset.range R.taylorOrder, |z.im| * A.commonBound :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hpower h) A.commonBound_positive.le
      _ = _ := by simp [mul_comm, mul_left_comm, mul_assoc]
  have hbg := (norm_sub_le_norm_sub_add_norm_sub
    (((A.test i).geometry.determination sign j).background z r)
    (realTaylor R.taylorOrder reference z.re z.im) (reference z.re)).trans
      (add_le_add (norm_band_background_sub_realTaylor i sign j r hz) (htaylor.trans hpoly))
  have hlin : ‖Complex.I * (z.im : ℂ) *
      ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ)‖ ≤
      |z.im| * A.commonBound := by
    simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] using
      mul_le_mul_of_nonneg_left (abs_deriv_referenceBackground_le i r hu) (abs_nonneg z.im)
  have hnorm := (norm_sub_le
    (((A.test i).geometry.determination sign j).background z r - reference z.re)
    (Complex.I * (z.im : ℂ) *
      ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u r) z.re : ℝ) : ℂ))).trans
      (add_le_add hbg hlin)
  have hlast := mul_le_mul_of_nonneg_left (hpower R.taylorOrder) A.commonBound_positive.le
  dsimp only [reference] at hnorm
  nlinarith only [hnorm, hlast]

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

/-- A common vanishing first-order coefficient pays the finite background
errors throughout the descending triangular Taylor induction. -/
noncomputable def rawScaleTaylorError (A : ControlledPacketTests F b R ι) : VanishingModulus where
  value u := ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 2 : ℝ) * A.commonBound)) * Real.exp (-u)
  nonnegative u := by
    have hA := A.commonBound_positive
    positivity
  tends_zero := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      ((8 * (1 + Real.exp 1)) ^ m * ((R.taylorOrder + 2 : ℝ) * A.commonBound))

variable {Tag : Type} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common threshold gives quadratic Taylor estimates for every actual
retained raw scale, free or dependent, in every original admitted band.
The weighted first-order coefficient vanishes, and the original real start
margin remains explicit. -/
theorem exists_band_scale_quadratic_taylor_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (j r : Fin m) (z : ℂ), j ≤ p → p ≤ r →
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        |z.im| ≤ 1 / (32 * (A.test i).path.rate p z.re) →
        ‖((A.test i).geometry.determination sign j).scale r z - ((A.test i).path.scale r z.re : ℂ) -
          Complex.I * (z.im : ℂ) *
            (((A.test i).path.scale r z.re * (A.test i).path.rate r z.re : ℝ) : ℂ)‖ ≤
          ((8 * (1 + Real.exp 1)) ^ m * (2048 * Real.exp 2)) * z.im ^ 2 *
            (A.test i).path.scale r z.re * (A.test i).path.rate r z.re ^ 2 +
          (rawScaleTaylorError A).value z.re * |z.im| * (A.test i).path.scale r z.re *
            (A.test i).path.rate r z.re := by
  obtain ⟨free, hbase, hfree⟩ := exists_free_exp_quadratic_taylor_threshold Q base
  obtain ⟨budget, hfreeReady, hbudget⟩ := exists_dependent_derivative_budget_threshold free
  obtain ⟨far, hbudgetReady, hgeometry⟩ := exists_coupled_threshold_error_and_height budget zero_lt_one
  refine ⟨far, fun i u h => hbase i u (hfreeReady i u (hbudgetReady i u h)), ?_⟩
  intro i sign j r z hj hr hz hready hmargin hheight
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hgeom := hgeometry i z.re hready hu
  have hbudgetCenter := hbudgetReady i z.re hready
  have hfreeCenter := hfreeReady i z.re hbudgetCenter
  have hrate (l : Fin m) : 0 < (A.test i).path.rate l z.re :=
    (A.test i).geometry.rates_positive sign l z.re (by rwa [(A.test i).geometry.common_start])
  have horder (l : Fin m) (hl : p ≤ l) : (A.test i).path.rate l z.re ≤ (A.test i).path.rate p z.re := by
    rcases eq_or_lt_of_le hl with heq | hlt
    · rw [heq]
    · exact ((A.test i).geometry.real_rate_order sign j p l z.re hz.1 hlt).le
  have hownHeight (l : Fin m) (hl : p ≤ l) :
      |z.im| ≤ 1 / (32 * (A.test i).path.rate l z.re) :=
    hheight.trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (hrate l)) (by linarith only [horder l hl]))
  have hunitHeight (l : Fin m) (hl : p ≤ l) : |z.im * (A.test i).path.rate l z.re| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hrate l)]
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hrate l))).mp (hownHeight l hl)
    nlinarith only [h, mul_nonneg (abs_nonneg z.im) (hrate l).le]
  have hownMargin (l : Fin m) :
      (A.test i).geometry.commonStart + 1 / (32 * (A.test i).path.rate l z.re) < z.re := by
    have hfloor := mul_le_mul_of_nonneg_left
      (path_rate_ge_exp_of_common_start (A.test i).geometry l hu) (Real.exp_pos (-z.re)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hfloor
    have hinv : 1 / (32 * (A.test i).path.rate l z.re) ≤ Real.exp (-z.re) / 32 := by
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) (hrate l))).mpr
      nlinarith only [hfloor]
    linarith only [hinv, hmargin]
  let δ : ℝ := ((R.taylorOrder + 2 : ℝ) * A.commonBound) * Real.exp (-z.re)
  have hδ : 0 ≤ δ := by
    have hA := A.commonBound_positive
    dsimp only [δ]
    positivity
  have hpay (l : Fin m) : (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ δ * (A.test i).path.rate l z.re := by
    calc
      _ = δ * Real.exp z.re := by
        dsimp only [δ]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (path_rate_ge_exp_of_common_start (A.test i).geometry l hu) hδ
  have hbackground (l : Fin m) (_hl : p ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).path.referenceBackground z.re l : ℂ) - Complex.I * (z.im : ℂ) *
          ((deriv (fun u : ℝ => (A.test i).path.referenceBackground u l) z.re : ℝ) : ℂ)‖ ≤
        δ * |z.im| * (A.test i).path.rate l z.re := by
    have h := (norm_band_background_linear_remainder_le i sign j l hz
      (hgeom.2 sign j z rfl hz)).trans
      (mul_le_mul_of_nonneg_right (hpay l) (abs_nonneg z.im))
    exact h.trans_eq (by ring)
  have hK : (1 : ℝ) ≤ 2048 * Real.exp 2 := by
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h]
  have hraw := norm_band_scale_linear_remainder_le_of_free_bounds hj hz hgeom.1 hunitHeight hK hδ
    (fun t ht => hfree i t z hu hfreeCenter (hownMargin _) (hownHeight _ ht))
    (fun l _hl hdep => hbudget i l z.re hu hbudgetCenter hdep) hbackground r hr
  simpa only [δ, rawScaleTaylorError, mul_assoc] using hraw

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_exp_sub_real_linear_le
#print axioms Hilbert16.Separation.norm_band_background_linear_remainder_le
#print axioms Hilbert16.Separation.norm_band_dependent_log_linear_remainder_le

#print axioms Hilbert16.Separation.norm_band_scale_linear_remainder_le
#print axioms Hilbert16.Separation.norm_band_scale_linear_remainder_le_of_free_bounds

#print axioms Hilbert16.Separation.path_rate_ge_exp_of_common_start
#print axioms Hilbert16.Separation.rawScaleTaylorError
#print axioms Hilbert16.Separation.exists_band_scale_quadratic_taylor_threshold
