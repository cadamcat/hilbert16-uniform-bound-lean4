import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceRatios.RawTaylorInduction
import Hilbert16.PackageProofs.WeightedMaximum.DomainArea
import Hilbert16.PackageProofs.WideRectangleUpgrade.FreeProxyLogs
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
/-!
An uncapped adjacent free gap is an exact real exponential. Its wide-tube
quadratic error is paid by the reciprocal preceding rate. The next free
logarithm retains its angular estimates throughout the actual proxy domain,
and only the absolute proxy correction is added at the end.
Source: §2, lines 299–305; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.BoundedSlopeSuppression
open Hilbert16.PackageProofs.SourceEnvelope (path_start_lt_of_coupledDomain_mem)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_domain_exponential_width)
open Hilbert16.PackageProofs.SourceRatios (path_rate_ge_exp_of_common_start)

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Restricting an exact uncapped free recursion to the real ray identifies
the reference gap and its derivative with the same positive exponential. -/
theorem uncapped_free_reference_and_rate (P : FreePath F) (t next : Fin k) (gap : ℝ)
    (hgap : ∀ z ∈ P.domain, P.freeLog z t = P.freeLog z next +
      (gap : ℂ) * Complex.exp (z - (P.anchor : ℂ)))
    {u : ℝ} (hu : P.start < u) :
    P.referenceLog (F.freeNode t) u = P.referenceLog (F.freeNode next) u +
      gap * Real.exp (u - P.anchor) ∧
    P.rate (F.freeNode t) u = P.rate (F.freeNode next) u +
      gap * Real.exp (u - P.anchor) := by
  have hreal (v : ℝ) (hv : P.start < v) :
      P.referenceLog (F.freeNode t) v = P.referenceLog (F.freeNode next) v +
        gap * Real.exp (v - P.anchor) := by
    rw [P.free_agreement t v hv, hgap v (P.ray v hv),
      Complex.add_re, ← P.free_agreement next v hv]
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hderiv := ((P.referenceLog_smooth (F.freeNode next)).differentiable
    (by simp) u).hasDerivAt.add
      ((((hasDerivAt_id u).sub_const P.anchor).exp).const_mul gap)
  have heq : P.referenceLog (F.freeNode t) =ᶠ[𝓝 u]
      (fun v => P.referenceLog (F.freeNode next) v + gap * Real.exp (v - P.anchor)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact hreal v hv
  refine ⟨hreal u hu, ?_⟩
  simpa only [FreePath.rate, mul_one, id_eq] using (hderiv.congr_of_eventuallyEq heq).deriv

/-- The purely imaginary exponential has its usual quadratic remainder,
multiplied by the actual real uncapped gap. -/
theorem norm_uncapped_gap_linear_remainder {z : ℂ} {gap anchor : ℝ}
    (hgap : 0 ≤ gap) (hheight : |z.im| ≤ 1) :
    ‖(gap : ℂ) * Complex.exp (z - (anchor : ℂ)) -
      (gap * Real.exp (z.re - anchor) : ℝ) -
      Complex.I * (z.im : ℂ) * (gap * Real.exp (z.re - anchor) : ℝ)‖ ≤
      gap * Real.exp (z.re - anchor) * z.im ^ 2 := by
  have hexponent : z - (anchor : ℂ) = (z.re - anchor : ℝ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hnorm : ‖Complex.I * (z.im : ℂ)‖ = |z.im| := by simp
  have h := Complex.norm_exp_sub_one_sub_id_le (hnorm ▸ hheight)
  have heq : (gap : ℂ) * Complex.exp (z - (anchor : ℂ)) -
      (gap * Real.exp (z.re - anchor) : ℝ) -
      Complex.I * (z.im : ℂ) * (gap * Real.exp (z.re - anchor) : ℝ) =
      ((gap * Real.exp (z.re - anchor) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (z.im : ℂ)) - 1 - Complex.I * (z.im : ℂ)) := by
    rw [hexponent, Complex.exp_add, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_of_nonneg (mul_nonneg hgap (Real.exp_pos _).le)]
  simpa only [hnorm, sq_abs] using
    mul_le_mul_of_nonneg_left h (mul_nonneg hgap (Real.exp_pos _).le)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- A retained original free logarithm has its real linear model on every
actual coupled point, by its fixed identity in any containing original band. -/
theorem norm_retained_free_linear_remainder (B : CoupledProxyFamily G)
    {i : ι} (t : Fin k) (ht : p ≤ F.freeNode t) {z : ℂ} (hz : z ∈ B.domain i) :
    ‖(A.test i).path.freeLog z t -
      ((A.test i).path.referenceLog (F.freeNode t) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate (F.freeNode t) z.re : ℂ)‖ ≤
      (A.test i).geometry.error.value z.re *
        (1 + |z.im| * (A.test i).path.rate (F.freeNode t) z.re) := by
  obtain ⟨sign, hsign⟩ := hz
  obtain ⟨j, hjp, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
  have heq := ((A.test i).geometry.determination sign j).free_identity z
    ((A.test i).geometry.domain_inside sign j hband) t
  have hreal := (A.test i).geometry.angular_real sign j (F.freeNode t) z (hjp.trans ht) hband
  have himag := (A.test i).geometry.angular_imaginary sign j (F.freeNode t) z (hjp.trans ht) hband
  rw [heq] at hreal himag
  have hnorm := Complex.norm_le_abs_re_add_abs_im
    ((A.test i).path.freeLog z t -
      ((A.test i).path.referenceLog (F.freeNode t) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate (F.freeNode t) z.re : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, zero_mul, one_mul, sub_zero, Complex.sub_im,
    Complex.mul_im, zero_add, sub_self, mul_zero] at hnorm
  nlinarith only [hnorm, hreal, himag]

/-- The common uncapped tube error is independent of the gap amplitude,
the path member, and the preceding slope. -/
noncomputable def uncappedFreeTubeError (B : CoupledProxyFamily G) (W : ℝ) : VanishingModulus where
  value u := B.error.value u + (1 + 2 * |W|) * A.geometry_error.value u +
    (4 * W ^ 2) * Real.exp (-u)
  nonnegative u := by
    have hproxy := B.error.nonnegative u
    have hgeometry := A.geometry_error.nonnegative u
    positivity
  tends_zero := by
    simpa only [mul_zero, add_zero] using
      (B.error.tends_zero.add (A.geometry_error.tends_zero.const_mul (1 + 2 * |W|))).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (4 * W ^ 2))

/-- The exact uncapped adjacent-free rule controls the preceding proxy on
the full wider tube. No real Taylor margin or preceding-slope cutoff is used. -/
theorem norm_uncapped_preceding_free_linear_remainder (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) (t next : Fin k)
    (ht : F.freeNode t = previousLevel p hp) (hnext : F.freeNode next = p)
    {gap W : ℝ} (hgap : 0 ≤ gap) (hW : 0 ≤ W)
    (hrule : ∀ w ∈ (A.test i).path.domain,
      (A.test i).path.freeLog w t = (A.test i).path.freeLog w next +
        (gap : ℂ) * Complex.exp (w - ((A.test i).path.anchor : ℂ)))
    {z : ℂ} (hz : z ∈ B.domain i) (hunit : |z.im| ≤ 1)
    (hheight : |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    ‖B.logarithm i (previousLevel p hp) z -
      ((A.test i).path.referenceLog (previousLevel p hp) z.re : ℂ) -
      Complex.I * (z.im : ℂ) * ((A.test i).path.rate (previousLevel p hp) z.re : ℂ)‖ ≤
      (uncappedFreeTubeError B W).value z.re := by
  let P := (A.test i).path
  let d := gap * Real.exp (z.re - P.anchor)
  have hd : 0 ≤ d := mul_nonneg hgap (Real.exp_pos _).le
  have hpath : P.start < z.re := by
    obtain ⟨sign, hsign⟩ := hz
    exact path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have hident := uncapped_free_reference_and_rate P t next gap hrule hpath
  rw [ht, hnext] at hident
  have hprevious := rate_pos_of_proxy_mem B (previousLevel p hp) hz
  have hcurrent := rate_pos_of_proxy_mem B p hz
  have hrate : P.rate (previousLevel p hp) z.re = P.rate p z.re + d := hident.2
  have hproxy := norm_proxy_free_logarithm_sub_freePath B t (Or.inr (by
    rw [ht]; dsimp only [previousLevel]; omega)) hz
  rw [ht] at hproxy
  have hretained := norm_retained_free_linear_remainder B next (by rw [hnext]) hz
  rw [hnext] at hretained
  have hgapBound := norm_uncapped_gap_linear_remainder hgap hunit
    (z := z) (anchor := P.anchor)
  have href : P.referenceLog (previousLevel p hp) z.re = P.referenceLog p z.re + d := hident.1
  have hrecursive : P.freeLog z t = P.freeLog z next +
      (gap : ℂ) * Complex.exp (z - (P.anchor : ℂ)) :=
    hrule z (proxy_domain_subset_path B i hz)
  have hdecomp :
      B.logarithm i (previousLevel p hp) z - (P.referenceLog (previousLevel p hp) z.re : ℂ) -
        Complex.I * (z.im : ℂ) * (P.rate (previousLevel p hp) z.re : ℂ) =
      (B.logarithm i (previousLevel p hp) z - P.freeLog z t) +
      (P.freeLog z next - (P.referenceLog p z.re : ℂ) -
        Complex.I * (z.im : ℂ) * (P.rate p z.re : ℂ)) +
      ((gap : ℂ) * Complex.exp (z - (P.anchor : ℂ)) - (d : ℂ) -
        Complex.I * (z.im : ℂ) * (d : ℂ)) := by
    rw [hrecursive, href, hrate]
    push_cast
    ring
  have hnorm := (norm_add_le
    ((B.logarithm i (previousLevel p hp) z - P.freeLog z t) +
      (P.freeLog z next - (P.referenceLog p z.re : ℂ) -
        Complex.I * (z.im : ℂ) * (P.rate p z.re : ℂ)))
    ((gap : ℂ) * Complex.exp (z - (P.anchor : ℂ)) - (d : ℂ) -
      Complex.I * (z.im : ℂ) * (d : ℂ))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hangle : |z.im| * P.rate p z.re ≤ 2 * W := by
    have h := (le_div_iff₀ hprevious).mp hheight
    have hmono := mul_le_mul_of_nonneg_left (show P.rate p z.re ≤
      P.rate (previousLevel p hp) z.re by linarith only [hrate, hd]) (abs_nonneg z.im)
    exact hmono.trans h
  have hquad : d * z.im ^ 2 ≤ 4 * W ^ 2 * Real.exp (-z.re) := by
    have hsquare : z.im ^ 2 ≤ (2 * W / P.rate (previousLevel p hp) z.re) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) hheight 2
    have hreal : (A.test i).geometry.commonStart < z.re := by
      obtain ⟨sign, hsign⟩ := hz
      obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
      simpa only [(A.test i).geometry.common_start] using hband.1
    calc
      _ ≤ P.rate (previousLevel p hp) z.re * z.im ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hrate, hcurrent]) (sq_nonneg _)
      _ ≤ P.rate (previousLevel p hp) z.re *
          (2 * W / P.rate (previousLevel p hp) z.re) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare hprevious.le
      _ = 4 * W ^ 2 / P.rate (previousLevel p hp) z.re := by field_simp; ring
      _ ≤ 4 * W ^ 2 / Real.exp z.re := div_le_div_of_nonneg_left (by positivity)
        (Real.exp_pos _) (path_rate_ge_exp_of_common_start (A.test i).geometry _ hreal)
      _ = _ := by rw [Real.exp_neg, div_eq_mul_inv]
  have hzcut : (A.test i).workingAnchor - R.backstep ≤ z.re := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    have h : (A.test i).geometry.commonStart < z.re := by
      simpa only [(A.test i).geometry.common_start] using hband.1
    exact ((A.test i).cut_lt_of_commonStart_lt h).le
  have hgeometry := mul_le_mul
    (A.geometry_error_bound i z.re hzcut) (add_le_add le_rfl hangle)
    (by positivity : 0 ≤ 1 + |z.im| * P.rate p z.re)
    (A.geometry_error.nonnegative z.re)
  rw [← hdecomp] at hnorm
  change ‖_‖ ≤ B.error.value z.re + (1 + 2 * |W|) * A.geometry_error.value z.re +
    (4 * W ^ 2) * Real.exp (-z.re)
  rw [abs_of_nonneg hW]
  change ‖_‖ ≤ d * z.im ^ 2 at hgapBound
  nlinarith only [hnorm, hproxy, hretained, hgapBound, hquad, hgeometry]

end Hilbert16.PackageProofs.WideRectangleUpgrade
