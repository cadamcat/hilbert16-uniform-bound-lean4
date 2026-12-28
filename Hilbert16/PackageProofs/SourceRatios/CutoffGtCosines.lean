import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceRatios.FringeComparisons
import Hilbert16.PackageProofs.SourceRatios.InnerSourceCosines
/-!
# Comparison of retained phases and cosines

Source: 03-separation.tex:640–668.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Phases of later indices are ordered: an earlier index carries the larger
phase at positive height. -/
theorem signedPhase_le_of_le (geometry : AngularGeometry P) {sign : Bool}
    {j a l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hja : j ≤ a) (hal : a ≤ l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1) :
    Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ≤ Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j a u v := by
  rcases eq_or_lt_of_le hal with rfl | hal
  · exact le_rfl
  · have hgap := geometry.angular_gap sign j a l (atHeight sign u v) hja hal hv
    have hstart : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
    have hrate := geometry.real_rate_order sign j a l u hstart hal
    have hpay := mul_le_mul_of_nonneg_right herror
      (mul_nonneg hvpos (sub_nonneg.mpr hrate.le))
    rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at hgap
    cases sign <;>
      simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
        one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
      simp only [Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;> nlinarith

/-- The phase difference of two retained indices is at most the height times
their rate gap, with the relative angular error. -/
theorem signedPhase_sub_le_of_lt (geometry : AngularGeometry P) {sign : Bool}
    {j a l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hja : j ≤ a) (hal : a < l) (hvpos : 0 ≤ v) :
    Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j a u v - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ≤
      v * (P.rate a u - P.rate l u) * (1 + geometry.error.value u) := by
  have hgap := geometry.angular_gap sign j a l (atHeight sign u v) hja hal hv
  have hstart : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
  have hrate := geometry.real_rate_order sign j a l u hstart hal
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at hgap
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
      one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
    simp only [Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;> nlinarith

/-- A later retained cosine is at least the cosine of an earlier retained
index at positive height. -/
theorem cos_later_ge_cos_earlier (geometry : AngularGeometry P) {sign : Bool}
    {j a l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hja : j ≤ a) (hal : a ≤ l) (hheight : 0 ≤ signedHeight sign z)
    (herror : geometry.error.value z.re < 1) :
    Real.cos (((geometry.determination sign j).logarithm a z).im) ≤
      Real.cos (((geometry.determination sign j).logarithm l z).im) := by
  have hv : atHeight sign z.re (signedHeight sign z) ∈ (geometry.room sign j).domain := by
    simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight] using hz
  have hle := signedPhase_le_of_le geometry hv hja hal hheight herror.le
  have hl0 := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hv (hja.trans hal) hheight herror.le
  have ha := signedPhase_lt_pi_div_two geometry hv hja herror
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hl0 (by linarith [Real.pi_pos]) hle
  rw [cos_signedPhase, cos_signedPhase, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight] at hcos
  exact hcos

/-- With a reciprocal-rate margin for an earlier secondary cosine, the cosine
of a later index exceeds it by at most the factor `1 + C (Λ_a - Λ_l)`. -/
theorem cos_later_le_cos_earlier_mul (geometry : AngularGeometry P) {sign : Bool}
    {j a l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hja : j ≤ a) (hal : a < l) (hheight : 0 ≤ signedHeight sign z)
    (herror : geometry.error.value z.re ≤ 1 / 2) {c : ℝ} (hc : 0 < c)
    (hmargin : c / P.rate a z.re ≤
      Real.cos (((geometry.determination sign j).logarithm a z).im)) :
    Real.cos (((geometry.determination sign j).logarithm l z).im) ≤
      Real.cos (((geometry.determination sign j).logarithm a z).im) *
        (1 + 3 * Real.pi / (2 * c) * (P.rate a z.re - P.rate l z.re)) := by
  set v := signedHeight sign z with hvdef
  have hv : atHeight sign z.re v ∈ (geometry.room sign j).domain := by
    simpa only [hvdef, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight] using hz
  have herr1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  set θa := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j a z.re v with hθa
  set θl := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l z.re v with hθl
  have hθl0 := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hv (hja.trans hal.le) hheight herr1.le
  have hθle := signedPhase_le_of_le geometry hv hja hal.le hheight herr1.le
  have hθa2 := signedPhase_lt_pi_div_two geometry hv hja herr1
  have hstart : (geometry.room sign j).start < z.re := hz.1
  have hΛa : 0 < P.rate a z.re := geometry.rates_positive sign a z.re
    (by rw [geometry.common_start]; rw [geometry.common_start] at hstart; exact hstart)
  have hgapΛ : 0 ≤ P.rate a z.re - P.rate l z.re :=
    sub_nonneg.mpr (geometry.real_rate_order sign j a l z.re hstart hal).le
  -- the height is at most a fixed multiple of the reciprocal earlier rate
  have hbounds := signedPhase_bounds geometry hv hja hheight
  have hvle : v ≤ Real.pi / P.rate a z.re := by
    have h1 : v * P.rate a z.re * (1 - geometry.error.value z.re) ≤ θa := hbounds.1
    have h2 : v * P.rate a z.re / 2 ≤ θa := by
      have := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - geometry.error.value z.re by linarith)
        (mul_nonneg hheight hΛa.le)
      linarith
    rw [le_div_iff₀ hΛa]
    nlinarith [Real.pi_pos]
  -- the phase gap
  have hsub := signedPhase_sub_le_of_lt geometry hv hja hal hheight
  have hdiff : θa - θl ≤ 3 * Real.pi / 2 * ((P.rate a z.re - P.rate l z.re) / P.rate a z.re) := by
    have h1 : θa - θl ≤ v * (P.rate a z.re - P.rate l z.re) * (3 / 2) := by
      have := mul_le_mul_of_nonneg_left (show 1 + geometry.error.value z.re ≤ 3 / 2 by linarith)
        (mul_nonneg hheight hgapΛ)
      linarith
    have h2 : v * (P.rate a z.re - P.rate l z.re) ≤
        Real.pi / P.rate a z.re * (P.rate a z.re - P.rate l z.re) :=
      mul_le_mul_of_nonneg_right hvle hgapΛ
    have h3 : Real.pi / P.rate a z.re * (P.rate a z.re - P.rate l z.re) * (3 / 2) =
        3 * Real.pi / 2 * ((P.rate a z.re - P.rate l z.re) / P.rate a z.re) := by ring
    nlinarith
  -- cosine is one-Lipschitz
  have hlip : Real.cos θl - Real.cos θa ≤ θa - θl := by
    have := Real.abs_cos_sub_cos_le θl θa
    have habs : |θl - θa| = θa - θl := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [habs] at this
    linarith [le_abs_self (Real.cos θl - Real.cos θa)]
  have hcosa : c / P.rate a z.re ≤ Real.cos θa := by
    rw [hθa, cos_signedPhase, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight]; exact hmargin
  have hfinal : Real.cos θl ≤ Real.cos θa * (1 + 3 * Real.pi / (2 * c) *
      (P.rate a z.re - P.rate l z.re)) := by
    have hratio : 3 * Real.pi / 2 * ((P.rate a z.re - P.rate l z.re) / P.rate a z.re) ≤
        Real.cos θa * (3 * Real.pi / (2 * c) * (P.rate a z.re - P.rate l z.re)) := by
      have hk : 0 ≤ 3 * Real.pi / (2 * c) * (P.rate a z.re - P.rate l z.re) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hcosa hk
      have h2 : c / P.rate a z.re * (3 * Real.pi / (2 * c) * (P.rate a z.re - P.rate l z.re)) =
          3 * Real.pi / 2 * ((P.rate a z.re - P.rate l z.re) / P.rate a z.re) := by
        field_simp
      linarith
    nlinarith
  rw [hθl, hθa, cos_signedPhase, cos_signedPhase, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight] at hfinal
  exact hfinal

end Hilbert16.PackageProofs.SourceRatios
