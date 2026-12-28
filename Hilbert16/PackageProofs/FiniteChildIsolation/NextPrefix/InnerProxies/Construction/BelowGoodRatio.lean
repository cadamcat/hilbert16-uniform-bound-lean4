import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.GoodPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Below Good Ratio

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual angular gap bounds the cosine loss by twice angular height
times the corresponding real gap speed. -/
theorem cosine_le_add_gap_speed (geometry : AngularGeometry P) {sign : Bool}
    {j child l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hjchild : j ≤ child) (hchildl : child < l) (herror : geometry.error.value z.re ≤ 1) :
    Real.cos (((geometry.determination sign j).logarithm l z).im) ≤
      Real.cos (((geometry.determination sign j).logarithm child z).im) +
        2 * |z.im| * (P.rate child z.re - P.rate l z.re) := by
  let a := ((geometry.determination sign j).logarithm child z).im
  let b := ((geometry.determination sign j).logarithm l z).im
  let d := P.rate child z.re - P.rate l z.re
  have hd : 0 ≤ d := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have hgap := geometry.angular_gap sign j child l z hjchild hchildl hz
  change |a - b - z.im * d| ≤ geometry.error.value z.re * |z.im| * d at hgap
  have hpay := mul_le_mul_of_nonneg_right herror (mul_nonneg (abs_nonneg z.im) hd)
  have htriangle : |a - b| ≤ |a - b - z.im * d| + |z.im * d| := by
    simpa only [sub_add_cancel] using abs_add_le (a - b - z.im * d) (z.im * d)
  rw [abs_mul, abs_of_nonneg hd] at htriangle
  have hdiff : |b - a| ≤ 2 * |z.im| * d := by
    rw [abs_sub_comm]
    nlinarith
  have hcos := (le_abs_self (Real.cos b - Real.cos a)).trans
    ((Real.abs_cos_sub_cos_le b a).trans hdiff)
  change Real.cos b ≤ Real.cos a + 2 * |z.im| * d
  linarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Below good, angular width and the positive retained cosine turn the
cosine loss into a multiplicative gap-speed factor. -/
theorem cosine_le_mul_gap_speed_of_below (geometry : AngularGeometry P) {sign : Bool}
    {j child l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hjchild : j ≤ child) (hchildl : child < l)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    Real.cos (((geometry.determination sign j).logarithm l z).im) ≤
      (1 + (2 * geometry.constant / geometry.epsilon j) *
        (P.rate child z.re - P.rate l z.re)) *
          Real.cos (((geometry.determination sign j).logarithm child z).im) := by
  let c := Real.cos (((geometry.determination sign j).logarithm child z).im)
  let d := P.rate child z.re - P.rate l z.re
  have hd : 0 ≤ d := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps := geometry.epsilon_positive j
  have hlower := cosine_ge_good_of_below geometry hz hjchild hheight hgood herror
  have hwidth := geometry.angular_width sign j z hz
  have hbase : |z.im| * geometry.epsilon j ≤ geometry.constant * c := by
    calc
      _ ≤ (geometry.constant / P.rate j z.re) * geometry.epsilon j :=
        mul_le_mul_of_nonneg_right hwidth heps.le
      _ = geometry.constant * (geometry.epsilon j / P.rate j z.re) := by ring
      _ ≤ geometry.constant * c := mul_le_mul_of_nonneg_left hlower geometry.constant_positive.le
  have hpaid : 2 * |z.im| * d ≤ (2 * geometry.constant / geometry.epsilon j * d) * c := by
    calc
      _ = |z.im| * (2 * d) := by ring
      _ ≤ (geometry.constant * c / geometry.epsilon j) * (2 * d) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ heps).mpr hbase) (by positivity)
      _ = _ := by ring
  have hcos := cosine_le_add_gap_speed geometry hz hjchild hchildl herror.le
  change _ ≤ (1 + 2 * geometry.constant / geometry.epsilon j * d) * c
  dsimp only [c, d] at hpaid ⊢
  nlinarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual later real part has an exponential real-gap factor and only
a polynomial gap-speed loss on the full region below good. -/
theorem realPart_le_mul_gap_factor_of_below (geometry : AngularGeometry P) {sign : Bool}
    {j child l : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hjchild : j ≤ child) (hchildl : child < l)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    ((geometry.determination sign j).scale l z).re ≤
      Real.exp (-(P.referenceLog child z.re - P.referenceLog l z.re) +
        2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) *
        (P.rate child z.re - P.rate l z.re)) *
      ((geometry.determination sign j).scale child z).re := by
  let a := (geometry.determination sign j).logarithm l z
  let b := (geometry.determination sign j).logarithm child z
  let D := -(P.referenceLog child z.re - P.referenceLog l z.re) + 2 * geometry.error.value z.re
  let K := 1 + (2 * geometry.constant / geometry.epsilon j) *
    (P.rate child z.re - P.rate l z.re)
  have hl := abs_le.mp (geometry.angular_real sign j l z (hjchild.trans hchildl.le) hz)
  have hc := abs_le.mp (geometry.angular_real sign j child z hjchild hz)
  have hreal : a.re ≤ D + b.re := by dsimp only [a, b, D]; linarith
  have hexp : Real.exp a.re ≤ Real.exp D * Real.exp b.re := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hreal
  have hcos := cosine_le_mul_gap_speed_of_below geometry hz hjchild hchildl hheight hgood herror
  have hlow := cosine_ge_good_of_below geometry hz hjchild hheight hgood herror
  have hrate := geometry.rates_positive sign j z.re hz.1
  have hcospos : 0 ≤ Real.cos b.im :=
    (div_pos (geometry.epsilon_positive j) hrate).le.trans hlow
  have hgap := geometry.real_rate_order sign j child l z.re hz.1 hchildl
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg zero_le_one (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
        (geometry.epsilon_positive j).le) (sub_nonneg.mpr hgap.le))
  change (Complex.exp a).re ≤ Real.exp D * K * (Complex.exp b).re
  rw [Complex.exp_re, Complex.exp_re]
  calc
    Real.exp a.re * Real.cos a.im ≤ Real.exp a.re * (K * Real.cos b.im) :=
      mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
    _ ≤ (Real.exp D * Real.exp b.re) * (K * Real.cos b.im) :=
      mul_le_mul_of_nonneg_right hexp (mul_nonneg hK hcospos)
    _ = _ := by ring

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
