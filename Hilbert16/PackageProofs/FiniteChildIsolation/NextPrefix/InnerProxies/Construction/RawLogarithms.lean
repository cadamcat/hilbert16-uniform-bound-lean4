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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Raw Logarithms

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- Successively interpolate the next value with its selected cutoff. -/
def successiveInterpolation (f χ : ℕ → ℂ) : ℕ → ℂ
  | 0 => f 0
  | q + 1 => (1 - χ q) * successiveInterpolation f χ q + χ q * f (q + 1)

end

section

/-- Every earlier collar ends strictly before every later collar begins. -/
theorem collar_edges_separated {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j < l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u <
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  let prev : Fin m := ⟨l.val - 1, by have := l.isLt; omega⟩
  have hprev : prev.val + 1 < m := by
    have := l.isLt
    change j.val < l.val at hjl
    dsimp only [prev]
    omega
  have hnext : (⟨prev.val + 1, hprev⟩ : Fin m) = l := by
    apply Fin.ext
    change j.val < l.val at hjl
    dsimp only [prev]
    omega
  have hnest := geometry.contours_nested sign prev hprev u hu
  rw [hnext] at hnest
  have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
  have hp : (geometry.room sign prev).start < u := by rwa [geometry.common_start]
  have horder := ((geometry.room sign j).ordered u hs).2.1
  have hside := (geometry.room sign j).side_positive u hs
  have hprevside := (geometry.room sign prev).side_positive u hp
  have hle : j ≤ prev := by change j.val ≤ l.val - 1; change j.val < l.val at hjl; omega
  have hmono := (side_height_strictMono geometry sign hu).monotone hle
  linarith

end

section

/-- successiveInterpolation zero tail. -/
theorem successiveInterpolation_zero_tail (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j ≤ q) (hzero : ∀ a, j ≤ a → a < q → χ a = 0) :
    successiveInterpolation f χ q = successiveInterpolation f χ j := by
  induction q with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ q ih =>
    by_cases hj : j = q + 1
    · subst j; rfl
    · have hle : j ≤ q := by omega
      rw [successiveInterpolation, hzero q hle (Nat.lt_succ_self q)]
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        ih hle (fun a hja haq => hzero a hja (haq.trans (Nat.lt_succ_self q)))

end

section

/-- A preceding cutoff equal to one and a zero tail select exactly the
prescribed pure value. -/
theorem successiveInterpolation_on_piece (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j ≤ q) (hprevious : 0 < j → χ (j - 1) = 1)
    (hzero : ∀ a, j ≤ a → a < q → χ a = 0) :
    successiveInterpolation f χ q = f j := by
  rw [successiveInterpolation_zero_tail f χ hjq hzero]
  cases j with
  | zero => rfl
  | succ j =>
    have hχ : χ j = 1 := by simpa only [Nat.add_sub_cancel] using hprevious (by omega)
    simp only [successiveInterpolation, hχ, sub_self, zero_mul, one_mul, zero_add]

end

section

/-- When only one cutoff varies, the finite recursion is its actual
two-piece interpolation. -/
theorem successiveInterpolation_on_join (f χ : ℕ → ℂ) {j q : ℕ}
    (hjq : j < q) (hprevious : 0 < j → χ (j - 1) = 1)
    (hzero : ∀ a, j < a → a < q → χ a = 0) :
    successiveInterpolation f χ q = (1 - χ j) * f j + χ j * f (j + 1) := by
  rw [successiveInterpolation_zero_tail f χ (Nat.succ_le_of_lt hjq)
    (fun a hja haq => hzero a (by omega) haq), successiveInterpolation]
  rw [successiveInterpolation_on_piece f χ le_rfl hprevious (by omega)]

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
