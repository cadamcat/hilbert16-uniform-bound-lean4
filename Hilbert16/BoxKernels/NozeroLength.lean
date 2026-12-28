import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.ChartDerivative
import Hilbert16.Challenge
/-!
# Logarithmic length of a zero-power nozero passage

When the clock power vanishes, the bin integral is the product of the
positive amplitude and the logarithmic length. That length is the absolute
change of `log τ` between the endpoints of the subarc, so the normalized
coefficient `b = B L` is at most the bin width over the factor margin.
Source: 10-terminal.tex:155–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set MeasureTheory
open scoped Topology Interval

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

private theorem abs_eq_one_of_sq_eq_one {u : ℝ} (hu : u ^ 2 = 1) : |u| = 1 := by
  have hfac : (u - 1) * (u + 1) = 0 := by
    have : (u - 1) * (u + 1) = u ^ 2 - 1 := by ring
    linarith [this, hu]
  rcases mul_eq_zero.mp hfac with h | h
  · rw [show u = 1 by linarith]
    norm_num
  · rw [show u = -1 by linarith]
    norm_num

/-- For clock power zero, the integrated nozero weight is the amplitude times
the logarithmic length, and that product is at most `h / c`. -/
theorem nozero_zero_power_coefficient {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (c h : ℝ) (hc : 0 < c)
    (hnozero : ∀ x ∈ P.region,
      c ≤ |N.factor.value (chartParameter x)
        (N.profiles.value (chartParameter x) (P.coordinate x).1 1) (P.coordinate x).2|)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish)
    (hbin : |(P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2 -
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2| ≤ h) :
    N.amplitude (A.parameter V) *
      (∫ t in start..finish,
        |P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))| /
          (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve t)))).1) ≤
      h / c := by
  let p := A.parameter V
  let x : ℝ → Space (a + 2) := fun t => Fin.append p (planeCoordinates (curve t))
  let τ : ℝ → ℝ := fun t => (P.coordinate (x t)).1
  let vel : ℝ → ℝ := fun t => P.clockVelocity (x t)
  have hbound := nozero_box_log_integral N c h hc hnozero subarc hbin
  have hfun :
      (fun t =>
        |P.clockVelocity (Fin.append p (planeCoordinates (curve t)))| /
          (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1 *
          N.amplitude p *
          Real.rpow (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1
            (N.clockPower : ℝ)) =
        fun t => N.amplitude p * (|vel t| / τ t) := by
    ext t
    simp only [hpow, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, vel, τ, x, mul_one]
    ring
  rw [hfun] at hbound
  rwa [intervalIntegral.integral_const_mul] at hbound

/-- The logarithmic length is the absolute change of `log τ` on the subarc. -/
theorem nozero_clock_log_length (P : ScalarIdentityPiece A)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish) :
    (∫ t in start..finish,
      |P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))| /
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve t)))).1) =
      |Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1 -
        Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1| := by
  let p := A.parameter V
  have hrecovery : A.field p = V := A.recovery V subarc.degree
  let x : ℝ → Space (a + 2) := fun t => Fin.append p (planeCoordinates (curve t))
  let τ : ℝ → ℝ := fun t => (P.coordinate (x t)).1
  let vel : ℝ → ℝ := fun t => P.clockVelocity (x t)
  have hx (t : ℝ) (ht : t ∈ Icc start finish) : x t ∈ P.region :=
    subarc.admissible t ht
  have hτpos (t : ℝ) (ht : t ∈ Icc start finish) : 0 < τ t :=
    P.positive_clock (x t) (hx t ht)
  have hcurve (t : ℝ) : HasDerivAt curve ((A.field p).toFun (curve t)) t := by
    simpa [hrecovery] using subarc.solution t
  have hτderiv (t : ℝ) (ht : t ∈ Icc start finish) : HasDerivAt τ (vel t) t := by
    simpa [τ, vel, x] using chartClock_hasDerivAt P p (hcurve t) (hx t ht)
  have hτcont : ContinuousOn τ (Icc start finish) :=
    fun t ht => (hτderiv t ht).continuousAt.continuousWithinAt
  have hvelcont : ContinuousOn vel (Icc start finish) := by
    simpa [vel, x] using
      (chartClockVelocity_continuousOn P p).comp'
        (fun t ht => (hcurve t).continuousAt.continuousWithinAt)
        (fun t ht => by simpa [x] using hx t ht)
  have hnevel : ∀ t ∈ Icc start finish, vel t ≠ 0 := fun t ht =>
    P.clock_nonzero (x t) (hx t ht)
  obtain ⟨σ, hσ, hvelsign⟩ := exists_sign_on_Icc subarc.ordered.le hvelcont hnevel
  have hweight : ContinuousOn (fun t => |vel t| / τ t) (Icc start finish) := by
    intro t ht
    have habs : ContinuousWithinAt (fun s => |vel s|) (Icc start finish) t := by
      simpa only [Function.comp_def] using
        (continuous_abs.continuousAt.comp_continuousWithinAt (hvelcont t ht))
    exact habs.div (hτcont t ht) (hτpos t ht).ne'
  have hlog (t : ℝ) (ht : t ∈ Icc start finish) :
      HasDerivAt (fun s => σ * Real.log (τ s)) (|vel t| / τ t) t := by
    have hder := (hτderiv t ht).log (hτpos t ht).ne'
    have hmul := hder.const_mul σ
    have hcoeff : σ * (vel t / τ t) = |vel t| / τ t := by
      rw [← mul_div_assoc, hvelsign t ht]
    simpa only [Function.comp_def, hcoeff] using hmul
  have hint : IntervalIntegrable (fun t => |vel t| / τ t) volume start finish :=
    hweight.intervalIntegrable_of_Icc subarc.ordered.le
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => σ * Real.log (τ s))
    (by simpa only [uIcc_of_le subarc.ordered.le] using hlog) hint
  have hval :
      (∫ t in start..finish, |vel t| / τ t) =
        σ * (Real.log (τ finish) - Real.log (τ start)) := by
    rw [hid]
    ring
  have hnn : 0 ≤ ∫ t in start..finish, |vel t| / τ t := by
    refine intervalIntegral.integral_nonneg (μ := volume) subarc.ordered.le ?_
    intro t ht
    exact div_nonneg (abs_nonneg _) (hτpos t ht).le
  have hσabs : |σ| = 1 := abs_eq_one_of_sq_eq_one hσ
  have hleft :
      (∫ t in start..finish,
        |P.clockVelocity (Fin.append p (planeCoordinates (curve t)))| /
          (P.coordinate (Fin.append p (planeCoordinates (curve t)))).1) =
        ∫ t in start..finish, |vel t| / τ t := by
    rfl
  rw [hleft, hval]
  calc
    σ * (Real.log (τ finish) - Real.log (τ start))
      = |σ * (Real.log (τ finish) - Real.log (τ start))| := by
          rw [abs_of_nonneg]
          rwa [hval] at hnn
    _ = |Real.log (τ finish) - Real.log (τ start)| := by
          rw [abs_mul, hσabs, one_mul]
    _ = |Real.log (P.coordinate (Fin.append (A.parameter V)
          (planeCoordinates (curve finish)))).1 -
        Real.log (P.coordinate (Fin.append (A.parameter V)
          (planeCoordinates (curve start)))).1| := by
          rfl

/-- The normalized coefficient `amplitude * |Δ log τ|` is at most `h / c`. -/
theorem nozero_zero_power_log_bound {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (hpow : N.clockPower = 0) (c h : ℝ) (hc : 0 < c)
    (hnozero : ∀ x ∈ P.region,
      c ≤ |N.factor.value (chartParameter x)
        (N.profiles.value (chartParameter x) (P.coordinate x).1 1) (P.coordinate x).2|)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (subarc : ScalarSubarc P V curve start finish)
    (hbin : |(P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2 -
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2| ≤ h) :
    N.amplitude (A.parameter V) *
      |Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1 -
        Real.log (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1| ≤
      h / c := by
  have hcoef := nozero_zero_power_coefficient N hpow c h hc hnozero subarc hbin
  have hlen := nozero_clock_log_length P subarc
  simpa [hlen] using hcoef

#print axioms nozero_zero_power_coefficient
#print axioms nozero_clock_log_length
#print axioms nozero_zero_power_log_bound

end Hilbert16.BoxKernels
