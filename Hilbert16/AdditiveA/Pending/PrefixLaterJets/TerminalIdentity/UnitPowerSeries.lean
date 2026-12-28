import Hilbert16.AdditiveA.Pending.FlagEvaluationSeries
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The flag evaluation of a real power of a unit -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- The derivative of `x ↦ (1 + x) ^ c` at a point `w` where `1 + w` lies in the slit plane. -/
private theorem unitPower_hasDerivAt_cpow (c w : ℂ) (hw : 1 + w ∈ Complex.slitPlane) :
    HasDerivAt (fun x : ℂ => (1 + x) ^ c) (c * (1 + w) ^ (c - 1)) w := by
  have h := ((hasDerivAt_id' w).const_add 1).cpow_const (c := c) hw
  simpa using h

/-- The `n`-th iterated derivative of `x ↦ (1 + x) ^ a` is `a (a - 1) ⋯ (a - n + 1) (1 + x) ^ (a - n)`
on the set where `1 + x` lies in the slit plane. -/
private theorem unitPower_iteratedDeriv_cpow (a : ℂ) (n : ℕ) :
    ∀ w : ℂ, 1 + w ∈ Complex.slitPlane →
      iteratedDeriv n (fun x : ℂ => (1 + x) ^ a) w =
        (descPochhammer ℂ n).eval a * (1 + w) ^ (a - n) := by
  induction n with
  | zero =>
    intro w _
    simp
  | succ n ih =>
    intro w hw
    have hU : IsOpen {x : ℂ | 1 + x ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.add continuous_id)
    have hev : iteratedDeriv n (fun x : ℂ => (1 + x) ^ a) =ᶠ[nhds w]
        fun x : ℂ => (descPochhammer ℂ n).eval a * (1 + x) ^ (a - n) := by
      filter_upwards [hU.mem_nhds hw] with x hx
      exact ih x hx
    have hd : HasDerivAt (fun x : ℂ => (descPochhammer ℂ n).eval a * (1 + x) ^ (a - n))
        ((descPochhammer ℂ n).eval a * ((a - n) * (1 + w) ^ (a - n - 1))) w :=
      (unitPower_hasDerivAt_cpow (a - n) w hw).const_mul _
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, descPochhammer_succ_right]
    have hexp : a - ((n + 1 : ℕ) : ℂ) = a - n - 1 := by
      push_cast
      ring
    rw [hexp]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    ring

/-- The real binomial coefficient, as a complex number, is `(n !)⁻¹` times the descending Pochhammer
symbol at the complex point. -/
private theorem binomialCoefficient_eq_descPochhammer (α : ℝ) (n : ℕ) :
    binomialCoefficient α n = (n.factorial : ℂ)⁻¹ * (descPochhammer ℂ n).eval (α : ℂ) := by
  have hcast : (((descPochhammer ℝ n).eval α : ℝ) : ℂ) = (descPochhammer ℂ n).eval (α : ℂ) := by
    rw [← descPochhammer_map Complex.ofRealHom n, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply Complex.ofRealHom α).symm
  unfold binomialCoefficient
  rw [Complex.ofReal_div, Complex.ofReal_natCast, hcast, div_eq_inv_mul]

/-- The unit power is the complex power `(1 + z) ^ α` on the slit plane. -/
private theorem unitPower_eq_cpow (α : ℝ) (z : ℂ) (hz : 1 + z ∈ Complex.slitPlane) :
    unitPower α z = (1 + z) ^ (α : ℂ) := by
  have hne : (1 + z) ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [unitPower, Complex.cpow_def_of_ne_zero hne, mul_comm]

/-- The binomial series of `z ↦ exp (α log (1 + z))` converges to it on the unit disc, with the real
binomial coefficients as coefficients. -/
private theorem unitPower_hasSum_binomialCoefficient (α : ℝ) (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun j => binomialCoefficient α j * z ^ j) (unitPower α z) := by
  have hslit : ∀ w : ℂ, w ∈ Metric.ball (0 : ℂ) 1 → 1 + w ∈ Complex.slitPlane := by
    intro w hw
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw)
  have hdiff : DifferentiableOn ℂ (fun x : ℂ => (1 + x) ^ (α : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    fun w hw =>
      ((unitPower_hasDerivAt_cpow (α : ℂ) w (hslit w hw)).differentiableAt).differentiableWithinAt
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have hterm : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • (z - 0) ^ n •
      iteratedDeriv n (fun x : ℂ => (1 + x) ^ (α : ℂ)) 0 = binomialCoefficient α n * z ^ n := by
    intro n
    have h0 : iteratedDeriv n (fun x : ℂ => (1 + x) ^ (α : ℂ)) 0 =
        (descPochhammer ℂ n).eval (α : ℂ) := by
      rw [unitPower_iteratedDeriv_cpow (α : ℂ) n 0 (hslit 0 (Metric.mem_ball_self zero_lt_one)),
        add_zero, Complex.one_cpow, mul_one]
    rw [h0, binomialCoefficient_eq_descPochhammer, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  have hfun : (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z - 0) ^ n •
      iteratedDeriv n (fun x : ℂ => (1 + x) ^ (α : ℂ)) 0) =
      fun n : ℕ => binomialCoefficient α n * z ^ n :=
    funext hterm
  rw [hfun] at hT
  rw [unitPower_eq_cpow α z (hslit z hz)]
  exact hT

/-- The flag evaluation of `(1 + θ)^α = exp (α log (1 + θ))` for a small-analytic `θ` vanishing at zero
small arguments is the binomial series of the flag evaluation of `θ`.

Proof sketch. Apply `constantSeries_flagEvaluation` (`AdditiveA/Pending/FlagEvaluationSeries.lean:830`)
with `ρ = 1`, `c = binomialCoefficient α`, `g = unitPower α` (`PrefixShiftsBase.lean:1517`). For
`‖z‖ < 1`: `Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))`
(`Mathlib/Analysis/Analytic/Binomial.lean:101`) gives `HasSum (fun j => binomialSeries ℂ a j (fun _ => z))
((1 + z) ^ a)` (`HasFPowerSeriesOnBall.hasSum`, `z ∈ EMetric.ball 0 1`); `binomialSeries_apply` turns the
terms into `Ring.choose a j • z ^ j` (`List.prod_ofFn`, `Finset.prod_const`); `1 + z ≠ 0`, so
`(1 + z) ^ a = exp (log (1 + z) * a) = unitPower α z` (`Complex.cpow_def_of_ne_zero`, `mul_comm`); and
`binomialCoefficient α j = Ring.choose (α : ℂ) j`: `binomialCoefficient` (`TerminalArray.lean:53`) is
`((descPochhammer ℝ j).eval α / j! : ℝ)`, and `Ring.choose_eq_smul`/`descPochhammer_eval_eq_...` with
`Ring.choose` cast compatibility (`Binomial.lean:42`, `↑(Ring.choose a n) = Ring.choose (a : ℂ) n` for
real `a`) give the identity (push the casts with `Complex.ofReal_div`, `Complex.ofReal_natCast`).
Source: `06-additive.tex:1185–1196`. -/
theorem flagEvaluation_unitPower (P : FlagPresentation E)
    {θ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hθ : P.SmallAnalytic θ)
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) (α : ℝ) :
    P.flagEvaluation (fun y => unitPower α (θ y)) =
      constantSeries (binomialCoefficient α) (P.flagEvaluation θ) :=
  (constantSeries_flagEvaluation P hθ hθ0 (c := binomialCoefficient α) (g := unitPower α)
    (ρ := 1) zero_lt_one (fun z hz => unitPower_hasSum_binomialCoefficient α z hz)).symm

end Hilbert16.AdditiveA
