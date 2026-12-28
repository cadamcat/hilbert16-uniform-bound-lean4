import Mathlib.Analysis.SpecialFunctions.Exponential
import Hilbert16.Blueprint.Controls
/-!
# Iterated real jets of a constant-weighted exponential affine function

The `a`-th iterated real derivative of a constant multiple of a complex
exponential of a real affine argument is the `(-1) ^ a` multiple of the
same function. This is the jet computation for exponentially damped
ordinary anchor data.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Iterated differentiation pulls one `-1` factor per step from the
negated affine exponent.
Sketch: induction on `a`. The base case is `deriv ^[0]`. For the step,
the inner function has an explicit `HasDerivAt` (chain rule for the
complex exponential composed with the affine map, scaled by the
constant), `HasDerivAt.deriv` turns it into a `deriv` equation matching
`realJet`, and the negation contributes the next `-1` factor. -/
private lemma hasFDerivAt_restrictScalars {f : ℂ → ℂ} {f' : ℂ →L[ℂ] ℂ} {z : ℂ}
    (h : HasFDerivAt f f' z) :
    HasFDerivAt f (f'.restrictScalars ℝ) z :=
  HasFDerivAt.of_isLittleO h.isLittleO

private lemma complex_exp_hasDerivAt (z : ℂ) : HasDerivAt Complex.exp (Complex.exp z) z := by
  rw [Complex.exp_eq_exp_ℂ]
  exact hasDerivAt_exp

private lemma hasFDerivAt_affine (w : ℝ) (u : ℝ) :
    HasFDerivAt (fun v : ℝ => -(((v : ℝ) : ℂ) - (w : ℂ))) (-Complex.ofRealCLM) u := by
  have h1 : HasFDerivAt (fun v : ℝ => (v : ℂ)) Complex.ofRealCLM u := Complex.ofRealCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun _ : ℝ => (w : ℂ)) 0 u := hasFDerivAt_const (𝕜 := ℝ) (w : ℂ) u
  have h3 := h1.sub h2
  have h4 := h3.neg
  rw [sub_zero] at h4
  exact h4

private lemma hasDerivAt_anchor (c : ℂ) (w : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => c * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ))))
      ((-1 : ℂ) * c * Complex.exp (-(((u : ℝ) : ℂ) - (w : ℂ)))) u := by
  let z : ℂ := -(((u : ℝ) : ℂ) - (w : ℂ))
  have h_exp_ℂ : HasFDerivAt Complex.exp (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)) z :=
    hasDerivAt_iff_hasFDerivAt.mp (complex_exp_hasDerivAt z)
  have h_exp_ℝ : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ) z :=
    hasFDerivAt_restrictScalars h_exp_ℂ
  have h_aff := hasFDerivAt_affine w u
  have h_comp1 := HasFDerivAt.comp u h_exp_ℝ h_aff
  let mulCLM : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ
  have h_eq : (fun y : ℂ => c * y) = (⇑mulCLM) := by
    ext y
    dsimp [mulCLM]
    rw [mul_comm]
  have h_mul : HasFDerivAt (fun y : ℂ => c * y) mulCLM (Complex.exp z) := by
    rw [h_eq]
    exact mulCLM.hasFDerivAt
  have h_comp2 := HasFDerivAt.comp u h_mul h_comp1
  rw [hasFDerivAt_iff_hasDerivAt] at h_comp2
  have h_val : (mulCLM.comp (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ).comp
      (-Complex.ofRealCLM))) 1 = (-1 : ℂ) * c * Complex.exp z := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hc : (-Complex.ofRealCLM) 1 = (-1 : ℂ) := by
      show - (Complex.ofRealCLM 1) = (-1 : ℂ)
      simp
    have hb : ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ) (-1 : ℂ) = - Complex.exp z := by
      show (-1 : ℂ) • Complex.exp z = - Complex.exp z
      simp
    have ha : mulCLM (- Complex.exp z) = (-1 : ℂ) * c * Complex.exp z := by
      show (- Complex.exp z) • c = (-1 : ℂ) * c * Complex.exp z
      simp only [smul_eq_mul]
      ring
    rw [hc, hb, ha]
  rw [h_val] at h_comp2
  exact h_comp2

private lemma deriv_anchor (c : ℂ) (w : ℝ) :
    deriv (fun v : ℝ => c * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ)))) =
      (fun v : ℝ => ((-1 : ℂ) * c) * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ)))) := by
  ext u
  exact (hasDerivAt_anchor c w u).deriv

private lemma realJet_anchor_fun (w : ℝ) (a : ℕ) (c : ℂ) :
    realJet a (fun v : ℝ => c * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ)))) =
      fun v : ℝ => (-1 : ℂ) ^ a * c * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ))) := by
  induction a generalizing c with
  | zero =>
    ext v
    dsimp [realJet]
    simp only [pow_zero, one_mul]
  | succ a ih =>
    change realJet a (deriv (fun v : ℝ => c * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ))))) = _
    rw [deriv_anchor]
    rw [ih ((-1 : ℂ) * c)]
    ext v
    simp only [pow_succ]
    ring

theorem anchorJetFormula (c : ℂ) (w : ℝ) (a : ℕ) (u : ℝ) :
    realJet a (fun v : ℝ => c * Complex.exp (-(((v : ℝ) : ℂ) - (w : ℂ)))) u
      = (-1 : ℂ) ^ a * c * Complex.exp (-(((u : ℝ) : ℂ) - (w : ℂ))) := by
  rw [realJet_anchor_fun]


end Hilbert16.ExponentialMonomial
