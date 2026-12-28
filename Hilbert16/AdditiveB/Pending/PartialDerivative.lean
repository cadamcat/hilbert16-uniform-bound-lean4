import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.LateralDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The lateral derivative of a truncated formal family -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `L := T.geometry.logarithm upper q R`, `X := additiveBFormalArguments
T.geometry S upper q R ((z, w, a), u)`, `h := exp (-L w)`. On the extended polygon `L` is
analytic with `L' w = w⁻¹` (`T.geometry.derivative`) and `exp (L w) = w`
(`T.geometry.exponential`), so `w⁻¹ = h`. The lateral arguments at `w'` are the profile scaling of
`X` by `s (w') := L w' - L w`: `additiveBFormalArguments … ((z, w', a), u) =
formalProfileScale S (L w' - L w) X` (unfold `lateralSlowProfiles`; for every weight the factor is
`exp (r_i (L w' - L w))` times the value at `w`; the state and ordinary slots do not move). Hence,
by the chain rule with `formalEuler` (the derivative of `s ↦ c (formalProfileScale S s X)` at `0`)
and `s' (w) = w⁻¹ = h`, each term `exp (-L w') ^ j * c_j (…)` has derivative
`-j h^j h c_j X + h^j h formalEuler S c_j X = h^(j+1) (formalEuler S c_j X - j c_j X)`.
Sum over `j < J` and rewrite as the evaluation at `h` (`Polynomial.eval_mul`, `eval_finset_sum`,
`eval_C`, `eval_X`, `eval_pow`). -/
private lemma lateralSlowProfiles_shift (G : AdditiveLateralGeometry) (S : SlowProfileList)
    {p : ℕ} (upper : Bool) (q R : ℝ) (z w w' : ℂ)
    (a : ComplexSpace (S.count + 1 + p)) (i : Fin (S.count + 1)) :
    lateralSlowProfiles G S upper q R (z, w', a) i =
      Complex.exp ((additiveSlowWeight S i : ℂ) *
        (G.logarithm upper q R w' - G.logarithm upper q R w)) *
        lateralSlowProfiles G S upper q R (z, w, a) i := by
  simp only [lateralSlowProfiles]
  have hlog :
      (if 0 < additiveSlowWeight S i then G.logarithm upper q R w'
        else G.logarithm upper q R w' - G.logarithm upper q R z) =
      (G.logarithm upper q R w' - G.logarithm upper q R w) +
        (if 0 < additiveSlowWeight S i then G.logarithm upper q R w
          else G.logarithm upper q R w - G.logarithm upper q R z) := by
    by_cases hi : 0 < additiveSlowWeight S i <;> simp [hi]
  have hexp :
      Complex.exp ((additiveSlowWeight S i : ℂ) *
        (if 0 < additiveSlowWeight S i then G.logarithm upper q R w'
          else G.logarithm upper q R w' - G.logarithm upper q R z)) =
      Complex.exp ((additiveSlowWeight S i : ℂ) *
        (G.logarithm upper q R w' - G.logarithm upper q R w)) *
        Complex.exp ((additiveSlowWeight S i : ℂ) *
          (if 0 < additiveSlowWeight S i then G.logarithm upper q R w
            else G.logarithm upper q R w - G.logarithm upper q R z)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hlog]
    ring
  rw [hexp]
  ring

private lemma additiveBFormalArguments_shift (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (upper : Bool) (q R : ℝ) (z w w' : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ) :
    additiveBFormalArguments G S upper q R ((z, w', a), u) =
      formalProfileScale S (G.logarithm upper q R w' - G.logarithm upper q R w)
        (additiveBFormalArguments G S upper q R ((z, w, a), u)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [additiveBFormalArguments, formalProfileScale, formalProfiles,
      Fin.append_left]
    exact lateralSlowProfiles_shift G S.slow upper q R z w w' a i
  · simp [additiveBFormalArguments, formalProfileScale, formalProfiles]

private lemma formalEuler_hasDerivAt (S : AdditiveBSpec)
    (f : AdditiveBSlowArguments S → ℂ) (x : AdditiveBSlowArguments S)
    (hf : DifferentiableAt ℂ f x)
    (hscale : DifferentiableAt ℂ (fun s => formalProfileScale S s x) 0) :
    HasDerivAt (fun s => f (formalProfileScale S s x)) (formalEuler S f x) 0 := by
  have hx : formalProfileScale S 0 x = x := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [formalProfileScale, formalProfiles]
  have hf' : DifferentiableAt ℂ f (formalProfileScale S 0 x) := by
    rw [hx]
    exact hf
  have hcomp : DifferentiableAt ℂ (fun s => f (formalProfileScale S s x)) 0 := by
    exact hf'.comp 0 hscale
  simpa [formalEuler] using hcomp.hasDerivAt

/-- The truncation of order `J` of a formal family, along the lateral variable, has derivative
`h (D_X - j)` of its slow coefficients at `h = exp (-log w)`: the weighted Euler operator of the
profiles carries the motion of the lateral arguments. Source: `06-additive.tex:475–493`. -/
theorem residualPartialFamily_hasDerivAt {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (c : AdditiveBFormalArray S) (kind : Bool) (J : ℕ) (upper : Bool) (q R : ℝ)
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (μ : AdditiveFastIndex S)
    (z w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ)
    (hw : w ∈ T.geometry.domain upper q R)
    (hc : ∀ j < J, DifferentiableAt ℂ (c kind μ j)
      (additiveBFormalArguments T.geometry S upper q R ((z, w, a), u))) :
    HasDerivAt (fun w' => residualPartialFamily T c kind J upper q R μ ((z, w', a), u))
      ((Polynomial.X * residualTruncation (fun j =>
          formalEuler S (c kind μ j)
              (additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)) -
            (j : ℂ) * c kind μ j
              (additiveBFormalArguments T.geometry S upper q R ((z, w, a), u))) J).eval
        (Complex.exp (-T.geometry.logarithm upper q R w))) w := by
  let G := T.geometry
  let L := G.logarithm upper q R
  let X := additiveBFormalArguments G S upper q R ((z, w, a), u)
  let H := Complex.exp (-L w)
  have hL : HasDerivAt L w⁻¹ w := G.derivative upper q R w hq hR hw
  have hexpL : Complex.exp (L w) = w := G.exponential upper q R w hq hR hw
  have hinv : H = w⁻¹ := by
    dsimp [H, L]
    rw [Complex.exp_neg, hexpL]
  have hscale : DifferentiableAt ℂ (fun s => formalProfileScale S s X) 0 := by
    apply differentiableAt_pi.mpr
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [formalProfileScale, formalProfiles, Fin.append_left]
      fun_prop
    · simp [formalProfileScale, formalProfiles, Fin.append_right]
  have hcoef (j : ℕ) (hj : j < J) :
      HasDerivAt (fun w' => c kind μ j
        (additiveBFormalArguments G S upper q R ((z, w', a), u)))
        (formalEuler S (c kind μ j) X * w⁻¹) w := by
    have heuler := formalEuler_hasDerivAt S (c kind μ j) X (hc j hj) hscale
    have hshift : HasDerivAt (fun w' => L w' - L w) w⁻¹ w := by
      simpa [L] using hL.sub_const (L w)
    have hcomp := HasDerivAt.comp_of_eq w heuler hshift (by simp [L])
    have hfun : (fun w' => c kind μ j
        (additiveBFormalArguments G S upper q R ((z, w', a), u))) =
      (fun w' => c kind μ j
        (formalProfileScale S (L w' - L w) X)) := by
      funext w'
      rw [additiveBFormalArguments_shift]
    rw [hfun]
    simpa [Function.comp_def] using hcomp
  have hbase : HasDerivAt (fun w' => Complex.exp (-L w')) (-(H ^ 2)) w := by
    have h := hL.neg.cexp
    have hderiv : Complex.exp (-L w) * (-w⁻¹) = -(H ^ 2) := by
      change H * (-w⁻¹) = -(H ^ 2)
      rw [← hinv]
      ring
    exact h.congr_deriv hderiv
  have hpow (j : ℕ) :
      HasDerivAt (fun w' => Complex.exp (-L w') ^ j)
        (-((j : ℂ) * H ^ (j + 1))) w := by
    have hp := hbase.pow j
    by_cases hj0 : j = 0
    · subst j
      simpa only [pow_zero, Nat.cast_zero, zero_mul, neg_zero] using
        (hasDerivAt_const w (1 : ℂ))
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hpow_eq : (j - 1) + 2 = j + 1 := by omega
      have hderiv :
          (j : ℂ) * Complex.exp (-L w) ^ (j - 1) * (-(H ^ 2)) =
            -((j : ℂ) * H ^ (j + 1)) := by
        change (j : ℂ) * H ^ (j - 1) * (-(H ^ 2)) =
          -((j : ℂ) * H ^ (j + 1))
        calc
          (j : ℂ) * H ^ (j - 1) * (-(H ^ 2)) =
              -((j : ℂ) * (H ^ (j - 1) * H ^ 2)) := by ring
          _ = -((j : ℂ) * H ^ ((j - 1) + 2)) := by rw [← pow_add]
          _ = -((j : ℂ) * H ^ (j + 1)) := by rw [hpow_eq]
      exact (hp.congr_deriv hderiv)
  have hterm (j : ℕ) (hj : j < J) :
      HasDerivAt (fun w' => Complex.exp (-L w') ^ j *
        c kind μ j (additiveBFormalArguments G S upper q R ((z, w', a), u)))
        (H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X)) w := by
    have hm := (hpow j).mul (hcoef j hj)
    have hderiv :
        (-( (j : ℂ) * H ^ (j + 1)) *
            c kind μ j (additiveBFormalArguments G S upper q R ((z, w, a), u)) +
          Complex.exp (-L w) ^ j *
            (formalEuler S (c kind μ j) X * w⁻¹)) =
        H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X) := by
      change (-( (j : ℂ) * H ^ (j + 1)) * c kind μ j X +
          H ^ j * (formalEuler S (c kind μ j) X * w⁻¹)) =
        H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X)
      rw [← hinv, pow_succ]
      ring
    have hmul' := hm.congr_deriv hderiv
    have hfun : (fun w' => Complex.exp (-L w') ^ j) *
        (fun w' => c kind μ j
          (additiveBFormalArguments G S upper q R ((z, w', a), u))) =
      (fun w' => Complex.exp (-L w') ^ j *
        c kind μ j (additiveBFormalArguments G S upper q R ((z, w', a), u))) := by
      funext w'
      rfl
    rw [← hfun]
    simpa [X] using hmul'
  have hsum : HasDerivAt
      (fun w' => ∑ j ∈ Finset.range J,
        Complex.exp (-L w') ^ j *
          c kind μ j (additiveBFormalArguments G S upper q R ((z, w', a), u)))
      (∑ j ∈ Finset.range J,
        H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X)) w := by
    refine HasDerivAt.fun_sum (u := Finset.range J) ?_
    intro j hj
    exact hterm j (Finset.mem_range.mp hj)
  have hpoly :
      (∑ j ∈ Finset.range J,
        H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X)) =
      (Polynomial.X * residualTruncation (fun j =>
        formalEuler S (c kind μ j) X - (j : ℂ) * c kind μ j X) J).eval H := by
    simp [residualTruncation, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, pow_succ,
      Finset.mul_sum, mul_comm, mul_assoc]
  have hresult : HasDerivAt
      (fun w' => residualPartialFamily T c kind J upper q R μ ((z, w', a), u))
      (∑ j ∈ Finset.range J,
        H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X)) w := by
    simpa [residualPartialFamily] using hsum
  have htarget :
      (∑ j ∈ Finset.range J,
        H ^ (j + 1) * (formalEuler S (c kind μ j) X -
          (j : ℂ) * c kind μ j X)) =
        (Polynomial.X * residualTruncation (fun j =>
          formalEuler S (c kind μ j)
              (additiveBFormalArguments T.geometry S upper q R ((z, w, a), u)) -
            (j : ℂ) * c kind μ j
              (additiveBFormalArguments T.geometry S upper q R ((z, w, a), u))) J).eval
          (Complex.exp (-T.geometry.logarithm upper q R w)) := by
    simpa [H, L, G, X] using hpoly
  exact hresult.congr_deriv htarget

end Hilbert16.AdditiveB
