import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The support of the charge shift
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exponentCoordinates_add (m : ℕ) :
    ∀ ν μ : FlagExponent m,
      exponentCoordinates m (ν + μ) = exponentCoordinates m ν + exponentCoordinates m μ := by
  induction m with
  | zero =>
      intro ν μ
      exact Subsingleton.elim _ _
  | succ m ih =>
      intro ν μ
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact congrFun (ih (ofLex ν).2 (ofLex μ).2) j

private theorem exponentOfCoordinates_add (x y : Space m) :
    exponentOfCoordinates m (x + y) =
      exponentOfCoordinates m x + exponentOfCoordinates m y := by
  apply (exponentCoordinateEquiv m).symm.injective
  change exponentCoordinates m (exponentOfCoordinates m (x + y)) =
    exponentCoordinates m (exponentOfCoordinates m x + exponentOfCoordinates m y)
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_add,
    exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates]

private theorem exponentOfCoordinates_neg (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have hzero : exponentOfCoordinates m (0 : Space m) = 0 := exponentOfCoordinates_zero m
  have h : exponentOfCoordinates m (-x) + exponentOfCoordinates m x = 0 := by
    calc
      exponentOfCoordinates m (-x) + exponentOfCoordinates m x =
          exponentOfCoordinates m (-x + x) := (exponentOfCoordinates_add _ _).symm
      _ = 0 := by simp [hzero]
  exact (add_eq_zero_iff_eq_neg.mp h)

private theorem flagMonomial_mul (x y : Space m) :
    flagMonomial (b := b) m x * flagMonomial (b := b) m y =
      flagMonomial (b := b) m (x + y) := by
  change CoefficientArray.monomial (exponentOfCoordinates m x) *
      CoefficientArray.monomial (exponentOfCoordinates m y) =
    CoefficientArray.monomial (exponentOfCoordinates m (x + y))
  rw [CoefficientArray.monomial_mul, exponentOfCoordinates_add]

private theorem support_two_flagConstants_mul_flagMonomial
    (f g : Space n → ℂ) (x : Space m) :
    Function.support
      ((flagConstant (b := b) m f *
        (flagConstant (b := b) m g * flagMonomial (b := b) m x)).coeff) ⊆
        {exponentOfCoordinates m x} := by
  intro ν hν
  change (flagConstant (b := b) m f *
    (flagConstant (b := b) m g * flagMonomial (b := b) m x)).coeff ν ≠ 0 at hν
  by_contra hνx
  have hνx' : ν ≠ exponentOfCoordinates m x := by simpa using hνx
  simp only [flagConstant, flagMonomial, ← CoefficientArray.single_zero_exponent,
    CoefficientArray.monomial, CoefficientArray.coeff_single_mul,
    CoefficientArray.coeff_single, sub_zero] at hν
  simp [hνx'] at hν

/- Proof sketch. `formalCharge G = formalDecay D (.primary r1) * formalGrowth D e`: for a primary
`e = .primary r0` this is `flagMonomial c₁ * flagConstant _ * (flagMonomial (-c₀) * flagConstant _)`,
i.e. `flagMonomial (c₁ - c₀)` times a constant (`Retest.CoefficientArray.monomial` is `single _ 1`,
`single_mul_single`, coordinate additivity of `exponentOfCoordinates`, constants commute); for an
ordinary `e` it is `flagMonomial c₁` times a constant. A constant times a monomial is supported on
the monomial's exponent by `CoefficientArray.coeff_single_mul`. -/
/-- The charge shift of a flag substitution is supported on one exponent: the outer
clock coefficients minus those of a primary inner clock. -/
theorem formalCharge_support {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {D : RealFlagCoordinates F n b} (G : PrimitiveFlagMap model D) {r1 : Fin G.primaryCount}
    (h1 : G.clockExpression 1 = .primary r1) :
    Function.support (formalCharge G).coeff ⊆
      {exponentOfCoordinates m ((G.primary r1).coefficient -
        match G.clockExpression 0 with
        | .primary r0 => (G.primary r0).coefficient
        | .ordinary _ => 0)} := by
  cases h0 : G.clockExpression 0 with
  | primary r0 =>
      intro ν hν
      have hfactor : formalCharge G =
          flagConstant m (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ)) *
            (flagConstant m (fun t => (Real.exp ((G.primary r0).ordinary.value t) : ℂ)) *
              flagMonomial m ((G.primary r1).coefficient - (G.primary r0).coefficient)) := by
        rw [formalCharge, h1, h0]
        calc
          (flagMonomial m (G.primary r1).coefficient *
              flagConstant m (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ))) *
              (flagMonomial m (-(G.primary r0).coefficient) *
                flagConstant m (fun t => (Real.exp ((G.primary r0).ordinary.value t) : ℂ)))
              = (flagMonomial m (G.primary r1).coefficient *
                  flagMonomial m (-(G.primary r0).coefficient)) *
                  (flagConstant m (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ)) *
                    flagConstant m (fun t => (Real.exp ((G.primary r0).ordinary.value t) : ℂ))) := by
                    ac_rfl
          _ = flagMonomial m ((G.primary r1).coefficient - (G.primary r0).coefficient) *
                (flagConstant m (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ)) *
                  flagConstant m (fun t => (Real.exp ((G.primary r0).ordinary.value t) : ℂ))) := by
                  rw [flagMonomial_mul]
                  simp only [sub_eq_add_neg]
          _ = _ := by ac_rfl
      rw [hfactor] at hν
      have hs := support_two_flagConstants_mul_flagMonomial (m := m) (n := n)
        (b := b)
        (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ))
        (fun t => (Real.exp ((G.primary r0).ordinary.value t) : ℂ))
        ((G.primary r1).coefficient - (G.primary r0).coefficient)
      exact hs hν
  | ordinary v =>
      intro ν hν
      have hfactor : formalCharge G =
          flagConstant m (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ)) *
            (flagConstant m (fun t => (Real.exp (v.value t) : ℂ)) *
              flagMonomial m (G.primary r1).coefficient) := by
        rw [formalCharge, h1, h0]
        simp only [formalDecay, formalGrowth]
        ac_rfl
      rw [hfactor] at hν
      have hs := support_two_flagConstants_mul_flagMonomial (m := m) (n := n)
        (b := b)
        (fun t => (Real.exp (-(G.primary r1).ordinary.value t) : ℂ))
        (fun t => (Real.exp (v.value t) : ℂ))
        (G.primary r1).coefficient
      simpa only [sub_zero] using hs hν

end Hilbert16.AdditiveA
