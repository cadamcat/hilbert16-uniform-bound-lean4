import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Shifting all costs of an exponential convolution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Induction on `l` generalizing `M`, with the three cases of the definition
(`[]`: both sides `0`; `[a]`: `Complex.exp_add`; `a :: b :: tail`: unfold one step, use the
hypothesis at `M * (1 - t)` under `intervalIntegral.integral_congr`, then
`exp (-(a + c) (M t)) * exp (-c (M (1 - t))) = exp (-c M) * exp (-a (M t))` by `← Complex.exp_add`
and `ring_nf`, and pull the constant out with `intervalIntegral.integral_const_mul`). -/
/-- Adding one constant to all costs multiplies the convolution by its exponential. -/
theorem exponentialConvolution_map_add (l : List ℂ) (c M : ℂ) :
    exponentialConvolution (l.map (· + c)) M = Complex.exp (-c * M) * exponentialConvolution l M := by
  induction l generalizing M with
  | nil => simp [exponentialConvolution]
  | cons a l ih =>
    cases l with
    | nil =>
      change Complex.exp (-(a + c) * M) =
        Complex.exp (-c * M) * Complex.exp (-a * M)
      rw [← Complex.exp_add]
      congr 1; ring
    | cons b tail =>
      change M * ∫ t in (0 : ℝ)..1,
          Complex.exp (-(a + c) * (M * (t : ℂ))) *
            exponentialConvolution ((b :: tail).map (· + c))
              (M * (1 - (t : ℂ))) =
        Complex.exp (-c * M) *
          (M * ∫ t in (0 : ℝ)..1,
            Complex.exp (-a * (M * (t : ℂ))) *
              exponentialConvolution (b :: tail) (M * (1 - (t : ℂ))))
      have hexp (t : ℝ) :
          Complex.exp (-(a + c) * (M * (t : ℂ))) *
              Complex.exp (-c * (M * (1 - (t : ℂ)))) =
            Complex.exp (-c * M) * Complex.exp (-a * (M * (t : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      have hintegrand (t : ℝ) :
          Complex.exp (-(a + c) * (M * (t : ℂ))) *
              exponentialConvolution ((b :: tail).map (· + c))
                (M * (1 - (t : ℂ))) =
            Complex.exp (-c * M) *
              (Complex.exp (-a * (M * (t : ℂ))) *
                exponentialConvolution (b :: tail) (M * (1 - (t : ℂ)))) := by
        rw [ih (M * (1 - (t : ℂ)))]
        calc
          _ = (Complex.exp (-(a + c) * (M * (t : ℂ))) *
              Complex.exp (-c * (M * (1 - (t : ℂ))))) *
                exponentialConvolution (b :: tail) (M * (1 - (t : ℂ))) := by ring
          _ = (Complex.exp (-c * M) * Complex.exp (-a * (M * (t : ℂ)))) *
                exponentialConvolution (b :: tail) (M * (1 - (t : ℂ))) := by rw [hexp]
          _ = _ := by ring
      calc
        _ = M * ∫ t in (0 : ℝ)..1,
            Complex.exp (-c * M) *
              (Complex.exp (-a * (M * (t : ℂ))) *
                exponentialConvolution (b :: tail) (M * (1 - (t : ℂ)))) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro t _
          exact hintegrand t
        _ = M * (Complex.exp (-c * M) *
            ∫ t in (0 : ℝ)..1,
              Complex.exp (-a * (M * (t : ℂ))) *
                exponentialConvolution (b :: tail) (M * (1 - (t : ℂ)))) := by
          congr 1
          exact intervalIntegral.integral_const_mul _ _
        _ = _ := by ring

end Hilbert16.MixedLayers
