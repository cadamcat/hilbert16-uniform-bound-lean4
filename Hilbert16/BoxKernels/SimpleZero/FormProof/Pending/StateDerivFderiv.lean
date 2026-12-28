import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# The state derivative as a partial derivative
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives

/-
Proof sketch:
`setStateC w ζ = w + (ζ - w (Fin.last _)) • Pi.single (Fin.last _) 1` (funext;
`Function.update_apply`, `Pi.single_apply`). The map `ζ ↦ w + (ζ - w last) • e` has derivative
`e`; compose with `hF.hasFDerivAt` (`HasFDerivAt.comp_hasDerivAt`) at `ζ = w last` and conclude
with `HasDerivAt.deriv`. Compare `deriv_affine_comp'` in BoxKernels/UniformCauchyBounds.lean.
-/
/-- The state derivative is the partial derivative in the last coordinate. -/
theorem stateDeriv_eq_fderiv {k r : ℕ} {F : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hF : DifferentiableAt ℂ F w) :
    stateDeriv F w = fderiv ℂ F w (Pi.single (Fin.last _) 1) := by
  let e : ComplexSpace (k + r + 1) := Pi.single (Fin.last _) 1
  let L : ℂ → ComplexSpace (k + r + 1) := fun ζ =>
    w + (ζ - w (Fin.last _)) • e
  have hset (ζ : ℂ) : setStateC w ζ = L ζ := by
    ext i
    by_cases hi : i = Fin.last _
    · subst i
      simp [L, e, setStateC]
    · simp [L, e, setStateC, hi]
  have hL : HasDerivAt L e (w (Fin.last _)) := by
    dsimp only [L]
    have hsub : HasDerivAt (fun ζ : ℂ => ζ - w (Fin.last _)) 1 (w (Fin.last _)) :=
      (hasDerivAt_id _).sub_const _
    simpa [e, add_comm] using
      (hsub.smul_const (Pi.single (Fin.last _) (1 : ℂ))).add_const w
  have hF' : HasFDerivAt F (fderiv ℂ F w) (L (w (Fin.last _))) := by
    simpa [L] using hF.hasFDerivAt
  have hcomp : HasDerivAt (F ∘ L) (fderiv ℂ F w e) (w (Fin.last _)) :=
    hF'.comp_hasDerivAt (w (Fin.last _)) hL
  change deriv (fun ζ => F (setStateC w ζ)) (w (Fin.last _)) = _
  rw [show (fun ζ => F (setStateC w ζ)) = F ∘ L by
    funext ζ
    simp [Function.comp_apply, hset ζ]]
  exact hcomp.deriv

end Hilbert16.BoxKernels
