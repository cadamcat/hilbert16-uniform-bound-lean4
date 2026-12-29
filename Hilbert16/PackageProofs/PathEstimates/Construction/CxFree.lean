import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
/-!
# Vertical control at the last node and at uncapped free nodes
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

/-- A rotating exponential `c e^(α + i w)`. -/
def vexp (c α : ℝ) : ℝ → ℂ := fun w => (c : ℂ) * Complex.exp ((α : ℂ) + Complex.I * w)

theorem vexp_smooth (c α : ℝ) (U : Set ℝ) : VSm (vexp c α) U := fun n =>
  (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)))).contDiffOn

theorem iteratedDeriv_vexp (c α : ℝ) (r : ℕ) :
    iteratedDeriv r (vexp c α) = fun w => Complex.I ^ r * vexp c α w := by
  induction r with
  | zero => funext w; simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    have h1 : HasDerivAt (fun w : ℝ => (α : ℂ) + Complex.I * w) Complex.I w := by
      have := ((hasDerivAt_id w).ofReal_comp).const_mul Complex.I
      simpa using this.const_add (α : ℂ)
    have h2 := (h1.cexp.const_mul (c : ℂ)).const_mul (Complex.I ^ r)
    rw [show (fun w => Complex.I ^ r * vexp c α w) =
      fun w : ℝ => Complex.I ^ r * ((c : ℂ) * Complex.exp ((α : ℂ) + Complex.I * (w : ℂ))) from rfl,
      h2.deriv]
    simp only [vexp]; ring

theorem norm_vexp (c α w : ℝ) : ‖vexp c α w‖ = |c| * Real.exp α := by
  simp only [vexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp

theorem vexp_jets (c α : ℝ) (U : Set ℝ) : VJ S (|c| * Real.exp α) (vexp c α) U := by
  intro w _ r _ _
  rw [iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_vexp]

end Hilbert16.PackageProofs.PathEstimates
