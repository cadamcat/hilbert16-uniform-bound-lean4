import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The forcing of a complexified stable passage

The damped stable field is `-q v` plus the forcing `g(s, v, η)` of the
specification at real slow time `s`. The complexified passage is the solution of
the Volterra equation with the damping propagator `e^{-q (s - σ)}`.
Source: `07-regular.tex:41–45,398–429`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The forcing `g(s, v, η)` of a stable specification at real slow time `s`. -/
def stableForcing (S : StableSpec) (s : ℝ) (v : ℂ) (η : ComplexSpace S.ordinaryDimension) : ℂ :=
  S.field.value (Fin.append (Fin.append (fun _ : Fin 1 => (s : ℂ)) (fun _ : Fin 1 => v)) η)

theorem stableComplexField_eq (S : StableSpec) (q : ℂ) (s : ℝ) (v : ℂ)
    (η : ComplexSpace S.ordinaryDimension) :
    stableComplexField S q s v η = -q * v + stableForcing S s v η := rfl

theorem isOpen_stableBoundedBox_PassageFields (S : StableSpec) (inputRadius parameterRadius : ℝ) :
    IsOpen (stableBoundedBox S inputRadius parameterRadius) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)

/-- The damping propagator has modulus at most one forward in time. -/
theorem norm_exp_neg_mul_le_one {q : ℂ} (hq : 0 ≤ q.re) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖Complex.exp (-(q * τ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hq hτ)

end Hilbert16.OneRateLayers
