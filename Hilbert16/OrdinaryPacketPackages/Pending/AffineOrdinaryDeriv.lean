import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Ordinary
/-! # Derivatives of an ordinary test carried by an affine change -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {n : ℕ}

/- Proof sketch. Take `C := ‖complexOrdinaryLinear L.symm.toContinuousLinearMap‖` (a continuous
ℂ-linear map, Affine/Core.lean). On `T.domain` (open, `T.domain_open`) the value of
`affineOrdinaryTest b c L T` is `fun z => a + Λ (T.value z)` with the constant `a` and `Λ` that map
(`affineOrdinaryTest`, `complexAffineOrdinary`); `T.holomorphic` gives `DifferentiableAt ℂ T.value z`,
so `deriv` of the composite is `Λ (deriv T.value z)` (`HasDerivAt.const_add`,
`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`), and `‖Λ v‖ ≤ ‖Λ‖ * ‖v‖`
(`ContinuousLinearMap.le_opNorm`).
source: 04-calculus.tex:46–62 (an affine change of the ordinary coordinates keeps the raw growth).
constants: C = ‖Λ‖. -/
/-- An affine change of the ordinary coordinates multiplies the derivatives of an ordinary test's
value on its domain by at most one constant of the change.
Source: 04-calculus.tex:46–62. -/
theorem affineOrdinaryTest_deriv_le (b c : Space n) (L : Space n ≃L[ℝ] Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (T : OrdinaryTest n b N) (z : ℂ), z ∈ T.domain →
      ‖deriv (affineOrdinaryTest b c L T).value z‖ ≤ C * ‖deriv T.value z‖ := by
  refine ⟨‖complexOrdinaryLinear L.symm.toContinuousLinearMap‖, norm_nonneg _, ?_⟩
  intro N T z hz
  have hT : HasDerivAt T.value (deriv T.value z) z :=
    ((T.holomorphic z hz).differentiableAt).hasDerivAt
  have hval : (affineOrdinaryTest b c L T).value =
      fun w => (fun i => ((c - L.symm b) i : ℂ)) +
        complexOrdinaryLinear L.symm.toContinuousLinearMap (T.value w) := rfl
  have hcomp : HasDerivAt
      (fun w => (fun i => ((c - L.symm b) i : ℂ)) +
        complexOrdinaryLinear L.symm.toContinuousLinearMap (T.value w))
      (complexOrdinaryLinear L.symm.toContinuousLinearMap (deriv T.value z)) z :=
    ((complexOrdinaryLinear L.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt z hT).const_add _
  rw [hval, hcomp.deriv]
  exact ContinuousLinearMap.le_opNorm _ _

end Hilbert16.OrdinaryPacketPackages
