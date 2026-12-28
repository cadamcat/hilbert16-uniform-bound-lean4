import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
/-!
# The chart clock is not constant on open sets

The chart of a scalar identity piece has a bijective derivative at every point,
so its clock coordinate has a nonzero differential and is constant on no
nonempty open subset of a physical fiber.
Source: 09-subdivision.tex:78–105.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/- Proof sketch. Take z ∈ U. The map g w := P.coordinate (Fin.append p (planeCoordinates w)) is
analytic, hence differentiable, at z (P.coordinate_analytic p z (hsub hz)). If its first component is
constant c on the neighbourhood U of z, then `fderiv ℝ (fun w => (g w).1) z = 0` (the function is
eventually equal to a constant: `Filter.EventuallyEq.fderiv_eq` and `fderiv_const`). By the chain
rule this derivative is `(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z)` (`fderiv_fst`-style,
`HasFDerivAt.fst`). By `P.chart_regular p z`, `fderiv ℝ g z` is surjective: pick v with
`fderiv ℝ g z v = (1, 0)`; then its first component is `1 ≠ 0`, a contradiction. -/
/-- The chart clock is constant on no nonempty open subset of a physical fiber.
Source: 09-subdivision.tex:78–105. -/
theorem clock_not_const_on_open (P : ScalarIdentityPiece A) (p : Space a) {U : Set Plane}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : U ⊆ {z | Fin.append p (planeCoordinates z) ∈ P.region}) (c : ℝ) :
    ¬ ∀ z ∈ U, (P.coordinate (Fin.append p (planeCoordinates z))).1 = c := by
  intro hconst
  obtain ⟨z, hz⟩ := hne
  let g : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have heq : (fun w : Plane => (g w).1) =ᶠ[nhds z] fun _ => c := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hconst w hw
  have hclock_zero : fderiv ℝ (fun w : Plane => (g w).1) z = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq heq]
    exact fderiv_const_apply (𝕜 := ℝ) c
  have hG : HasFDerivAt g (fderiv ℝ g z) z :=
    (P.coordinate_analytic p z (hsub hz)).differentiableAt.hasFDerivAt
  have hfst : fderiv ℝ (fun w => (g w).1) z =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z) := hG.fst.fderiv
  have hzero : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z) = 0 := by
    rw [← hfst]
    exact hclock_zero
  obtain ⟨v, hv⟩ := (P.chart_regular p z (hsub hz)).surjective ((1 : ℝ), 0)
  have hfirst_zero : (fderiv ℝ g z v).1 = 0 := by
    have h := DFunLike.congr_fun hzero v
    simpa [ContinuousLinearMap.comp_apply] using h
  have hfirst_one : (fderiv ℝ g z v).1 = 1 := by
    have h := congrArg Prod.fst hv
    simpa using h
  linarith

end Hilbert16.BoxKernels
