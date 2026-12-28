import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.StateDerivFderiv
/-!
# Partial derivatives along a clock direction
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives

/-- The derivative of the state slice is the last coordinate partial. -/
private theorem stateDeriv_eq_fderiv_local {k r : ℕ}
    {F : ComplexSpace (k + r + 1) → ℂ} {w : ComplexSpace (k + r + 1)}
    (hF : DifferentiableAt ℂ F w) :
    stateDeriv F w = fderiv ℂ F w (Pi.single (Fin.last _) 1) := by
  let j : Fin (k + r + 1) := Fin.last _
  let e : ComplexSpace (k + r + 1) := Pi.single j (1 : ℂ)
  have hself : setStateC w (w j) = w := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [setStateC, j]
    · simp [setStateC, j, hi]
  have hline : HasDerivAt (fun ζ : ℂ => setStateC w ζ) e (w j) := by
    have hsub : HasDerivAt (fun ζ : ℂ => ζ - w j) 1 (w j) :=
      (hasDerivAt_id (w j)).sub_const (w j)
    have hsmul : HasDerivAt (fun ζ : ℂ => (ζ - w j) • e) e (w j) := by
      simpa [one_smul, e] using hsub.smul_const e
    have hadd : HasDerivAt (fun ζ : ℂ => w + (ζ - w j) • e) e (w j) :=
      hsmul.const_add w
    have hfun : (fun ζ : ℂ => setStateC w ζ) =
        fun ζ => w + (ζ - w j) • e := by
      funext ζ
      ext i
      by_cases hi : i = j
      · subst i
        simp [setStateC, j, e, Pi.single_eq_same]
      · simp [setStateC, j, e, hi]
    rw [hfun]
    exact hadd
  have houter : HasFDerivAt F (fderiv ℂ F w) (setStateC w (w j)) := by
    simpa [hself] using hF.hasFDerivAt
  change deriv (fun ζ : ℂ => F (setStateC w ζ)) (w j) =
    fderiv ℂ F w (Pi.single j 1)
  exact (HasFDerivAt.comp_hasDerivAt (w j) houter hline).deriv

/-
Proof sketch:
Write the complexified direction as `∑ i, u i • Pi.single i 1` (`pi_eq_sum_univ`) and apply the
linear map (`map_sum`, `map_smul`). Split the sum over `Fin (k + r + 1)` into the last coordinate
(`Fin.sum_univ_castSucc`) and the blocks `Fin.castAdd`/`Fin.natAdd` of `Fin (k + r)`
(`Fin.sum_univ_add`): the ordinary block has `u = 0`, the profile block gives
`(r_j : ℂ) * X_j * ℓ * coordDeriv _ F W` with `argProfC W j = X_j` (from `hX`), the last
coordinate gives `z' * stateDeriv F W` by `stateDeriv_eq_fderiv`. Casts: `Complex.ofReal_mul`,
`Complex.ofReal_ratCast`; `mkArg`, `Fin.append_left`, `Fin.append_right`.
-/
/-- The derivative of `F` in the direction `(0, (r_j X_j ℓ)_j, z')` is
`ℓ D_r F + z' ∂_z F`. -/
theorem fderiv_mkArg_dir {k r : ℕ} (rt : Fin r → ℚ) {F : ComplexSpace (k + r + 1) → ℂ}
    {W : ComplexSpace (k + r + 1)} (hF : DifferentiableAt ℂ F W) (X : Space r)
    (hX : argProfC W = complexify X) (ℓ z' : ℝ) :
    fderiv ℂ F W (complexify (mkArg (0 : Space k) (fun j => (rt j : ℝ) * X j * ℓ) z')) =
      (ℓ : ℂ) * rateEuler rt F W + (z' : ℂ) * stateDeriv F W := by
  rw [fderiv_apply_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_add]
  simp only [mkArg, complexify, Fin.castSucc_castAdd, Fin.castSucc_natAdd,
    Fin.append_assoc, Function.comp_apply, Fin.cast_refl, id_eq,
    Fin.append_left, Fin.append_right]
  have hlast : Fin.last (k + r) = Fin.natAdd k (Fin.last r) := by
    apply Fin.ext
    simp
  have hrLast : Fin.last r = Fin.natAdd r (0 : Fin 1) := by
    apply Fin.ext
    simp
  rw [hlast, hrLast]
  simp only [Pi.zero_apply, Fin.castSucc, Fin.append_left, Fin.append_right]
  have hidx (j : Fin r) :
      Fin.natAdd k (Fin.castAdd 1 j) = Fin.castAdd 1 (Fin.natAdd k j) := by
    apply Fin.ext
    simp
  have hXj (j : Fin r) : argProfC W j = (X j : ℂ) := by
    simpa [complexify] using congrFun hX j
  have hprofile :
      (∑ j : Fin r, (↑((rt j : ℝ) * X j * ℓ) : ℂ) *
        coordDeriv (Fin.natAdd k (Fin.castAdd 1 j)) F W) =
        (ℓ : ℂ) * rateEuler rt F W := by
    unfold rateEuler
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hidx j, hXj j]
    push_cast
    ring
  have hstateIdx : Fin.natAdd k (Fin.natAdd r (0 : Fin 1)) = Fin.last (k + r) := by
    apply Fin.ext
    simp
  have hstate :
      coordDeriv (Fin.natAdd k (Fin.natAdd r (0 : Fin 1))) F W = stateDeriv F W := by
    rw [hstateIdx, coordDeriv]
    exact (stateDeriv_eq_fderiv_local hF).symm
  rw [hstate, hprofile]
  simp

end Hilbert16.BoxKernels
