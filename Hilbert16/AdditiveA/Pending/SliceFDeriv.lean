import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
/-! # Mixed partial derivatives of jointly analytic functions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/- Proof sketch. `f` is analytic near `p = (Y, u₀)`, so `ContDiffAt ℂ ω f p`
(`AnalyticAt.contDiffAt`) and `IsSymmSndFDerivAt ℂ f p` (`ContDiffAt.isSymmSndFDerivAt_of_omega`).
Near `p` the slices satisfy `fderiv ℂ (fun Y' => f (Y', u)) Y e = fderiv ℂ f (Y, u) (e, 0)` and
`deriv (fun u => f (Y', u)) u₀ = fderiv ℂ f (Y', u₀) (0, 1)` (chain rule with the affine maps
`Y' ↦ (Y', u)`, `u ↦ (Y', u)`; `HasFDerivAt.comp`). The map `q ↦ fderiv ℂ f q` is analytic near
`p` (`AnalyticOnNhd.fderiv`), so `u ↦ fderiv ℂ f (Y, u) (e, 0)` has derivative
`fderiv ℂ (fderiv ℂ f) p (0, 1) (e, 0)`, and `Y' ↦ fderiv ℂ f (Y', u₀) (0, 1)` has derivative in
direction `e` equal to `fderiv ℂ (fderiv ℂ f) p (e, 0) (0, 1)`; symmetry identifies the two.
Use `Filter.EventuallyEq` on a product neighbourhood inside `U` for the slice identities. -/
/-- For a function jointly analytic on an open set of `E × ℂ`, the derivative in
the last variable of the partial derivative in the first equals the partial
derivative in the first of the derivative in the last. -/
theorem hasDerivAt_fderiv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E × ℂ → ℂ} {U : Set (E × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {Y : E} {u₀ : ℂ} (hp : (Y, u₀) ∈ U) (e : E) :
    HasDerivAt (fun u => fderiv ℂ (fun Y' => f (Y', u)) Y e)
      (fderiv ℂ (fun Y' => deriv (fun u => f (Y', u)) u₀) Y e) u₀ := by
  have hfa : AnalyticAt ℂ f (Y, u₀) := hf (Y, u₀) hp
  have hfd : AnalyticAt ℂ (fderiv ℂ f) (Y, u₀) := hf.fderiv (Y, u₀) hp
  have hdf := hfd.differentiableAt.hasFDerivAt

  have hUu : ∀ᶠ u in nhds u₀, (Y, u) ∈ U := by
    have hline : ContinuousAt (fun u : ℂ => (Y, u)) u₀ :=
      continuousAt_const.prodMk continuousAt_id
    exact hline.preimage_mem_nhds (hU.mem_nhds hp)

  have hleft_event :
      (fun u => fderiv ℂ (fun Y' => f (Y', u)) Y e) =ᶠ[nhds u₀]
        (fun u => fderiv ℂ f (Y, u) (e, 0)) := by
    filter_upwards [hUu] with u hu
    have hcomp := HasFDerivAt.comp (g := f) (f := fun Y' : E => (Y', u)) Y
      (hf (Y, u) hu).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left Y u)
    have hderiv := hcomp.fderiv
    simpa [Function.comp_def] using congrArg (fun L : E →L[ℂ] ℂ => L e) hderiv

  have hleft_app :
      HasFDerivAt (fun q : E × ℂ => fderiv ℂ f q (e, 0))
        ((fderiv ℂ (fderiv ℂ f) (Y, u₀)).flip (e, 0)) (Y, u₀) := by
    simpa using hdf.clm_apply (hasFDerivAt_const (e, 0) (Y, u₀))

  have hleft_deriv :
      HasDerivAt (fun u => fderiv ℂ f (Y, u) (e, 0))
        (fderiv ℂ (fderiv ℂ f) (Y, u₀) (0, 1) (e, 0)) u₀ := by
    simpa [Function.comp_def] using
      (HasFDerivAt.comp
        (g := fun q : E × ℂ => fderiv ℂ f q (e, 0))
        (f := fun u : ℂ => (Y, u)) u₀ hleft_app
        (hasFDerivAt_prodMk_right Y u₀)).hasDerivAt

  have hUy : ∀ᶠ Y' in nhds Y, (Y', u₀) ∈ U := by
    have hline : ContinuousAt (fun Y' : E => (Y', u₀)) Y :=
      continuousAt_id.prodMk continuousAt_const
    exact hline.preimage_mem_nhds (hU.mem_nhds hp)

  have hright_event :
      (fun Y' => deriv (fun u => f (Y', u)) u₀) =ᶠ[nhds Y]
        (fun Y' => fderiv ℂ f (Y', u₀) (0, 1)) := by
    filter_upwards [hUy] with Y' hY'
    have hcomp := HasFDerivAt.comp (g := f) (f := fun u : ℂ => (Y', u)) u₀
      (hf (Y', u₀) hY').differentiableAt.hasFDerivAt
      (hasFDerivAt_prodMk_right Y' u₀)
    simpa [Function.comp_def] using hcomp.hasDerivAt.deriv

  have hright_app :
      HasFDerivAt (fun q : E × ℂ => fderiv ℂ f q (0, 1))
        ((fderiv ℂ (fderiv ℂ f) (Y, u₀)).flip (0, 1)) (Y, u₀) := by
    simpa using hdf.clm_apply (hasFDerivAt_const (0, 1) (Y, u₀))

  have hright_deriv := HasFDerivAt.comp
    (g := fun q : E × ℂ => fderiv ℂ f q (0, 1))
    (f := fun Y' : E => (Y', u₀)) Y hright_app (hasFDerivAt_prodMk_left Y u₀)
  have hright_fderiv :
      fderiv ℂ (fun Y' => fderiv ℂ f (Y', u₀) (0, 1)) Y e =
        fderiv ℂ (fderiv ℂ f) (Y, u₀) (e, 0) (0, 1) := by
    simpa [Function.comp_def] using
      congrArg (fun L : E →L[ℂ] ℂ => L e) hright_deriv.fderiv

  have htarget :
      fderiv ℂ (fun Y' => deriv (fun u => f (Y', u)) u₀) Y e =
        fderiv ℂ (fderiv ℂ f) (Y, u₀) (e, 0) (0, 1) := by
    rw [hright_event.fderiv_eq]
    exact hright_fderiv

  have hsymm := hfa.contDiffAt.isSymmSndFDerivAt_of_omega (0, 1) (e, 0)
  apply hleft_event.hasDerivAt_iff.mpr
  exact hleft_deriv.congr_deriv (hsymm.trans htarget.symm)

end Hilbert16.AdditiveA
