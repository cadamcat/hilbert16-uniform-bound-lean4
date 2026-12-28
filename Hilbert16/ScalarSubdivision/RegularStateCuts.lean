import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.SignedShear
/-! # Strict state signs in interiors of nonnegative cuts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem positive_of_interior_nonneg_of_fderiv_ne_zero {f : Plane → ℝ} {x : Plane}
    (hx : x ∈ interior {y | 0 ≤ f y}) (hderiv : fderiv ℝ f x ≠ 0) : 0 < f x := by
  have hnonneg : x ∈ {y | 0 ≤ f y} := interior_subset hx
  by_contra hnot
  have hzero : f x = 0 := le_antisymm (not_lt.mp hnot) hnonneg
  have hmin : IsLocalMin f x := by
    change ∀ᶠ y in nhds x, f x ≤ f y
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hzero] using hy
  exact hderiv hmin.fderiv_eq_zero

theorem signedState_fderiv_ne_zero {φ : Plane → Plane} {x : Plane}
    {L : Plane →L[ℝ] Plane} (hφ : HasFDerivAt φ L x) (hL : Function.Surjective L)
    {c : ℝ → ℝ} (hc : DifferentiableAt ℝ c (φ x).1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    fderiv ℝ (fun y => σ * ((φ y).2 - c (φ y).1)) x ≠ 0 := by
  have hS := signedShear_hasFDerivAt (σ := σ) hc
  have hstate := (hS.comp x hφ).snd
  simp only [Function.comp_def, signedShear] at hstate
  rw [hstate.fderiv]
  intro hzero
  obtain ⟨v, hv⟩ := ((signedShearLinear_bijective hσ (deriv c (φ x).1)).surjective.comp hL)
    ((0 : ℝ), 1)
  have hval := DFunLike.congr_fun hzero v
  change (signedShearLinear σ (deriv c (φ x).1) (L v)).2 = 0 at hval
  have himage : (signedShearLinear σ (deriv c (φ x).1) (L v)).2 = 1 := congrArg Prod.snd hv
  linarith

#print axioms positive_of_interior_nonneg_of_fderiv_ne_zero
#print axioms signedState_fderiv_ne_zero

end Hilbert16.ScalarSubdivision
