import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Defs
/-!
# The remainder value is real on real points
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology

private theorem argOrdC_complexify {k r : ℕ} (x : Space (k + r + 1)) :
    argOrdC (complexify x) = complexify (argOrd x) := by
  funext i
  simp [argOrdC, argOrd, complexify]

private theorem argProfC_complexify {k r : ℕ} (x : Space (k + r + 1)) :
    argProfC (complexify x) = complexify (argProf x) := by
  funext j
  simp [argProfC, argProf, complexify]

private theorem complexify_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) = mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mkArg, mkArgC, complexify]
  · simp [mkArg, mkArgC, complexify]

private theorem complexify_setState {k r : ℕ} (w : Space (k + r + 1)) (t : ℝ) :
    setStateC (complexify w) (t : ℂ) =
      complexify (Function.update w (Fin.last (k + r)) t) := by
  funext i
  by_cases hi : i = Fin.last (k + r)
  · subst hi
    simp [setStateC, complexify]
  · simp [setStateC, complexify, Function.update_of_ne hi]

private theorem eq_coe_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [hz])

private theorem im_finset_sum {α : Type*} [DecidableEq α] {s : Finset α} (f : α → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

/-
Proof sketch:
With `X' j = (Ξ (complexify x) j).re`, `hΞ` gives `Ξ (complexify x) = complexify X'`, so
`remBase Ξ (complexify x) = complexify x₀` for the real point `x₀ = mkArg (argOrd x) X' (x last)`;
`hZ` makes `Z` real there, so `remPoint Ξ Z (complexify x) = complexify x₁` for a real point `x₁`.
Then `bbar`, `b` are real there (`hbbar`, `hb`), each `coordDeriv i lin` is real there
(`coordDeriv_im_eq_zero` on the open set `U`), the profile coordinates are real, hence
`rateEuler rt lin` and the quotient are real.
-/
/-- The remainder value is real at real points where its ingredients are real. -/
theorem remValue_real {k r : ℕ} (rt : Fin r → ℚ) {b bbar lin : ComplexSpace (k + r + 1) → ℂ}
    {Ξ : ComplexSpace (k + r + 1) → ComplexSpace r} {Z : ComplexSpace (k + r + 1) → ℂ}
    {P Bb Bbar U : Set (ComplexSpace (k + r + 1))} {x : Space (k + r + 1)}
    (hΞ : ∀ j, (Ξ (complexify x) j).im = 0)
    (hP : remBase Ξ (complexify x) ∈ P)
    (hZ : ∀ x' : Space (k + r + 1), complexify x' ∈ P → (Z (complexify x')).im = 0)
    (hBb : remPoint Ξ Z (complexify x) ∈ Bb)
    (hb : ∀ x' : Space (k + r + 1), complexify x' ∈ Bb → (b (complexify x')).im = 0)
    (hBbar : remPoint Ξ Z (complexify x) ∈ Bbar)
    (hbbar : ∀ x' : Space (k + r + 1), complexify x' ∈ Bbar → (bbar (complexify x')).im = 0)
    (hU : IsOpen U) (hUx : remPoint Ξ Z (complexify x) ∈ U) (hlinU : AnalyticOnNhd ℂ lin U)
    (hlin : ∀ x' : Space (k + r + 1), complexify x' ∈ U → (lin (complexify x')).im = 0) :
    (remValue rt b bbar lin Ξ Z (complexify x)).im = 0 := by
  let X' : Space r := fun j => (Ξ (complexify x) j).re
  have hΞeq : Ξ (complexify x) = complexify X' := by
    funext j
    exact eq_coe_re_of_im_eq_zero (hΞ j)
  let x₀ : Space (k + r + 1) := mkArg (argOrd x) X' (x (Fin.last _))
  have hbase : remBase Ξ (complexify x) = complexify x₀ := by
    unfold remBase
    rw [argOrdC_complexify, hΞeq]
    exact (complexify_mkArg (argOrd x) X' (x (Fin.last _))).symm
  have hZim : (Z (complexify x₀)).im = 0 := hZ x₀ (hbase ▸ hP)
  let z₁ : ℝ := (Z (complexify x₀)).re
  have hZeq : Z (complexify x₀) = (z₁ : ℂ) := eq_coe_re_of_im_eq_zero hZim
  let x₁ : Space (k + r + 1) := Function.update x₀ (Fin.last (k + r)) z₁
  have hpoint : remPoint Ξ Z (complexify x) = complexify x₁ := by
    unfold remPoint
    rw [hbase, hZeq]
    exact complexify_setState x₀ z₁
  have hbim : (b (complexify x₁)).im = 0 := hb x₁ (hpoint ▸ hBb)
  have hbbim : (bbar (complexify x₁)).im = 0 := hbbar x₁ (hpoint ▸ hBbar)
  have hUx1 : complexify x₁ ∈ U := hpoint ▸ hUx
  have hnhds : U ∈ 𝓝 (complexify x₁) := hU.mem_nhds hUx1
  have hrate : (rateEuler rt lin (complexify x₁)).im = 0 := by
    unfold rateEuler
    rw [im_finset_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hc := coordDeriv_im_eq_zero hlinU hnhds hlin
      (Fin.castAdd 1 (Fin.natAdd k j))
    have hXj : argProfC (complexify x₁) j = (argProf x₁ j : ℂ) := by
      rw [argProfC_complexify]
      rfl
    rw [hXj]
    simp only [Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero]
    rw [hc, mul_zero]
  have hdiv : (bbar (complexify x₁) / b (complexify x₁)).im = 0 := by
    rw [eq_coe_re_of_im_eq_zero hbbim, eq_coe_re_of_im_eq_zero hbim, ← Complex.ofReal_div]
    exact Complex.ofReal_im _
  have hprod :
      (bbar (complexify x₁) / b (complexify x₁) * rateEuler rt lin (complexify x₁)).im = 0 := by
    rw [eq_coe_re_of_im_eq_zero hdiv, eq_coe_re_of_im_eq_zero hrate, ← Complex.ofReal_mul]
    exact Complex.ofReal_im _
  simpa [remValue, hpoint] using hprod

end Hilbert16.BoxKernels
