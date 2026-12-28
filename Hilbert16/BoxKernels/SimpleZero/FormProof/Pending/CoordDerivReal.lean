import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Partial derivatives of real-on-real functions at real points
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Filter
open scoped Topology

/-
Proof sketch:
`G y := (F (complexify y)).im` vanishes on the neighbourhood `complexify ⁻¹' U` of `x`
(continuity of `complexify`, `hU`), so `fderiv ℝ G x = 0` (`Filter.EventuallyEq.fderiv_eq`
with the zero function). As in `fderiv_re_comp_basis` (BoxKernels/UniformCauchyBounds.lean) with
`Complex.imCLM` in place of `Complex.reCLM`, `fderiv ℝ G x (Pi.single i 1)` is the imaginary
part of `fderiv ℂ F (complexify x) (Pi.single i 1) = coordDeriv i F (complexify x)`.
-/
/-- Partial derivatives of a function real on real points are real at real points. -/
theorem coordDeriv_im_eq_zero {n : ℕ} {F : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hF : AnalyticOnNhd ℂ F U) {x : Space n} (hU : U ∈ 𝓝 (complexify x))
    (hreal : ∀ y : Space n, complexify y ∈ U → (F (complexify y)).im = 0) (i : Fin n) :
    (coordDeriv i F (complexify x)).im = 0 := by
  let C : Space n →L[ℝ] ComplexSpace n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have hCapply (y : Space n) : C y = complexify y := by
    ext j
    simp [C, complexify]
  have hxU : complexify x ∈ U := mem_of_mem_nhds hU
  let G : Space n → ℝ := fun y => (F (complexify y)).im
  have hpre : C ⁻¹' U ∈ 𝓝 x := C.continuous.continuousAt.preimage_mem_nhds hU
  have hzero : G =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hpre] with y hy
    exact hreal y (by rw [← hCapply y]; exact hy)
  have hGderiv : fderiv ℝ G x = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hzero]
    simp
  have hGeq : G = Complex.imCLM ∘ F ∘ C := by
    funext y
    simp only [G, Function.comp_def, hCapply y]
    rfl
  have hF' : HasFDerivAt F (fderiv ℂ F (complexify x)) (complexify x) :=
    (hF _ hxU).differentiableAt.hasFDerivAt
  have hFr : HasFDerivAt (fun z : ComplexSpace n => F z)
      ((fderiv ℂ F (complexify x)).restrictScalars ℝ) (complexify x) :=
    hF'.restrictScalars (𝕜 := ℝ)
  have hC : HasFDerivAt
      (fun y : Space n => C y) C x := C.hasFDerivAt
  have hFd : fderiv ℝ G x
      = Complex.imCLM ∘L (fderiv ℂ F (complexify x)).restrictScalars ℝ ∘L
        C := by
    rw [hGeq]
    exact (Complex.imCLM.hasFDerivAt.comp x (hFr.comp x hC)).fderiv
  have happ := congrArg (fun L : Space n →L[ℝ] ℝ => L (Pi.single i 1)) hFd
  simp only [ContinuousLinearMap.comp_apply] at happ
  have hsingle : C (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
    ext j
    rw [hCapply]
    simp only [complexify, Pi.single_apply]
    by_cases h : j = i <;> simp [h]
  rw [hGderiv] at happ
  have hresult : Complex.imCLM
      ((fderiv ℂ F (complexify x)).restrictScalars ℝ (Pi.single i (1 : ℂ))) = 0 := by
    simpa only [zero_apply, hsingle] using happ.symm
  change ((fderiv ℂ F (complexify x)) (Pi.single i (1 : ℂ))).im = 0 at hresult
  simpa only [coordDeriv] using hresult

end Hilbert16.BoxKernels
