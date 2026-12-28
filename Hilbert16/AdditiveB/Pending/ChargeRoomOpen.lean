import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Openness of the bounded charge room of the residual model
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `additiveBChargeRoom C r σ ρ` is the preimage under `additiveBComplexBounded C`
of the bounded box (six strict norm inequalities, open). `additiveBComplexBounded C` is
continuous: each slot is built from `C.layout` (a continuous linear equivalence) applied to
`fun j => (w j).re` and `fun j => (w j).im` (continuous), coordinate projections, `complexify`
(continuous) and `Complex.I • _`. Use `IsOpen.preimage` and `isOpen_lt` with `continuous_norm`. -/
/-- The bounded charge room of a residual certificate is open. -/
theorem isOpen_additiveBChargeRoom {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (r σ ρ : ℝ) : IsOpen (additiveBChargeRoom C r σ ρ) := by
  -- The layout is a continuous linear equivalence, so the pair of layouts of the real and
  -- imaginary parts of `w` is continuous in `w`.
  have hL : Continuous C.layout := C.layout.continuous
  have hre : Continuous fun w : ComplexSpace a => fun j => (w j).re := by fun_prop
  have him : Continuous fun w : ComplexSpace a => fun j => (w j).im := by fun_prop
  have hF : Continuous fun w : ComplexSpace a =>
      (C.layout (fun j => (w j).re), C.layout (fun j => (w j).im)) :=
    (hL.comp hre).prodMk (hL.comp him)
  -- The complex bounded point is a continuous function of the pair of layouts `(x, y)`: each
  -- slot is a real entry (complexified) or `re + I · im` of the entries, by continuous operations.
  have hG : Continuous fun p : AdditiveBArguments S.slow.count S.left.count S.right.count
      S.ordinaryDimension × AdditiveBArguments S.slow.count S.left.count S.right.count
      S.ordinaryDimension =>
      (((p.1.2.2.1 : ℝ) : ℂ) + Complex.I * ((p.2.2.2.1 : ℝ) : ℂ),
        complexify p.1.2.2.2.1 + Complex.I • complexify p.2.2.2.2.1,
        complexify p.1.2.2.2.2.1 + Complex.I • complexify p.2.2.2.2.2.1,
        complexify p.1.2.2.2.2.2.1 + Complex.I • complexify p.2.2.2.2.2.2.1,
        ((p.1.2.2.2.2.2.2.1 : ℝ) : ℂ) + Complex.I * ((p.2.2.2.2.2.2.2.1 : ℝ) : ℂ),
        complexify p.1.2.2.2.2.2.2.2 + Complex.I • complexify p.2.2.2.2.2.2.2.2) := by
    unfold complexify
    fun_prop
  have hcont : Continuous (additiveBComplexBounded C) := hG.comp hF
  -- The bounded box is open: six strict inequalities between continuous real functions.
  have hbox : IsOpen (additiveBBoundedBox S r σ ρ) := by
    unfold additiveBBoundedBox
    simp only [Set.ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)))))
  exact hbox.preimage hcont

end Hilbert16.AdditiveB
