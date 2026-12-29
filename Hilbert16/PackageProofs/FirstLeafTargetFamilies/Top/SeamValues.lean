import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Hilbert16.Blueprint.CoupledPackets
/-!
# Smooth transitions inside the original collars

The explicit transition has exact zero and one pins and is smooth on
its full forward ray, even when the original collar width is not smooth.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

/-- A real transition with the prescribed center and positive active width. -/
def leafSeamValue (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) : ℝ)

/-- The transition is smooth on the entire open forward ray. -/
theorem leafSeamValue_contDiffOn {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi S))
    (hwpos : ∀ u, S < u → 0 < w u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (leafSeamValue sign g w) {z : ℂ | S < z.re} := by
  have hre : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re) {z : ℂ | S < z.re} :=
    Complex.reCLM.contDiff.contDiffOn
  have hmaps : MapsTo (fun z : ℂ => z.re) {z : ℂ | S < z.re} (Ioi S) := fun _ hz => hz
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) (signedHeight sign) {z : ℂ | S < z.re} := by
    unfold signedHeight
    exact contDiffOn_const.mul Complex.imCLM.contDiff.contDiffOn
  have harg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℂ => (1 / 2 : ℝ) + (signedHeight sign z - g z.re) / w z.re)
      {z : ℂ | S < z.re} := contDiffOn_const.add
    ((hh.sub (hg.comp hre hmaps)).div (hw.comp hre hmaps)
      (fun z hz => (hwpos z.re hz).ne'))
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Real.smoothTransition.contDiff.comp_contDiffOn harg)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
