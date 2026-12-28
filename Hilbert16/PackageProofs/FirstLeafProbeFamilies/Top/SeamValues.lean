import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-!
# Smooth transitions inside the original collars

The explicit transition has exact zero and one pins and is smooth on
its full forward ray, even when the original collar width is not smooth.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

/-- A real transition with the prescribed center and positive active width. -/
def probeSeamValue (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) : ℝ)

/-- The transition is smooth on the entire open forward ray. -/
theorem probeSeamValue_contDiffOn {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi S))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi S))
    (hwpos : ∀ u, S < u → 0 < w u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (probeSeamValue sign g w) {z : ℂ | S < z.re} := by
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

/-- The transition takes real values between zero and one. -/
theorem probeSeamValue_range (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) :
    probeSeamValue sign g w z ∈ Complex.ofReal '' Icc (0 : ℝ) 1 :=
  ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

/-- Below the active interval the transition is exactly zero. -/
theorem probeSeamValue_zero {sign : Bool} {g w : ℝ → ℝ} {z : ℂ}
    (hw : 0 < w z.re) (h : signedHeight sign z ≤ g z.re - w z.re / 2) :
    probeSeamValue sign g w z = 0 := by
  have hdiv : (signedHeight sign z - g z.re) / w z.re ≤ -(1 / 2) := by
    rw [div_le_iff₀ hw]
    linarith
  have harg : 1 / 2 + (signedHeight sign z - g z.re) / w z.re ≤ 0 := by linarith
  simp only [probeSeamValue, Real.smoothTransition.zero_of_nonpos harg, Complex.ofReal_zero]

/-- Above the active interval the transition is exactly one. -/
theorem probeSeamValue_one {sign : Bool} {g w : ℝ → ℝ} {z : ℂ}
    (hw : 0 < w z.re) (h : g z.re + w z.re / 2 ≤ signedHeight sign z) :
    probeSeamValue sign g w z = 1 := by
  have hdiv : 1 / 2 ≤ (signedHeight sign z - g z.re) / w z.re := by
    rw [le_div_iff₀ hw]
    linarith
  have harg : 1 ≤ 1 / 2 + (signedHeight sign z - g z.re) / w z.re := by linarith
  simp only [probeSeamValue, Real.smoothTransition.one_of_one_le harg, Complex.ofReal_one]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
