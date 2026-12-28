import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-!
# Smooth transitions on the original collars

The explicit real transition formula is smooth on the original forward ray
and has exact zero and one pins outside its active half-width.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Explicit real-valued transition formula across a vertical collar with
center `g z.re` and active width `w z.re`. -/
def seamCutoffValue (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) : ℝ) : ℂ)

theorem contDiff_signedHeight (sign : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n (signedHeight sign) := by
  unfold signedHeight
  exact contDiff_const.mul Complex.imCLM.contDiff

theorem seamCutoffValue_contDiffOn {n : ℕ∞} {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ n g (Set.Ioi S))
    (hw : ContDiffOn ℝ n w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u) :
    ContDiffOn ℝ n (seamCutoffValue sign g w) {z : ℂ | S < z.re} := by
  have hre : ContDiffOn ℝ n (fun z : ℂ => z.re) {z : ℂ | S < z.re} :=
    Complex.reCLM.contDiff.contDiffOn
  have hmaps : Set.MapsTo (fun z : ℂ => z.re) {z : ℂ | S < z.re} (Set.Ioi S) :=
    fun _ hz => hz
  have hg_comp : ContDiffOn ℝ n (fun z : ℂ => g z.re) {z : ℂ | S < z.re} :=
    hg.comp hre hmaps
  have hw_comp : ContDiffOn ℝ n (fun z : ℂ => w z.re) {z : ℂ | S < z.re} :=
    hw.comp hre hmaps
  have hheight : ContDiffOn ℝ n (signedHeight sign) {z : ℂ | S < z.re} :=
    (contDiff_signedHeight sign).contDiffOn
  have hnum : ContDiffOn ℝ n (fun z : ℂ => signedHeight sign z - g z.re)
      {z : ℂ | S < z.re} :=
    hheight.sub hg_comp
  have hquot : ContDiffOn ℝ n
      (fun z : ℂ => (signedHeight sign z - g z.re) / w z.re)
      {z : ℂ | S < z.re} :=
    hnum.div hw_comp (fun z hz => ne_of_gt (hw_pos z.re hz))
  have harg : ContDiffOn ℝ n
      (fun z : ℂ => (1 / 2 : ℝ) + (signedHeight sign z - g z.re) / w z.re)
      {z : ℂ | S < z.re} :=
    contDiffOn_const.add hquot
  have hreal : ContDiffOn ℝ n
      (fun z : ℂ => Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re))
      {z : ℂ | S < z.re} :=
    Real.smoothTransition.contDiff.comp_contDiffOn harg
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal

theorem seamCutoffValue_mem_real_Icc (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) :
    seamCutoffValue sign g w z ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

theorem seamCutoffValue_eq_zero_of_le {sign : Bool} {g w : ℝ → ℝ} {z : ℂ}
    (hw : 0 < w z.re)
    (h : signedHeight sign z ≤ g z.re - w z.re / 2) :
    seamCutoffValue sign g w z = 0 := by
  unfold seamCutoffValue
  have hle : 1 / 2 + (signedHeight sign z - g z.re) / w z.re ≤ 0 := by
    have hdiv : (signedHeight sign z - g z.re) / w z.re ≤ -(1 / 2) := by
      rw [div_le_iff₀ hw]
      linarith
    linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero]

theorem seamCutoffValue_eq_one_of_le {sign : Bool} {g w : ℝ → ℝ} {z : ℂ}
    (hw : 0 < w z.re)
    (h : g z.re + w z.re / 2 ≤ signedHeight sign z) :
    seamCutoffValue sign g w z = 1 := by
  unfold seamCutoffValue
  have hge : 1 ≤ 1 / 2 + (signedHeight sign z - g z.re) / w z.re := by
    have hdiv : 1 / 2 ≤ (signedHeight sign z - g z.re) / w z.re := by
      rw [le_div_iff₀ hw]
      linarith
    linarith
  rw [Real.smoothTransition.one_of_one_le hge, Complex.ofReal_one]

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling
