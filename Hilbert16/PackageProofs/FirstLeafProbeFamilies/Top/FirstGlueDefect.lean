import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlueGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSeamPins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSourceGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.InterpolationDefect
import Hilbert16.RootTargets.RootPacket
/-!
# The exact first-step defect on the entire coupled domain

The holomorphic inner piece contributes no defect. The outer defect is
multiplied by the actual cutoff, and the new source is its product-rule
term on the collar and zero elsewhere.
Source: 03-separation.tex:270–294,379–411,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The weighted outer defects and actual join source give the full
first-step defect, without extending old regularity beyond old rooms. -/
theorem probe_first_glue_defect (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwidth : ∀ u, (G.room sign r).start < u →
      0 < w u ∧ w u ≤ (G.room sign r).collarWidth u)
    (f g : ℂ → ℂ)
    (J : ℂ → ℂ)
    (hJ : ∀ z ∈ (G.room sign r).collar, J z = (g z - f z) *
      (fderiv ℝ (probeFirstCutoff (G.room sign r) w) z Complex.I -
        Complex.I * fderiv ℝ (probeFirstCutoff (G.room sign r) w) z 1))
    (hJoff : ∀ z, z ∉ (G.room sign r).collar → J z = 0)
    (z : ℂ) (hz : z ∈ coupledDomain G sign p)
    (hf : z ∈ (G.room sign r).domain →
      signedHeight sign z < (G.room sign r).good z.re + (G.room sign r).collarWidth z.re →
        AnalyticAt ℂ f z)
    (hg : z ∈ (G.room sign p).domain → ContDiffAt ℝ 1 g z) :
    fderiv ℝ (probeFirstGlue (G.room sign r) w f g) z Complex.I -
        Complex.I * fderiv ℝ (probeFirstGlue (G.room sign r) w f g) z 1 =
      probeFirstCutoff (G.room sign r) w z *
        (fderiv ℝ g z Complex.I - Complex.I * fderiv ℝ g z 1) + J z := by
  have hrooms := probe_first_coupled_rooms G sign r p hr hp z hz
  have hstart : (G.room sign r).start < z.re := by
    simpa only [G.common_start] using hrooms.1
  have hpositive := (hwidth z.re hstart).1
  have hminorant := (hwidth z.re hstart).2
  have hcollar := (G.room sign r).collar_positive z.re hstart
  have hpos := fun u hu => (hwidth u hu).1
  have hfzero (hroom : z ∈ (G.room sign r).domain)
      (htop : signedHeight sign z < (G.room sign r).good z.re + (G.room sign r).collarWidth z.re) :=
    Hilbert16.RootTargets.holomorphic_coordinate_defect (hf hroom htop).differentiableAt
  by_cases hlow : signedHeight sign z ≤
      (G.room sign r).good z.re - (G.room sign r).collarWidth z.re
  · have hroot := hrooms.2.1 (by linarith)
    have heq := probeFirstGlue_inner_local _ w hpos f g hstart (by linarith)
    have hχ := probeFirstCutoff_zero _ w hpos hstart (by linarith)
    have hoff : z ∉ (G.room sign r).collar := by
      intro h
      have := (abs_lt.mp h.2).1
      linarith
    rw [heq.fderiv_eq, hfzero hroot (by linarith), hχ, hJoff z hoff]
    simp
  · by_cases hhigh : (G.room sign r).good z.re + (G.room sign r).collarWidth z.re ≤
        signedHeight sign z
    · have heq := probeFirstGlue_outer_local _ w hw.continuous hpos f g hstart (by linarith)
      have hχ := probeFirstCutoff_one _ w hpos hstart (by linarith)
      have hoff : z ∉ (G.room sign r).collar := by
        intro h
        have := (abs_lt.mp h.2).2
        linarith
      rw [heq.fderiv_eq, hχ, hJoff z hoff]
      simp
    · have hroot := hrooms.2.1 (by linarith)
      have houter := hrooms.2.2 (by linarith)
      have hmem : z ∈ (G.room sign r).collar :=
        ⟨hroot, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      have hχC : ContDiffAt ℝ 1 (probeFirstCutoff (G.room sign r) w) z :=
        ((probeFirstCutoff_contDiffOn _ w hw hpos).of_le (by simp)).contDiffAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart)
      have hχ := hχC.differentiableAt (by simp)
      have hf' := (hf hroot (by linarith)).differentiableAt.restrictScalars ℝ
      have hg' := (hg houter).differentiableAt (by simp)
      unfold probeFirstGlue
      rw [probe_interpolation_defect _ _ _ z hχ hf' hg',
        hfzero hroot (by linarith), hJ z hmem]
      simp

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
