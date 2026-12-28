import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Controls
/-!
# Pointwise bounds for iterated derivatives

Leibniz-type bounds for iterated derivatives of `exp ∘ H` and `H⁻¹` at one
point, in terms of the derivatives of `H` at that point; the transfer of
derivatives of holomorphic functions to horizontal and vertical real lines;
a second-order Taylor bound along a real segment; and connectedness of the
vertical regions `{s < Re z, |Im z| < w (Re z)}`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open Hilbert16.Blueprint
open scoped Topology

section Regions

/-- The vertical region below a positive continuous width. -/
def verticalRegion (s : ℝ) (w : ℝ → ℝ) : Set ℂ := {z | s < z.re ∧ |z.im| < w z.re}

theorem isOpen_verticalRegion {s : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi s)) :
    IsOpen (verticalRegion s w) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with ⟨hzRe, hzIm⟩
  have hRe : ∀ᶠ y : ℂ in 𝓝 z, s < y.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hzRe
  have hAbs : ContinuousAt (fun y : ℂ => |y.im|) z :=
    (continuous_abs.continuousAt.comp Complex.continuous_im.continuousAt)
  have hWidth : ContinuousAt (fun y : ℂ => w y.re) z :=
    (hw.continuousAt ((isOpen_Ioi : IsOpen (Ioi s)).mem_nhds hzRe)).comp
      Complex.continuous_re.continuousAt
  filter_upwards [hRe, hAbs.eventually_lt hWidth hzIm] with y hyRe hyIm
  exact ⟨hyRe, hyIm⟩

theorem isPreconnected_verticalRegion {s : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi s))
    (hpos : ∀ u, s < u → 0 < w u) : IsPreconnected (verticalRegion s w) := by
  let S : Set (ℝ × ℝ) := Ioi s ×ˢ Ioo (-1) 1
  let φ : ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) + Complex.I * (p.2 : ℂ) * (w p.1 : ℂ)
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1) S :=
    hw.comp' continuous_fst.continuousOn (by intro p hp; exact hp.1)
  have hfst : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' continuous_fst.continuousOn
      (by intro p hp; exact Set.mem_univ _)
  have hsnd : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' continuous_snd.continuousOn
      (by intro p hp; exact Set.mem_univ _)
  have hwc : ContinuousOn (fun p : ℝ × ℝ => (w p.1 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' hw' (by intro p hp; exact Set.mem_univ _)
  have hφ : ContinuousOn φ S := by
    exact hfst.add ((continuousOn_const.mul hsnd).mul hwc)
  have himage : φ '' S = verticalRegion s w := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, hp, rfl⟩
      change u ∈ Ioi s ∧ t ∈ Ioo (-1) 1 at hp
      rcases hp with ⟨hu, ht⟩
      have hwpos := hpos u hu
      have hre : (φ (u, t)).re = u := by simp [φ]
      have him : (φ (u, t)).im = t * w u := by simp [φ]
      refine ⟨?_, ?_⟩
      · simpa [hre] using hu
      · rw [him, hre]
        rw [abs_mul, abs_of_pos hwpos]
        calc
          |t| * w u < 1 * w u := mul_lt_mul_of_pos_right (abs_lt.mpr ht) hwpos
          _ = w u := one_mul _
    · intro hz
      rcases hz with ⟨hzRe, hzIm⟩
      have hwpos := hpos z.re hzRe
      let t : ℝ := z.im / w z.re
      have ht : t ∈ Ioo (-1) 1 := by
        constructor
        · dsimp [t]
          apply (lt_div_iff₀ hwpos).2
          have hlow : -w z.re < z.im := (abs_lt.mp hzIm).1
          nlinarith
        · dsimp [t]
          apply (div_lt_iff₀ hwpos).2
          have hupp : z.im < w z.re := (abs_lt.mp hzIm).2
          nlinarith
      refine ⟨(z.re, t), ?_, ?_⟩
      · exact ⟨hzRe, ht⟩
      · apply Complex.ext <;> simp [φ, t, ne_of_gt hwpos]
  rw [← himage]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image φ hφ

/-- Identity theorem on a vertical region: two functions analytic on the
region that agree on a neighbourhood of one real point of it agree on all
of it. -/
theorem eqOn_verticalRegion {s : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi s))
    (hpos : ∀ u, s < u → 0 < w u) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (verticalRegion s w)) (hg : AnalyticOnNhd ℂ g (verticalRegion s w))
    {O : Set ℂ} (hO : IsOpen O) {u₀ : ℝ} (hu₀ : s < u₀) (hu₀O : (u₀ : ℂ) ∈ O)
    (hfg : EqOn f g O) : EqOn f g (verticalRegion s w) := by
  have huRegion : (u₀ : ℂ) ∈ verticalRegion s w := by
    simp [verticalRegion, hu₀, hpos u₀ hu₀]
  have hfgN : f =ᶠ[𝓝 (u₀ : ℂ)] g := by
    filter_upwards [hO.mem_nhds hu₀O] with z hz
    exact hfg hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (isPreconnected_verticalRegion hw hpos) huRegion hfgN

end Regions


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
