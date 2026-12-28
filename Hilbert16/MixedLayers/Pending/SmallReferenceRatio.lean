import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.PrimaryLeadingLimit
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:105–127`.

The two normalized primary clocks tend to their positive leading coefficients by hP. Their leading nodes are ordered by g.dominant_earlier, so the later/earlier scale ratio tends to zero by flag hierarchy. Multiply that ratio by the quotient of the normalized clocks, rewriting actual clocks with clock_identity at each reference point and g.primary_eq. Constants: the leading coefficient of clock0 is strictly positive; reference points are in D.domain by reference_ordinary/reference_free; hP is an explicit proved-lemma input. -/
theorem mixedSmall_reference_ratio {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    (hP : ∀ j : Fin 2, Tendsto
      (fun q => (A.primary (g.primaryIndex j)).eval (D.reference q) /
        D.scale (D.reference q) (g.leadingNode j)) atTop
      (𝓝 ((A.primary (g.primaryIndex j)).coefficient (g.leadingNode j)))) :
    Tendsto (fun q => (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)) /
      (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q))) atTop (𝓝 0) := by
  let P0 := A.primary (g.primaryIndex 0)
  let P1 := A.primary (g.primaryIndex 1)
  let s0 : ℕ → ℝ := fun q => D.scale (D.reference q) (g.leadingNode 0)
  let s1 : ℕ → ℝ := fun q => D.scale (D.reference q) (g.leadingNode 1)
  let n0 : ℕ → ℝ := fun q => P0.eval (D.reference q) / s0 q
  let n1 : ℕ → ℝ := fun q => P1.eval (D.reference q) / s1 q
  let a0 : ℝ := P0.coefficient (g.leadingNode 0)
  let a1 : ℝ := P1.coefficient (g.leadingNode 1)
  have ha0 : 0 < a0 := by
    exact g.leading_pos 0
  have hn0 : Tendsto n0 atTop (𝓝 a0) := by
    simpa [n0, P0, s0, a0] using hP 0
  have hn1 : Tendsto n1 atTop (𝓝 a1) := by
    simpa [n1, P1, s1, a1] using hP 1
  have hnormalized : Tendsto (fun q => n1 q / n0 q) atTop (𝓝 (a1 / a0)) :=
    hn1.div hn0 (ne_of_gt ha0)

  have horder : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hscaleEq :
      (fun q => s1 q / s0 q) =
        fun q => D.flag.scale q (g.leadingNode 1) / D.flag.scale q (g.leadingNode 0) := by
    funext q
    dsimp [s1, s0]
    rw [← congrFun (D.reference_scale q) (g.leadingNode 1),
      ← congrFun (D.reference_scale q) (g.leadingNode 0)]
  have hscale : Tendsto (fun q => s1 q / s0 q) atTop (𝓝 0) := by
    rw [hscaleEq]
    exact D.flag.hierarchy (g.leadingNode 0) (g.leadingNode 1) horder
  have hproduct : Tendsto (fun q => s1 q / s0 q * (n1 q / n0 q)) atTop
      (𝓝 (0 * (a1 / a0))) := hscale.mul hnormalized

  have hdomain : ∀ q, D.reference q ∈ D.domain := by
    intro q
    exact ⟨D.reference_ordinary q, D.reference_free q⟩
  have hclock (j : Fin 2) (q : ℕ) :
      (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q)) =
        (A.primary (g.primaryIndex j)).eval (D.reference q) := by
    rw [A.clock_identity (D.reference q) (hdomain q) j, g.primary_eq j]
    rfl
  have hn0_ne : ∀ᶠ q in atTop, n0 q ≠ 0 :=
    hn0.eventually_ne (ne_of_gt ha0)
  have hratio_eq :
      (fun q => (PrimitiveCertificate.mixed S C).clock 1
          (A.arguments (D.reference q)) /
        (PrimitiveCertificate.mixed S C).clock 0
          (A.arguments (D.reference q))) =ᶠ[atTop]
        fun q => s1 q / s0 q * (n1 q / n0 q) := by
    filter_upwards [hn0_ne] with q hq
    have hs0 : s0 q ≠ 0 := ne_of_gt (by
      change 0 < D.scale (D.reference q) (g.leadingNode 0)
      rw [← congrFun (D.reference_scale q) (g.leadingNode 0)]
      exact D.flag.positive q (g.leadingNode 0))
    have hs1 : s1 q ≠ 0 := ne_of_gt (by
      change 0 < D.scale (D.reference q) (g.leadingNode 1)
      rw [← congrFun (D.reference_scale q) (g.leadingNode 1)]
      exact D.flag.positive q (g.leadingNode 1))
    have hP0 : P0.eval (D.reference q) ≠ 0 := by
      intro hzero
      apply hq
      simp [n0, hzero]
    calc
      _ = P1.eval (D.reference q) / P0.eval (D.reference q) := by
        rw [hclock 1 q, hclock 0 q]
      _ = s1 q / s0 q * (n1 q / n0 q) := by
        dsimp [n1, n0]
        field_simp [hs0, hs1, hP0]
        <;> ring
  have hresult := Tendsto.congr' hratio_eq.symm hproduct
  simpa using hresult

end Hilbert16.MixedLayers
