import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.PrimaryLeadingLimit
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # The ratio leading node lies after the dominant clock -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The dominant action precedes the auxiliary ratio's leading node.
Source: `08-mixed.tex:118–127`. -/
private theorem unbalanced_ratio_leading_after_of_tie {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedClockData A dominant) (i : Fin m)
    (hi : 0 < (A.primary g.ratioIndex).coefficient i)
    (hbefore : ∀ j, j < i → (A.primary g.ratioIndex).coefficient j = 0)
    (tie : (∀ q, (A.primary g.ratioIndex).eval (D.reference q) =
        max ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
            ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))) /
          min ((PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q)))
            ((PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q))))) :
    g.leadingNode dominant < i := by
  let other := otherMixedClock dominant
  let d := g.leadingNode dominant
  let e := g.leadingNode other
  let P := A.primary g.ratioIndex
  let Pd := A.primary (g.primaryIndex dominant)
  let Pe := A.primary (g.primaryIndex other)
  let clock : Fin 2 → ℕ → ℝ := fun j q =>
    (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q))
  have hd : d < e := by
    simpa [d, e, other] using g.dominant_earlier
  have hscale_pos : ∀ q j, 0 < D.scale (D.reference q) j := by
    intro q j
    rw [← congrFun (D.reference_scale q) j]
    exact D.flag.positive q j
  have hclock (j : Fin 2) (q : ℕ) :
      clock j q = (A.primary (g.primaryIndex j)).eval (D.reference q) := by
    have href : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
    change (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q)) = _
    rw [A.clock_identity _ href j, g.primary_eq j]
    rfl
  have hclock_top (j : Fin 2) : Tendsto (fun q => clock j q) atTop atTop := by
    fin_cases j
    · simpa [clock] using A.large_clock_regime.2.2.1
    · simpa [clock] using A.large_clock_regime.2.2.2.1
  have hlimD : Tendsto
      (fun q => Pd.eval (D.reference q) / D.scale (D.reference q) d) atTop
      (𝓝 (Pd.coefficient d)) := by
    simpa [Pd, d] using
      (primaryCombination_leading_limit
        (A.primary (g.primaryIndex dominant)) (g.leadingNode dominant)
        (g.leading_pos dominant) (g.leading_before dominant))
  have hlimE : Tendsto
      (fun q => Pe.eval (D.reference q) / D.scale (D.reference q) e) atTop
      (𝓝 (Pe.coefficient e)) := by
    simpa [Pe, e] using
      (primaryCombination_leading_limit
        (A.primary (g.primaryIndex other)) (g.leadingNode other)
        (g.leading_pos other) (g.leading_before other))
  have hscale : Tendsto
      (fun q => D.scale (D.reference q) e / D.scale (D.reference q) d)
      atTop (𝓝 0) := by
    have heq : (fun q => D.scale (D.reference q) e / D.scale (D.reference q) d) =
        fun q => D.flag.scale q e / D.flag.scale q d := by
      funext q
      rw [← congrFun (D.reference_scale q) e, ← congrFun (D.reference_scale q) d]
    rw [heq]
    exact D.flag.hierarchy d e hd
  have hnormRatio : Tendsto
      (fun q => (Pe.eval (D.reference q) / D.scale (D.reference q) e) /
        (Pd.eval (D.reference q) / D.scale (D.reference q) d)) atTop
      (𝓝 (Pe.coefficient e / Pd.coefficient d)) :=
    hlimE.div hlimD (ne_of_gt (g.leading_pos dominant))
  have hfactorSmall : Tendsto
      (fun q => (Pe.eval (D.reference q) / D.scale (D.reference q) e) /
        (Pd.eval (D.reference q) / D.scale (D.reference q) d) *
          (D.scale (D.reference q) e / D.scale (D.reference q) d))
      atTop (𝓝 0) := by
    simpa using hnormRatio.mul hscale
  have hclockRatioEq :
      (fun q => clock other q / clock dominant q) =ᶠ[atTop]
        fun q => (Pe.eval (D.reference q) / D.scale (D.reference q) e) /
          (Pd.eval (D.reference q) / D.scale (D.reference q) d) *
            (D.scale (D.reference q) e / D.scale (D.reference q) d) := by
    have hdomPos : ∀ᶠ q in atTop, 0 < clock dominant q :=
      (hclock_top dominant).eventually (Ioi_mem_atTop 0)
    filter_upwards [hdomPos] with q hq
    have hsD := hscale_pos q d
    have hsE := hscale_pos q e
    have hPd : Pd.eval (D.reference q) ≠ 0 := by
      rw [← hclock dominant q]
      exact ne_of_gt hq
    rw [hclock other q, hclock dominant q]
    field_simp [hPd, ne_of_gt hsD, ne_of_gt hsE] <;> ring_nf <;>
      simp [Pd, Pe, hPd]
  have hclockRatio : Tendsto (fun q => clock other q / clock dominant q)
      atTop (𝓝 0) := hfactorSmall.congr' hclockRatioEq.symm
  have hratioLt : ∀ᶠ q in atTop, clock other q / clock dominant q < 1 :=
    hclockRatio.eventually (Iio_mem_nhds (by norm_num))
  have hdomPos : ∀ᶠ q in atTop, 0 < clock dominant q :=
    (hclock_top dominant).eventually (Ioi_mem_atTop 0)
  have hotherPos : ∀ᶠ q in atTop, 0 < clock other q :=
    (hclock_top other).eventually (Ioi_mem_atTop 0)
  have hotherLt : ∀ᶠ q in atTop, clock other q < clock dominant q := by
    filter_upwards [hratioLt, hdomPos] with q hratio hdom
    calc
      clock other q = (clock other q / clock dominant q) * clock dominant q := by
        field_simp [ne_of_gt hdom]
      _ < 1 * clock dominant q := mul_lt_mul_of_pos_right hratio hdom
      _ = clock dominant q := one_mul _
  have hrecip : Tendsto (fun q => (clock other q)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hclock_top other)
  have hRatioOverDom : Tendsto (fun q => P.eval (D.reference q) / clock dominant q)
      atTop (𝓝 0) := by
    have heq : (fun q => P.eval (D.reference q) / clock dominant q) =ᶠ[atTop]
        fun q => (clock other q)⁻¹ := by
      filter_upwards [hotherLt, hdomPos, hotherPos] with q hlt hdom hother
      have hmaxmin :
          max (clock 0 q) (clock 1 q) / min (clock 0 q) (clock 1 q) =
            clock dominant q / clock other q := by
        fin_cases dominant
        · have hlt01 : clock 1 q < clock 0 q := by
            simpa [other, otherMixedClock] using hlt
          change max (clock 0 q) (clock 1 q) / min (clock 0 q) (clock 1 q) =
            clock 0 q / clock 1 q
          rw [max_eq_left hlt01.le, min_eq_right hlt01.le]
        · have hlt10 : clock 0 q < clock 1 q := by
            simpa [other, otherMixedClock] using hlt
          change max (clock 0 q) (clock 1 q) / min (clock 0 q) (clock 1 q) =
            clock 1 q / clock 0 q
          rw [max_eq_right hlt10.le, min_eq_left hlt10.le]
      rw [tie q, hmaxmin]
      field_simp [ne_of_gt hdom, ne_of_gt hother]
    exact hrecip.congr' heq.symm
  have hRPzero : Tendsto (fun q => P.eval (D.reference q) / Pd.eval (D.reference q))
      atTop (𝓝 0) := by
    have heq : (fun q => P.eval (D.reference q) / Pd.eval (D.reference q)) =
        fun q => P.eval (D.reference q) / clock dominant q := by
      funext q
      rw [hclock dominant q]
    rw [heq]
    exact hRatioOverDom
  have hlimR : Tendsto
      (fun q => P.eval (D.reference q) / D.scale (D.reference q) i) atTop
      (𝓝 (P.coefficient i)) := by
    simpa [P] using
      (primaryCombination_leading_limit (A.primary g.ratioIndex) i hi hbefore)
  have hnormDpos : ∀ᶠ q in atTop,
      0 < Pd.eval (D.reference q) / D.scale (D.reference q) d :=
    hlimD.eventually (Ioi_mem_nhds (g.leading_pos dominant))
  have hRPfactorEq :
      (fun q => P.eval (D.reference q) / Pd.eval (D.reference q)) =ᶠ[atTop]
        fun q => (P.eval (D.reference q) / D.scale (D.reference q) i) /
          (Pd.eval (D.reference q) / D.scale (D.reference q) d) *
            (D.scale (D.reference q) i / D.scale (D.reference q) d) := by
    filter_upwards [hnormDpos] with q hden
    have hsD := hscale_pos q d
    have hsI := hscale_pos q i
    have hPd : Pd.eval (D.reference q) ≠ 0 := by
      intro hz
      simp [hz] at hden
    field_simp [hPd, ne_of_gt hsD, ne_of_gt hsI]
  by_contra hnot
  have hle : i ≤ d := le_of_not_gt hnot
  rcases eq_or_lt_of_le hle with heq | hlt
  · subst i
    have hnormLimit : Tendsto
        (fun q => (P.eval (D.reference q) / D.scale (D.reference q) d) /
          (Pd.eval (D.reference q) / D.scale (D.reference q) d)) atTop
        (𝓝 (P.coefficient d / Pd.coefficient d)) :=
      hlimR.div hlimD (ne_of_gt (g.leading_pos dominant))
    have heqNorm :
        (fun q => P.eval (D.reference q) / Pd.eval (D.reference q)) =ᶠ[atTop]
          fun q => (P.eval (D.reference q) / D.scale (D.reference q) d) /
            (Pd.eval (D.reference q) / D.scale (D.reference q) d) := by
      filter_upwards [hRPfactorEq, Filter.Eventually.of_forall (fun q => hscale_pos q d)]
        with q hfac hs
      calc
        P.eval (D.reference q) / Pd.eval (D.reference q) =
            (P.eval (D.reference q) / D.scale (D.reference q) d) /
              (Pd.eval (D.reference q) / D.scale (D.reference q) d) *
                (D.scale (D.reference q) d / D.scale (D.reference q) d) := hfac
        _ = _ := by simp [ne_of_gt hs]
    have hRPnorm : Tendsto
        (fun q => P.eval (D.reference q) / Pd.eval (D.reference q)) atTop
        (𝓝 (P.coefficient d / Pd.coefficient d)) := hnormLimit.congr' heqNorm.symm
    have hlimEq := tendsto_nhds_unique hRPzero hRPnorm
    have hpos : 0 < P.coefficient d / Pd.coefficient d :=
      div_pos hi (g.leading_pos dominant)
    linarith
  · have hscaleSmall : Tendsto
        (fun q => D.scale (D.reference q) d / D.scale (D.reference q) i)
        atTop (𝓝 0) := by
      have heq : (fun q => D.scale (D.reference q) d / D.scale (D.reference q) i) =
          fun q => D.flag.scale q d / D.flag.scale q i := by
        funext q
        rw [← congrFun (D.reference_scale q) d, ← congrFun (D.reference_scale q) i]
      rw [heq]
      exact D.flag.hierarchy i d hlt
    have hscaleSmallPos : ∀ q,
        0 < D.scale (D.reference q) d / D.scale (D.reference q) i :=
      fun q => div_pos (hscale_pos q d) (hscale_pos q i)
    have hscaleSmallWithin : Tendsto
        (fun q => D.scale (D.reference q) d / D.scale (D.reference q) i)
        atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hscaleSmall
        (Eventually.of_forall hscaleSmallPos)
    have hscaleBig : Tendsto
        (fun q => D.scale (D.reference q) i / D.scale (D.reference q) d)
        atTop atTop := by
      have hinv := hscaleSmallWithin.inv_tendsto_nhdsGT_zero
      have heq : (fun q => D.scale (D.reference q) i / D.scale (D.reference q) d) =
          fun q => (D.scale (D.reference q) d / D.scale (D.reference q) i)⁻¹ := by
        funext q
        exact (inv_div (D.scale (D.reference q) d) (D.scale (D.reference q) i)).symm
      rw [heq]
      exact hinv
    have hfactorPos : 0 < P.coefficient i / Pd.coefficient d :=
      div_pos hi (g.leading_pos dominant)
    have hRPbig' : Tendsto
        (fun q => (P.eval (D.reference q) / D.scale (D.reference q) i) /
          (Pd.eval (D.reference q) / D.scale (D.reference q) d) *
            (D.scale (D.reference q) i / D.scale (D.reference q) d))
        atTop atTop := hlimR.div hlimD (ne_of_gt (g.leading_pos dominant)) |>.pos_mul_atTop
          hfactorPos hscaleBig
    have hRPbig : Tendsto
        (fun q => P.eval (D.reference q) / Pd.eval (D.reference q)) atTop atTop :=
      hRPbig'.congr' hRPfactorEq.symm
    have hgt : ∀ᶠ q in atTop, 1 < P.eval (D.reference q) / Pd.eval (D.reference q) :=
      hRPbig.eventually (Ioi_mem_atTop 1)
    have hltOne : ∀ᶠ q in atTop, P.eval (D.reference q) / Pd.eval (D.reference q) < 1 :=
      hRPzero.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨q, hq⟩ := (hgt.and hltOne).exists
    exact (lt_irrefl (1 : ℝ)) (lt_trans hq.1 hq.2)

/-- The dominant action precedes the auxiliary ratio's leading node.
Source: `08-mixed.tex:113–127`. -/
theorem unbalanced_ratio_leading_after {A : PrimitiveFlagMap (.mixed S C) D} {dominant : Fin 2}
    (g : MixedUnbalancedClockData A dominant) (i : Fin m)
    (hi : 0 < (A.primary g.ratioIndex).coefficient i)
    (hbefore : ∀ j, j < i → (A.primary g.ratioIndex).coefficient j = 0) :
    g.leadingNode dominant < i := by
  rcases g.ratio_evidence with tie | rows
  · exact unbalanced_ratio_leading_after_of_tie g i hi hbefore tie
  · exact (g.rows_facts rows i hi hbefore).1

end Hilbert16.MixedLayers
