import Mathlib.Analysis.Analytic.IsolatedZeros
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.FreeCorrections
import Hilbert16.Separation.GoodPhase
/-!
The final free logarithm agrees with the exponential throughout each
original angular room. Continuation follows a vertical segment inside
the path domain, without requiring that domain to be connected.
Source: §2, lines 288–364; §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The entire vertical segment from an admitted angular point to its
real projection lies in the original free-path domain. -/
theorem atHeight_mem_path_of_between (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    {v : ℝ} (hv : v ∈ Icc (min 0 (signedHeight sign z)) (max 0 (signedHeight sign z))) :
    atHeight sign z.re v ∈ P.domain := by
  have hstart : geometry.commonStart < z.re := by
    have h := hz.1
    rwa [geometry.common_start] at h
  have horder := (geometry.room sign j).ordered z.re hz.1
  have hgood := ((geometry.room sign j).collar_small z.re hz.1).1
  have hcollar := (geometry.room sign j).collar_positive z.re hz.1
  have hwidth := (geometry.room sign j).side_positive z.re hz.1
  have hupper : v < (geometry.room sign j).upper z.re :=
    hv.2.trans_lt (max_lt (by linarith) hz.2.2)
  by_cases hlower : (geometry.room sign j).lower z.re < v
  · apply geometry.path_domain sign j
    exact (atHeight_mem_band_iff _ _ _).mpr ⟨hz.1, hlower, hupper⟩
  · have hnonneg : 0 ≤ v := by
      by_contra h
      have hnegative := lt_of_not_ge h
      have hmin : min 0 (signedHeight sign z) < 0 := hv.1.trans_lt hnegative
      have hheight : signedHeight sign z < 0 := by simpa only [min_lt_iff, lt_self_iff_false,
        false_or] using hmin
      have hle : signedHeight sign z ≤ v := by
        simpa only [min_eq_right hheight.le] using hv.1
      exact hlower (hz.2.1.trans_le hle)
    have hside : v < (geometry.room sign j).side z.re := by
      have hle := le_of_not_gt hlower
      linarith [horder.1, horder.2.1]
    obtain ⟨l, _, hband, _⟩ := mem_coupledDomain_of_nonneg_below_outer_side
      geometry sign j (z := atHeight sign z.re v)
      (by simpa only [atHeight_re] using hstart)
      (by simpa only [signedHeight_atHeight] using hnonneg)
      (by simpa only [signedHeight_atHeight, atHeight_re] using hside)
    exact geometry.path_domain sign l hband

/-- The normalized smallest free logarithm agrees with the exponential
on the real ray. -/
theorem smallest_freeLog_eq_exp_real (P : FreePath F) {r : Fin k}
    (hr : F.freeNode r = P.smallestNode) {u : ℝ} (hu : P.start < u) :
    P.freeLog u r = Complex.exp u := by
  apply Complex.ext
  · have h := P.free_agreement r u hu
    rw [hr, P.smallest_log u hu] at h
    simpa only [Complex.exp_ofReal_re] using h.symm
  · simpa only [Complex.exp_ofReal_im] using P.freeLog_real u hu r

/-- The real normalization determines the smallest free logarithm on
every original angular room, including its extra room beyond the side. -/
theorem smallest_freeLog_eq_exp_on_band (geometry : AngularGeometry P)
    {r : Fin k} (hr : F.freeNode r = P.smallestNode) (sign : Bool) (j : Fin m) :
    EqOn (fun z => P.freeLog z r) Complex.exp (geometry.room sign j).domain := by
  intro z hz
  let s := (atHeight sign z.re) ''
    Icc (min 0 (signedHeight sign z)) (max 0 (signedHeight sign z))
  have hs : s ⊆ P.domain := by
    rintro w ⟨v, hv, rfl⟩
    exact atHeight_mem_path_of_between geometry hz hv
  have hcont : Continuous (atHeight sign z.re) := by
    unfold atHeight
    fun_prop
  have hpre : IsPreconnected s := isPreconnected_Icc.image _ hcont.continuousOn
  have hzero : (z.re : ℂ) ∈ s := by
    refine ⟨0, ⟨min_le_left _ _, le_max_left _ _⟩, ?_⟩
    simp [atHeight]
  have hzmem : z ∈ s := by
    refine ⟨signedHeight sign z, ⟨min_le_right _ _, le_max_right _ _⟩, ?_⟩
    exact atHeight_signedHeight sign z
  have hu : P.start < z.re := geometry.path_start.trans_lt (by
    have h := hz.1
    rwa [geometry.common_start] at h)
  have htend : Tendsto (fun n : ℕ =>
      ((z.re + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (z.re : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h : Tendsto (fun n : ℕ => z.re + 1 / ((n : ℝ) + 1)) atTop (𝓝 z.re) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add z.re
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hanalytic : AnalyticOnNhd ℂ (fun w => P.freeLog w r) s :=
    fun w hw => analyticAt_pi_iff.mp (P.freeLog_analytic w (hs hw)) r
  have heq := hanalytic.eqOn_of_preconnected_of_frequently_eq
      (fun w _ => analyticAt_id.cexp)
        hpre hzero (htend.frequently (Frequently.of_forall fun n =>
          smallest_freeLog_eq_exp_real P hr (by
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)))
  exact heq hzmem

end Hilbert16.Separation

#print axioms Hilbert16.Separation.atHeight_mem_path_of_between
#print axioms Hilbert16.Separation.smallest_freeLog_eq_exp_real
#print axioms Hilbert16.Separation.smallest_freeLog_eq_exp_on_band
