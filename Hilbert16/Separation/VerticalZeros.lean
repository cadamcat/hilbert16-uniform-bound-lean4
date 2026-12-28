import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RealBarrier
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.TerminalNegativity
/-!
The corrected barriers have positive real-ray values and negative germs at
both original outer sides under one common threshold. Continuity then gives
zeros strictly inside every signed vertical slice. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- A positive left value and a negative germ at the omitted right endpoint
force an interior zero of a continuous function on a half-open interval. -/
theorem exists_zero_mem_Ioo_of_pos_of_eventually_neg {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hf : ContinuousOn f (Ico 0 s)) (hzero : 0 < f 0)
    (hnegative : ∀ᶠ v in 𝓝[<] s, f v < 0) :
    ∃ v ∈ Ioo 0 s, f v = 0 := by
  obtain ⟨v, hv, hfv⟩ := ((show ∀ᶠ v in 𝓝[<] s, v ∈ Ioo 0 s from Ioo_mem_nhdsLT hs).and hnegative).exists
  have hcontinuous : ContinuousOn f (Icc 0 v) :=
    hf.mono (fun x hx => ⟨hx.1, hx.2.trans_lt hv.2⟩)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hv.1.le hcontinuous ⟨hfv.le, hzero.le⟩
  have hxpositive : 0 < x := by
    by_contra h
    have heq : x = 0 := le_antisymm (le_of_not_gt h) hx.1
    rw [heq] at hfx
    linarith
  exact ⟨x, ⟨hxpositive, hx.2.trans_lt hv.2⟩, hfx⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Analytic retained scales and a positive-real analytic current logarithm
make the full inward-biased barrier continuous on their common domain. -/
theorem continuousOn_inwardBiasedCoupledBarrier (G : CoupledFamily A E p ell)
    {i : ι} {ub W K : ℝ} {bias : ℂ → ℂ} {U : Set ℂ}
    (hscale : ∀ r, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U)
    (hlog : AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias p) U)
    (hpositive : ∀ z ∈ U, 0 < (inwardBiasedCoupledLogarithm G i ub bias p z).re) :
    ContinuousOn (inwardBiasedCoupledBarrier G i ub bias W K) U := by
  intro z hz
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (hpositive z hz))
  have hden : ContinuousAt (fun w => Complex.exp
      ((K : ℂ) * Complex.log (inwardBiasedCoupledLogarithm G i ub bias p w))) z :=
    (continuousAt_const.mul ((hlog z hz).continuousAt.clog hslit)).cexp
  have hcurrent := (hscale p le_rfl z hz).continuousAt
  exact ((hcurrent.sub (continuousAt_const.mul (tendsto_finsetSum _ fun r hr =>
    (hscale r (Finset.mem_filter.mp hr).2.le z hz).continuousAt))).sub
      (hcurrent.div hden (Complex.exp_ne_zero _))).continuousWithinAt

/-- A positive real-ray value and an actual negative interior germ at an
outer side give a zero strictly between them in the clipped domain. -/
theorem exists_coupled_vertical_zero (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub : ℝ} {bias : ℂ → ℂ} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hcut : ub < u)
    (hcontinuous : ContinuousOn
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re}))
    (hpositive : 0 < (inwardBiasedCoupledBarrier G i ub bias
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (u : ℂ)).re)
    (hnegative : ∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p]
      (atHeight sign u (((A.test i).geometry.room sign p).side u)),
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower w).re < 0) :
    ∃ v ∈ Ioo 0 (((A.test i).geometry.room sign p).side u),
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
  let geometry := (A.test i).geometry
  let s := (geometry.room sign p).side u
  have hroomStart : (geometry.room sign p).start < u := by
    rwa [geometry.common_start]
  have hs : 0 < s := by
    have hord := (geometry.room sign p).ordered u hroomStart
    have hgood := ((geometry.room sign p).collar_small u hroomStart).1
    have hcollar := (geometry.room sign p).collar_positive u hroomStart
    have hwidth := (geometry.room sign p).side_positive u hroomStart
    dsimp only [s]
    linarith
  have hheight : Continuous (atHeight sign u) := by
    unfold atHeight
    fun_prop
  have hmem {v : ℝ} (hv : v ∈ Ico 0 s) :
      atHeight sign u v ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    · simpa only [atHeight_re] using hu
    · simpa only [signedHeight_atHeight] using hv.1
    · simpa only [signedHeight_atHeight, atHeight_re] using hv.2
  have hlimit : Tendsto (atHeight sign u) (𝓝[<] s)
      (𝓝[coupledDomain (rootClippedGeometry geometry) sign p] (atHeight sign u s)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hs]
    exact hheight.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun v hv => hmem ⟨hv.1.le, hv.2⟩)
  apply exists_zero_mem_Ioo_of_pos_of_eventually_neg hs
  · exact Complex.continuous_re.comp_continuousOn
      (hcontinuous.comp hheight.continuousOn fun v hv =>
        ⟨⟨sign, hmem hv⟩, by
          change ub < (atHeight sign u v).re
          rwa [atHeight_re]⟩)
  · simpa only [atHeight, mul_zero, Complex.ofReal_zero, add_zero] using hpositive
  · exact hlimit.eventually hnegative

/-- One common threshold and one analytic correction family have quantitative
positive real-ray values, negative continuous terminal traces, and an actual
zero strictly inside each signed vertical slice. All retained analytic lifts
and common approximation errors are preserved. -/
theorem exists_inward_coupled_corrections_with_vertical_zeros
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖inwardBiasedCoupledRate G i ub bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖inwardBiasedCoupledLogarithm G i ub bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ U, 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo 0 (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
  obtain ⟨base, error, bias, cutFloor, hfloor, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_negative_terminal_traces G Q
  obtain ⟨far, hbase, hpositive⟩ :=
    exists_coupled_real_barrier_positive_threshold base Q error Q.sideWeight
  refine ⟨far, error, bias, cutFloor, hfloor, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hterminal⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  have hreal : (u : ℂ) ∈ fullCoupledDomain
      (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu⟩, hcut⟩
  have hbound := hpositive i u hu (hcutReady u hcut.le)
    (fun r => inwardBiasedCoupledRate G i ub bias r (u : ℂ))
    (inwardBiasedCoupledLogarithm G i ub bias p (u : ℂ))
    (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
    (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
    (by linarith [(A.test i).geometry.sidePower_lower])
    (fun r hr => by simpa only [Complex.ofReal_re] using hscaleError r (u : ℂ) hr hreal)
    (by simpa only [Complex.ofReal_re] using hlogError p (u : ℂ) (Or.inl le_rfl) hreal)
  change Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
    (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower (u : ℂ)).re at hbound
  refine ⟨hbound, ?_⟩
  intro sign
  obtain ⟨hcontinuous, hnegative, hgerm⟩ := hterminal sign u hu hcut
  refine ⟨hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    ((by positivity : 0 < Real.exp ((A.test i).path.referenceLog p u - 1) / 2).trans_le hbound)
    hgerm

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_zero_mem_Ioo_of_pos_of_eventually_neg
#print axioms Hilbert16.Separation.continuousOn_inwardBiasedCoupledBarrier
#print axioms Hilbert16.Separation.exists_coupled_vertical_zero

#print axioms Hilbert16.Separation.exists_inward_coupled_corrections_with_vertical_zeros
