import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrier
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.VerticalZeros
/-!
The actual corrected barrier is positive at the preserved outer good
contour and negative near the original side. Its vertical zeros can
therefore be chosen strictly above good, in the pure outer piece.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- A positive value at the included endpoint and a negative germ at the
omitted endpoint force a zero strictly between the two endpoints. -/
theorem exists_zero_mem_Ioo_of_pos_of_eventually_neg_between {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Ico a b)) (hpositive : 0 < f a)
    (hnegative : ∀ᶠ v in 𝓝[<] b, f v < 0) :
    ∃ v ∈ Ioo a b, f v = 0 := by
  obtain ⟨v, hv, hfv⟩ := ((show ∀ᶠ v in 𝓝[<] b, v ∈ Ioo a b from
    Ioo_mem_nhdsLT hab).and hnegative).exists
  have hcontinuous : ContinuousOn f (Icc a v) :=
    hf.mono (fun x hx => ⟨hx.1, hx.2.trans_lt hv.2⟩)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hv.1.le hcontinuous ⟨hfv.le, hpositive.le⟩
  have hxpositive : a < x := by
    by_contra h
    have heq : x = a := le_antisymm (le_of_not_gt h) hx.1
    rw [heq] at hfx
    linarith
  exact ⟨x, ⟨hxpositive, hx.2.trans_lt hv.2⟩, hfx⟩

/-- Every height from the outer good contour to the broad upper boundary
lies in the pure outer piece, above the last selected join collar. -/
theorem height_mem_outer_interior_of_ge_good {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u v : ℝ} (hu : geometry.commonStart < u)
    (hgood : (geometry.room sign p).good u ≤ v)
    (hupper : v < (geometry.room sign p).upper u) :
    atHeight sign u v ∈ coupledInterior geometry sign p p := by
  have hpstart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hporder := (geometry.room sign p).ordered u hpstart
  have hpcollar := (geometry.room sign p).collar_positive u hpstart
  refine ⟨(atHeight_mem_band_iff _ _ _).mpr ⟨hpstart, by linarith, hupper⟩,
    ?_, fun h => (lt_irrefl p h).elim⟩
  intro hpos
  let prev : Fin m := ⟨p.val - 1, by have := p.isLt; omega⟩
  have hprevstart : (geometry.room sign prev).start < u := by rwa [geometry.common_start]
  have hnext : prev.val + 1 < m := by dsimp only [prev]; have := p.isLt; omega
  have hnextp : (⟨prev.val + 1, hnext⟩ : Fin m) = p := by
    apply Fin.ext
    dsimp only [prev]
    omega
  have hnest := geometry.contours_nested sign prev hnext u hu
  rw [hnextp] at hnest
  have hprevorder := ((geometry.room sign prev).ordered u hprevstart).2.1
  have hprevwidth := (geometry.room sign prev).side_positive u hprevstart
  simp only [atHeight_re, signedHeight_atHeight]
  change (geometry.room sign prev).good u + (geometry.room sign prev).collarWidth u < v
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Positive good-contour values and the actual negative terminal germ
give zeros strictly in the pure outer piece of each vertical slice. -/
theorem exists_coupled_outer_vertical_zero (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub : ℝ} {bias : ℂ → ℂ} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hcut : ub < u)
    (hcontinuous : ContinuousOn
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re}))
    (hpositive : 0 < (inwardBiasedCoupledBarrier G i ub bias
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re)
    (hnegative : ∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p]
      (atHeight sign u (((A.test i).geometry.room sign p).side u)),
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower w).re < 0) :
    ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u),
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ∧
      atHeight sign u v ∈ coupledInterior (A.test i).geometry sign p p ∧
      atHeight sign u v ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
  let geometry := (A.test i).geometry
  let a := (geometry.room sign p).good u
  let s := (geometry.room sign p).side u
  have hroomStart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hord := (geometry.room sign p).ordered u hroomStart
  have hgood := ((geometry.room sign p).collar_small u hroomStart).1
  have hcollar := (geometry.room sign p).collar_positive u hroomStart
  have hwidth := (geometry.room sign p).side_positive u hroomStart
  have has : a < s := by dsimp only [a, s]; linarith
  have hsupper : s < (geometry.room sign p).upper u := by dsimp only [s]; linarith
  have hheight : Continuous (atHeight sign u) := by unfold atHeight; fun_prop
  have hmem {v : ℝ} (hv : v ∈ Ico a s) :
      atHeight sign u v ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    · simpa only [atHeight_re] using hu
    · rw [signedHeight_atHeight]
      exact hgood.le.trans hv.1
    · simpa only [signedHeight_atHeight, atHeight_re] using hv.2
  have hlimit : Tendsto (atHeight sign u) (𝓝[<] s)
      (𝓝[coupledDomain (rootClippedGeometry geometry) sign p] (atHeight sign u s)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT has]
    exact hheight.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun v hv => hmem ⟨hv.1.le, hv.2⟩)
  obtain ⟨v, hv, hzero⟩ := exists_zero_mem_Ioo_of_pos_of_eventually_neg_between has
    (Complex.continuous_re.comp_continuousOn
      (hcontinuous.comp hheight.continuousOn fun w hw =>
        ⟨⟨sign, hmem hw⟩, by change ub < (atHeight sign u w).re; rwa [atHeight_re]⟩))
    hpositive (hlimit.eventually hnegative)
  exact ⟨v, hv, hzero,
    height_mem_outer_interior_of_ge_good geometry sign p hu hv.1.le (hv.2.trans hsupper),
    hmem ⟨hv.1.le, hv.2⟩⟩

/-- One common analytic correction family has positive real and good
contour values, negative terminal traces, and zeros strictly between each
outer good contour and old side. The zeros retain explicit membership in
the original pure outer piece and the clipped analytic domain. -/
theorem exists_inward_coupled_corrections_with_outer_zeros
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
          let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower goodZ).re ∧
          (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower goodZ).re ∧
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ∧
            atHeight sign u v ∈ coupledInterior (A.test i).geometry sign p p ∧
            atHeight sign u v ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
  obtain ⟨base, error, bias, cutFloor, hfloor, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_vertical_zeros G Q
  obtain ⟨far, hbase, hpositive⟩ :=
    exists_belowGood_barrier_positive_threshold base Q error Q.sideWeight
  refine ⟨far, error, bias, cutFloor, hfloor, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  obtain ⟨hreal, hterminal⟩ := hpoint u hu hcut
  refine ⟨hreal, ?_⟩
  intro sign
  let geometry := (A.test i).geometry
  let goodZ := atHeight sign u ((geometry.room sign p).good u)
  have hzre : goodZ.re = u := atHeight_re _ _ _
  have hroomStart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hord := (geometry.room sign p).ordered u hroomStart
  have hgood := ((geometry.room sign p).collar_small u hroomStart).1
  have hcollar := (geometry.room sign p).collar_positive u hroomStart
  have hwidth := (geometry.room sign p).side_positive u hroomStart
  have hgoodSide : (geometry.room sign p).good u < (geometry.room sign p).side u := by linarith
  have hgoodUpper : (geometry.room sign p).good u < (geometry.room sign p).upper u := by linarith
  have hband : goodZ ∈ (geometry.room sign p).domain := good_height_mem_band _ hroomStart
  have hpiece : goodZ ∈ coupledInterior geometry sign p p :=
    height_mem_outer_interior_of_ge_good geometry sign p hu le_rfl hgoodUpper
  have hclip : goodZ ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
    · rwa [hzre]
    · simpa only [goodZ, signedHeight_atHeight] using hgood.le
    · simpa only [goodZ, signedHeight_atHeight, atHeight_re] using hgoodSide
  have horiginal := (rootClippedNarrowing geometry p).coupled_subset sign hclip
  have hU : goodZ ∈ fullCoupledDomain (rootClippedGeometry geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨sign, hclip⟩, by change ub < goodZ.re; rwa [hzre]⟩
  have hscalePure : ∀ r, p ≤ r →
      ‖inwardBiasedCoupledRate G i ub bias r goodZ -
        (geometry.determination sign p).scale r goodZ‖ ≤ error.value goodZ.re := by
    intro r hr
    have hraw := (fullCoupledRate_eqOn Q i sign r hr horiginal).trans
      ((G.packet i sign).rate_piece p le_rfl r goodZ hr hpiece horiginal)
    have h := hscaleError r goodZ hr hU
    rwa [hraw] at h
  have hlogPure : ‖inwardBiasedCoupledLogarithm G i ub bias p goodZ -
      (geometry.determination sign p).logarithm p goodZ‖ ≤ error.value goodZ.re := by
    have h := hlogError p goodZ (Or.inl le_rfl) hU
    rwa [fullRawLog_on_piece G le_rfl hpiece hclip p] at h
  have hgoodPositive := hpositive i sign p goodZ
    (fun r => inwardBiasedCoupledRate G i ub bias r goodZ)
    (inwardBiasedCoupledLogarithm G i ub bias p goodZ)
    geometry.sideWeight geometry.sidePower le_rfl hband
    (by simpa only [goodZ, signedHeight_atHeight] using hgood.le)
    (by simp only [goodZ, geometry, signedHeight_atHeight, atHeight_re, le_refl])
    (by rw [hzre]; exact hcutReady u hcut.le)
    geometry.sideWeight_positive.le (Q.side_weight_bound i) geometry.sidePower_lower
    hscalePure hlogPure
  change 0 < (inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight
      geometry.sidePower goodZ).re ∧
    ((geometry.determination sign p).scale p goodZ).re / 2 ≤
      (inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight geometry.sidePower goodZ).re
    at hgoodPositive
  obtain ⟨hcontinuous, hnegative, hgerm, _⟩ := hterminal sign
  refine ⟨hgoodPositive.1, hgoodPositive.2, hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_outer_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    hgoodPositive.1 hgerm

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_zero_mem_Ioo_of_pos_of_eventually_neg_between
#print axioms Hilbert16.Separation.height_mem_outer_interior_of_ge_good
#print axioms Hilbert16.Separation.exists_coupled_outer_vertical_zero

#print axioms Hilbert16.Separation.exists_inward_coupled_corrections_with_outer_zeros
