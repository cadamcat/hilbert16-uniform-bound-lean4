import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.TerminalNegativity
/-!
Negative terminal traces for a bias that also dominates the geometry and
correction errors by the fixed factor `nonfinalBiasDomination Q`.
Source: 03-separation.tex:321–433; 02-flags.tex:389–406.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Negative terminal traces for a bias that also dominates the geometry and
correction errors by the fixed factor `nonfinalBiasDomination Q`. -/
theorem exists_inward_coupled_corrections_with_negative_terminal_traces_dominated
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      BiasDominates Q far cutFloor bias ∧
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
        ∀ sign u, (A.test i).geometry.commonStart < u → ub < u →
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          ∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0 := by
  obtain ⟨terminalFar, terminalError, _, hterminal⟩ := exists_terminal_coupled_barrier_control G Q
  obtain ⟨cFar, _, scaleError, _, cFloor, _, hcFloor, _, hcompat⟩ :=
    exists_compatible_retained_corrections_on_ready_cuts G Q
  let D := 2 + |Q.sideWeight| * (m : ℝ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let K₀ : ℝ := max 4 (nonfinalBiasDomination Q)
  have hK₀nonneg : 0 ≤ K₀ := by
    dsimp only [K₀]
    exact (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hfour_le : (4 : ℝ) ≤ K₀ := by
    dsimp only [K₀]
    exact le_max_left _ _
  let target : VanishingModulus :=
    ⟨fun u => K₀ * (A.geometry_error.value u + D * terminalError.value u +
        (m : ℝ) * scaleError.value u + Real.exp (-u)),
      fun u => mul_nonneg hK₀nonneg
        (add_nonneg (add_nonneg (add_nonneg (A.geometry_error.nonnegative u)
          (mul_nonneg hD (terminalError.nonnegative u)))
          (mul_nonneg (Nat.cast_nonneg m) (scaleError.nonnegative u)))
          (Real.exp_pos _).le), by
      simpa only [mul_zero, add_zero] using
        (((A.geometry_error.tends_zero.add (terminalError.tends_zero.const_mul D)).add
          (scaleError.tends_zero.const_mul (m : ℝ))).add
            Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K₀⟩
  obtain ⟨biasFar, error, bias, biasFloor, _, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hglobal, hcorrection⟩ :=
    exists_inward_coupled_proxy_corrections_with_global_bias_bounds G Q target
  obtain ⟨far, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height
    (combineCoupledFarThreshold cFar (combineCoupledFarThreshold biasFar terminalFar)) zero_lt_one
  have hcReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      cFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).1
  have hrestReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      (combineCoupledFarThreshold biasFar terminalFar).threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hbase i u h)).2
  have hbiasReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      biasFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hrestReady h)).1
  have hterminalReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      terminalFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hrestReady h)).2
  let cutFloor := max cFloor biasFloor
  have hcutFloor : 0 ≤ cutFloor := hcFloor.trans (le_max_left _ _)
  have hdominates : BiasDominates Q far cutFloor bias := by
    intro i ub hub hanchor hready z hz
    have hcUb : cFloor ≤ ub := (le_max_left _ _).trans hub
    obtain ⟨_, _, _, _, _, _, hpoint, _⟩ :=
      hcorrection i ub ((le_max_right cFloor biasFloor).trans hub) hanchor
        (fun u hu => hbiasReady (hready u hu))
    have htarget : target.value z.re ≤ (bias z).re := (hpoint z hz).2.1
    have hsumLe : ∑ r ∈ Finset.univ.filter (p ≤ ·),
        ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
        (m : ℝ) * scaleError.value z.re := by
      calc
        _ ≤ ∑ r ∈ Finset.univ.filter (p ≤ ·), scaleError.value z.re :=
          Finset.sum_le_sum fun r hr => by
            obtain ⟨_, _, _, _, hrate, _, _⟩ :=
              hcompat i ub hcUb hanchor (fun u hu => hcReady (hready u hu)) r
                (Finset.mem_filter.mp hr).2
            exact hrate z hz
        _ ≤ ∑ _r : Fin m, scaleError.value z.re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => scaleError.nonnegative _)
        _ = _ := by simp
    have hgeom : (A.test i).geometry.error.value z.re ≤ A.geometry_error.value z.re :=
      A.geometry_error_bound i z.re (by
        obtain ⟨sign, j, _, hband, _⟩ := hz.1
        exact (A.test i).cut_le_re_of_mem_room (rootClippedRoom_domain_subset _ sign j hband))
    have hpack : (A.test i).geometry.error.value z.re +
        ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
        A.geometry_error.value z.re + D * terminalError.value z.re +
          (m : ℝ) * scaleError.value z.re + Real.exp (-z.re) := by
      linarith [hgeom, hsumLe, mul_nonneg hD (terminalError.nonnegative z.re),
        (Real.exp_pos (-z.re)).le]
    have hleft : 0 ≤ (A.test i).geometry.error.value z.re +
        ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ :=
      add_nonneg ((A.test i).geometry.error.nonnegative z.re)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc
      nonfinalBiasDomination Q * ((A.test i).geometry.error.value z.re +
          ∑ r ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖)
        ≤ K₀ * ((A.test i).geometry.error.value z.re +
          ∑ r ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K₀]; exact le_max_right _ _) hleft
      _ ≤ K₀ * (A.geometry_error.value z.re + D * terminalError.value z.re +
          (m : ℝ) * scaleError.value z.re + Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left hpack hK₀nonneg
      _ = target.value z.re := rfl
      _ ≤ (bias z).re := htarget
  refine ⟨far, error, bias, cutFloor, hcutFloor, fun i u h => hQ i u (hbiasReady h),
    hbiasAnalytic, hbiasLimit, hbiasSector,
    fun z hz => (hglobal z ((le_max_right cFloor biasFloor).trans hz)).1, hdominates, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hpoint, _⟩ :=
    hcorrection i ub ((le_max_right cFloor biasFloor).trans hub) hanchor
      (fun u hu => hbiasReady (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity, hscaleError,
    hlogError, fun z hz => (hpoint z hz).2.2.2, ?_⟩
  intro sign u hu hcut
  let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
  have hzre : z.re = u := atHeight_re _ _ _
  have hroomStart : ((A.test i).geometry.room sign p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hz : z ∈ ((A.test i).geometry.room sign p).domain := side_height_mem_band _ hroomStart
  have hready : far.threshold.Ready (A.test i).path u := hcutReady u hcut.le
  have him : |z.im| ≤ 1 := (hgeometry i u hready hu).2 sign p z hzre hz
  have hzfloor : cutFloor ≤ z.re := by rw [hzre]; exact hub.trans hcut.le
  have hzpositive : 0 ≤ z.re := hcutFloor.trans hzfloor
  have hbiasFloorZ : biasFloor ≤ z.re := (le_max_right cFloor biasFloor).trans hzfloor
  have hbiasSmall := (hglobal z hbiasFloorZ).1
  have hbiasSectorZ := hbiasSector z hzpositive him
  have hbiasContinuous : ContinuousAt bias z :=
    (hbiasAnalytic z (by change -1 < z.re; linarith)).continuousAt
  obtain ⟨hterminalScale, hterminalLog, _, hterminalIdentity, hterminalLogLower, hnorm, _⟩ :=
    hterminal i ub (hcutFloor.trans hub) hanchor
      (fun v hv => hterminalReady (hcutReady v hv)) sign z hz
      (by rw [hzre]; exact hterminalReady hready)
  have htrace : (terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower z).re ≤
      (A.test i).geometry.error.value u +
        (2 + (A.test i).geometry.sideWeight * m) * terminalError.value u :=
    terminalCoupledBarrier_side_le G hroomStart (by simpa only [hzre] using hnorm)
  have hcoefficient : 2 + (A.test i).geometry.sideWeight * (m : ℝ) ≤ D :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((Q.side_weight_bound i).trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hcommon : (A.test i).geometry.error.value u +
      (2 + (A.test i).geometry.sideWeight * m) * terminalError.value u ≤
        A.geometry_error.value u + D * terminalError.value u :=
    add_le_add (A.geometry_error_bound i u (hzre ▸ (A.test i).cut_le_re_of_mem_room hz))
      (mul_le_mul_of_nonneg_right hcoefficient (terminalError.nonnegative u))
  have hmajorant : 4 * (A.geometry_error.value u + D * terminalError.value u + Real.exp (-u)) ≤
      (bias z).re := by
    have htargetU := (hglobal z hbiasFloorZ).2 him
    rw [hzre] at htargetU
    have hvalue : target.value u =
        K₀ * (A.geometry_error.value u + D * terminalError.value u +
          (m : ℝ) * scaleError.value u + Real.exp (-u)) := rfl
    rw [hvalue] at htargetU
    have hstep : A.geometry_error.value u + D * terminalError.value u + Real.exp (-u) ≤
        A.geometry_error.value u + D * terminalError.value u +
          (m : ℝ) * scaleError.value u + Real.exp (-u) := by
      linarith [mul_nonneg (Nat.cast_nonneg m) (scaleError.nonnegative u)]
    have hsmall : 0 ≤ A.geometry_error.value u + D * terminalError.value u + Real.exp (-u) :=
      add_nonneg (add_nonneg (A.geometry_error.nonnegative u)
        (mul_nonneg hD (terminalError.nonnegative u))) (Real.exp_pos _).le
    exact ((mul_le_mul_of_nonneg_right hfour_le hsmall).trans
      (mul_le_mul_of_nonneg_left hstep hK₀nonneg)).trans htargetU
  have hdecrease := terminalInwardBarrier_decrease G (W := (A.test i).geometry.sideWeight)
    hterminalIdentity hterminalLogLower
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper hbiasSmall hbiasSectorZ
  have hmargin : (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) := by
    have hnonnegative : 0 ≤ A.geometry_error.value u + D * terminalError.value u :=
      add_nonneg (A.geometry_error.nonnegative u) (mul_nonneg hD (terminalError.nonnegative u))
    linarith [Real.exp_pos (-u)]
  have hcontinuous := continuousAt_terminalInwardBarrier G
    (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower)
    hterminalScale hterminalLog
    hbiasContinuous hterminalLogLower hbiasSmall
  have hnegative : (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias z).re < 0 :=
    hmargin.trans_lt (neg_neg_of_pos (Real.exp_pos _))
  have hnegativeNear : ∀ᶠ w in 𝓝 z,
      (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower bias w).re < 0 :=
    (Complex.continuous_re.continuousAt.comp hcontinuous).tendsto.eventually (gt_mem_nhds hnegative)
  refine ⟨hcontinuous, hmargin, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnegativeNear,
    terminalInwardBarrier_germ_at_side Q i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower bias hu] with w hw heq
  rwa [← heq]

end Hilbert16.Separation
