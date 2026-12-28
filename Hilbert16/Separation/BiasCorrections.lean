import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.VanishingMajorant
/-!
An inward holomorphic bias of the corrected retained scale has a compatible
logarithm and one common vanishing approximation error on prescribed ready
cuts. Only the current scale and logarithm change; the later-rate sum cancels
in the barrier comparison. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- Uniform right decay admits a real vanishing bound on every sufficiently
late vertical fiber. No regularity of the real bound is required. -/
theorem exists_vertical_decay_modulus {h : ℂ → ℂ}
    (hlimit : Tendsto h (comap Complex.re atTop) (𝓝 0)) :
    ∃ (error : VanishingModulus) (U : ℝ),
      ∀ z : ℂ, U ≤ z.re → ‖h z‖ ≤ error.value z.re ∧ ‖h z‖ ≤ 1 := by
  classical
  have hnorm : Tendsto (fun z => ‖h z‖) (comap Complex.re atTop) (𝓝 0) := by
    simpa only [norm_zero] using hlimit.norm
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_comap.mp
    (hnorm.eventually (gt_mem_nhds zero_lt_one)))
  let values (u : ℝ) : Set ℝ := {x | ∃ z : ℂ, z.re = u ∧ ‖h z‖ = x}
  have hnonempty (u : ℝ) : (values u).Nonempty :=
    ⟨‖h (u : ℂ)‖, (u : ℂ), rfl, rfl⟩
  have hbounded {u : ℝ} (hu : U ≤ u) : BddAbove (values u) := by
    refine ⟨1, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    exact (hU u hu z hz).le
  let δ (u : ℝ) : ℝ := if U ≤ u then sSup (values u) else 0
  have hnonnegative (u : ℝ) : 0 ≤ δ u := by
    dsimp only [δ]
    split_ifs with hu
    · exact (norm_nonneg (h (u : ℂ))).trans
        (le_csSup (hbounded hu) ⟨(u : ℂ), rfl, rfl⟩)
    · exact le_rfl
  have hδlimit : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun u => ha.trans_le (hnonnegative u))
    · intro ε hε
      obtain ⟨V, hV⟩ := eventually_atTop.mp (eventually_comap.mp
        (hnorm.eventually (gt_mem_nhds (half_pos hε))))
      filter_upwards [eventually_ge_atTop (max U V)] with u hu
      have hUu := (le_max_left _ _).trans hu
      have hVu := (le_max_right _ _).trans hu
      have hsup : sSup (values u) ≤ ε / 2 := by
        apply csSup_le (hnonempty u)
        rintro x ⟨z, hz, rfl⟩
        exact (hV u hVu z hz).le
      dsimp only [δ]
      rw [ite_eq_left hUu]
      exact hsup.trans_lt (half_lt_self hε)
  refine ⟨⟨δ, hnonnegative, hδlimit⟩, U, ?_⟩
  intro z hz
  refine ⟨?_, (hU z.re hz z rfl).le⟩
  change ‖h z‖ ≤ δ z.re
  dsimp only [δ]
  rw [ite_eq_left hz]
  exact le_csSup (hbounded hz) ⟨z, rfl, rfl⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Subtract the inward bias only from the current corrected scale. -/
noncomputable def inwardBiasedCoupledRate (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (bias : ℂ → ℂ) (r : Fin m) : ℂ → ℂ :=
  if r = p then fun z => correctedFullCoupledRate G i ub r z - bias z
  else correctedFullCoupledRate G i ub r

/-- Lift the biased current scale, preserving every other corrected
logarithm, including the independently corrected preceding index. -/
noncomputable def inwardBiasedCoupledLogarithm (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (bias : ℂ → ℂ) (r : Fin m) : ℂ → ℂ :=
  if r = p then fun z => subtractiveLogLift (correctedCoupledLogarithm G i ub r z) (bias z)
  else correctedCoupledLogarithm G i ub r

/-- The full barrier of the biased actual scales and logarithm. -/
noncomputable def inwardBiasedCoupledBarrier (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (bias : ℂ → ℂ) (W K : ℝ) (z : ℂ) : ℂ :=
  inwardBiasedCoupledRate G i ub bias p z - (W : ℂ) *
    ∑ r ∈ Finset.univ.filter (p < ·), inwardBiasedCoupledRate G i ub bias r z -
      inwardBiasedCoupledRate G i ub bias p z /
        Complex.exp ((K : ℂ) * Complex.log (inwardBiasedCoupledLogarithm G i ub bias p z))

/-- The unchanged later-rate sum cancels exactly from the bias error. -/
theorem inwardBiasedCoupledBarrier_sub (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (bias : ℂ → ℂ) (W K : ℝ) (z : ℂ) :
    inwardBiasedCoupledBarrier G i ub bias W K z - correctedCoupledBarrier G i ub W K z =
      scalePowerBarrier (correctedFullCoupledRate G i ub p z - bias z)
          (subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z)) K -
        scalePowerBarrier (correctedFullCoupledRate G i ub p z)
          (correctedCoupledLogarithm G i ub p z) K := by
  have hsum : ∑ r ∈ Finset.univ.filter (p < ·), inwardBiasedCoupledRate G i ub bias r z =
      ∑ r ∈ Finset.univ.filter (p < ·), correctedFullCoupledRate G i ub r z := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [inwardBiasedCoupledRate, ite_eq_right (ne_of_gt (Finset.mem_filter.mp hr).2)]
  unfold inwardBiasedCoupledBarrier
  rw [hsum]
  simp only [inwardBiasedCoupledRate,
    inwardBiasedCoupledLogarithm, ite_true, correctedCoupledBarrier, scalePowerBarrier]
  ring

/-- One inward bias works for every member and every sufficiently late
ready cut in the member window. It dominates any prescribed vanishing strip error, preserves
analytic lifts with a common absolute approximation modulus, and decreases
the full barrier uniformly for powers from two to four. -/
theorem exists_inward_coupled_proxy_corrections_with_global_bias_bounds (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (target : VanishingModulus) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1 ∧
        (|z.im| ≤ 1 → target.value z.re ≤ (bias z).re)) ∧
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
        (∀ z ∈ U, ‖bias z‖ ≤ 1 ∧ target.value z.re ≤ (bias z).re ∧
          17 ≤ (correctedCoupledLogarithm G i ub p z).re ∧
          16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        ∀ z ∈ U, ∀ W K : ℝ, 2 ≤ K → K ≤ 4 →
          ‖inwardBiasedCoupledBarrier G i ub bias W K z -
              correctedCoupledBarrier G i ub W K z + bias z‖ ≤ ‖bias z‖ / 8 ∧
          (inwardBiasedCoupledBarrier G i ub bias W K z).re ≤
            (correctedCoupledBarrier G i ub W K z).re - (3 / 4 : ℝ) * (bias z).re := by
  classical
  obtain ⟨base, _, oldError, oldFloor, _, hOldFloor, hQ, hcorrection⟩ :=
    exists_coupled_proxy_corrections_on_ready_cuts G Q
  obtain ⟨bias, Umajorant, _, hbiasAnalytic, hbiasLimit, _, hbiasSector, hmajorant⟩ :=
    exists_holomorphic_vanishing_strip_sector_majorant target
  obtain ⟨biasError, Ubias, hbiasBound⟩ := exists_vertical_decay_modulus hbiasLimit
  obtain ⟨Uerror, herrorSmall⟩ := eventually_atTop.mp
    (oldError.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨geometryFar, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height base zero_lt_one
  let far := enlargeCoupledFarThreshold geometryFar 19
  let cutFloor := max oldFloor (max Umajorant (max Ubias Uerror))
  let error : VanishingModulus :=
    ⟨fun u => oldError.value u + 2 * biasError.value u,
      fun u => add_nonneg (oldError.nonnegative u)
        (mul_nonneg (by norm_num) (biasError.nonnegative u)), by
      simpa only [mul_zero, add_zero] using
        oldError.tends_zero.add (biasError.tends_zero.const_mul 2)⟩
  have herrorOld (u : ℝ) : oldError.value u ≤ error.value u := by
    change oldError.value u ≤ oldError.value u + 2 * biasError.value u
    linarith [biasError.nonnegative u]
  have hglobal (z : ℂ) (hz : cutFloor ≤ z.re) : ‖bias z‖ ≤ 1 ∧
      (|z.im| ≤ 1 → target.value z.re ≤ (bias z).re) := by
    refine ⟨(hbiasBound z ((le_max_left Ubias Uerror).trans
      ((le_max_right Umajorant _).trans ((le_max_right oldFloor _).trans hz)))).2, ?_⟩
    exact hmajorant z ((le_max_left Umajorant _).trans ((le_max_right oldFloor _).trans hz))
  refine ⟨far, error, bias, cutFloor, hOldFloor.trans (le_max_left _ _),
    fun i u h => hQ i u (hbase i u (raiseComparisonThreshold_ready_base h)),
    hbiasAnalytic, hbiasLimit, hbiasSector, hglobal, ?_⟩
  intro i ub hub hanchor hcutReady
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, _⟩ :=
    hcorrection i ub ((le_max_left _ _).trans hub) hanchor
      (fun u hu => hbase i u (raiseComparisonThreshold_ready_base (hcutReady u hu)))
  have hU : IsOpen U := (rootClipped_fullCoupledDomain_isOpen Q i).inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hfloor {z : ℂ} (hz : z ∈ U) : cutFloor ≤ z.re := hub.trans hz.2.le
  have hpositive {z : ℂ} (hz : z ∈ U) : 0 ≤ z.re :=
    (hOldFloor.trans (le_max_left _ _)).trans (hfloor hz)
  have hbound {z : ℂ} (hz : z ∈ U) :
      ‖bias z‖ ≤ biasError.value z.re ∧ ‖bias z‖ ≤ 1 :=
    hbiasBound z ((le_max_left Ubias Uerror).trans
      ((le_max_right Umajorant _).trans ((le_max_right oldFloor _).trans (hfloor hz))))
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hcutReady z.re hz.2.le
  have hangular {z : ℂ} (hz : z ∈ U) :
      (A.test i).geometry.error.value z.re ≤ 1 ∧ |z.im| ≤ 1 := by
    obtain ⟨sign, hsign⟩ := hz.1
    have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign
    obtain ⟨herr, hheight⟩ := hgeometry i z.re
      (raiseComparisonThreshold_ready_base (hready hz))
      ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain horiginal)
    obtain ⟨j, _, hband, _⟩ := horiginal
    exact ⟨herr, hheight sign j z rfl hband⟩
  have hlogLower {z : ℂ} (hz : z ∈ U) : 17 ≤ (correctedCoupledLogarithm G i ub p z).re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have href := raiseComparisonThreshold_level (hready hz) he
    rw [hexpr] at href
    change 19 ≤ (A.test i).path.referenceLog p z.re at href
    have hraw := fullRawLog_re_lower G le_rfl hz.1
    have hsmall : oldError.value z.re ≤ 1 :=
      (herrorSmall z.re ((le_max_right Ubias Uerror).trans
        ((le_max_right Umajorant _).trans ((le_max_right oldFloor _).trans (hfloor hz))))).le
    have hdiff := (Complex.abs_re_le_norm _).trans ((hlogError p z (Or.inl le_rfl) hz).trans hsmall)
    simp only [Complex.sub_re] at hdiff
    have hlow := (abs_le.mp hdiff).1
    linarith [(hangular hz).1]
  have hsmall {z : ℂ} (hz : z ∈ U) :
      ‖bias z‖ / Real.exp (correctedCoupledLogarithm G i ub p z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [(hbound hz).2, Real.add_one_le_exp (correctedCoupledLogarithm G i ub p z).re,
      hlogLower hz]
  have hbiasOn : AnalyticOnNhd ℂ bias U := hbiasAnalytic.mono
    (fun z hz => by change -1 < z.re; linarith [hpositive hz])
  have hnewScale : AnalyticOnNhd ℂ (fun z => correctedFullCoupledRate G i ub p z - bias z) U :=
    (hscale p le_rfl).sub hbiasOn
  have hquotient {z : ℂ} (hz : z ∈ U) :
      (correctedFullCoupledRate G i ub p z - bias z) /
          Complex.exp (correctedCoupledLogarithm G i ub p z) =
        1 - bias z / Complex.exp (correctedCoupledLogarithm G i ub p z) := by
    rw [← hidentity p z le_rfl hz, sub_div, div_self (Complex.exp_ne_zero _)]
  have hrelative {z : ℂ} (hz : z ∈ U) :
      ‖(correctedFullCoupledRate G i ub p z - bias z) /
          Complex.exp (correctedCoupledLogarithm G i ub p z) - 1‖ ≤ (1 : ℝ) / 2 := by
    rw [hquotient hz]
    have heq : (1 : ℂ) - bias z / Complex.exp (correctedCoupledLogarithm G i ub p z) - 1 =
        -(bias z / Complex.exp (correctedCoupledLogarithm G i ub p z)) := by ring
    rw [heq, norm_neg, norm_div, Complex.norm_exp]
    exact hsmall hz
  have hliftEq : Set.EqOn
      (fun z => subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z))
      (perturbedLogarithm (correctedCoupledLogarithm G i ub p)
        (fun z => correctedFullCoupledRate G i ub p z - bias z)) U := by
    intro z hz
    simp only [subtractiveLogLift, perturbedLogarithm, hquotient hz]
  obtain ⟨_, hnewLog, _, _⟩ := perturbedLogarithm_properties hU
    (hlog p (Or.inl le_rfl)).continuousOn hnewScale.differentiableOn
    (fun z hz => hrelative hz)
  have hsubLog : AnalyticOnNhd ℂ
      (fun z => subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z)) U :=
    (hnewLog.differentiableOn.congr hliftEq).analyticOnNhd hU
  have hliftBound {z : ℂ} (hz : z ∈ U) :
      ‖subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
        correctedCoupledLogarithm G i ub p z‖ ≤ 2 * biasError.value z.re := by
    apply (subtractiveLogLift_properties (hsmall hz)).2.trans
    calc
      _ ≤ 2 * ‖bias z‖ := div_le_self (by positivity)
        (by linarith [Real.add_one_le_exp (correctedCoupledLogarithm G i ub p z).re, hlogLower hz])
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound hz).1 (by norm_num)
  refine ⟨fun z hz => hready hz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r = p
    · subst r
      simpa only [inwardBiasedCoupledRate, ite_true] using hnewScale
    · simpa only [inwardBiasedCoupledRate, ite_eq_right h] using hscale r hr
  · intro r hr
    by_cases h : r = p
    · subst r
      simpa only [inwardBiasedCoupledLogarithm, ite_true] using hsubLog
    · simpa only [inwardBiasedCoupledLogarithm, ite_eq_right h] using hlog r hr
  · intro r z hr hz
    by_cases h : r = p
    · subst r
      simp only [inwardBiasedCoupledLogarithm, inwardBiasedCoupledRate, ite_true]
      rw [(subtractiveLogLift_properties (hsmall hz)).1, hidentity p z le_rfl hz]
    · simpa only [inwardBiasedCoupledLogarithm, inwardBiasedCoupledRate, ite_eq_right h] using
        hidentity r z hr hz
  · intro r z hr hz
    by_cases h : r = p
    · subst r
      simp only [inwardBiasedCoupledRate, ite_true]
      have heq : correctedFullCoupledRate G i ub p z - bias z - fullCoupledRate G i p z =
          (correctedFullCoupledRate G i ub p z - fullCoupledRate G i p z) - bias z := by ring
      rw [heq]
      apply (norm_sub_le _ _).trans
      have ha := hscaleError p z le_rfl hz
      have hb := (hbound hz).1
      change _ ≤ oldError.value z.re + 2 * biasError.value z.re
      linarith [biasError.nonnegative z.re]
    · simpa only [inwardBiasedCoupledRate, ite_eq_right h] using
        (hscaleError r z hr hz).trans (herrorOld z.re)
  · intro r z hr hz
    by_cases h : r = p
    · subst r
      simp only [inwardBiasedCoupledLogarithm, ite_true]
      have heq : subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
          fullRawLog G i p z =
          (subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
            correctedCoupledLogarithm G i ub p z) +
          (correctedCoupledLogarithm G i ub p z - fullRawLog G i p z) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans ((add_le_add (hliftBound hz)
        (hlogError p z (Or.inl le_rfl) hz)).trans_eq (by dsimp only [error]; ring))
    · simpa only [inwardBiasedCoupledLogarithm, ite_eq_right h] using
        (hlogError r z hr hz).trans (herrorOld z.re)
  · intro z hz
    refine ⟨(hbound hz).2, hmajorant z ?_ (hangular hz).2, hlogLower hz, ?_⟩
    · exact (le_max_left Umajorant _).trans ((le_max_right oldFloor _).trans (hfloor hz))
    · have hsmallLift := (subtractiveLogLift_properties (hsmall hz)).2
      have hone : ‖subtractiveLogLift (correctedCoupledLogarithm G i ub p z) (bias z) -
          correctedCoupledLogarithm G i ub p z‖ ≤ 1 := by
        apply hsmallLift.trans
        rw [div_le_one (Real.exp_pos _)]
        linarith [(hbound hz).2, Real.add_one_le_exp (correctedCoupledLogarithm G i ub p z).re,
          hlogLower hz]
      have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hone)).1
      simp only [Complex.sub_re] at hreal
      simp only [inwardBiasedCoupledLogarithm, ite_true]
      linarith [hlogLower hz]
  · intro z hz W K hK hKupper
    obtain ⟨_, _, hnorm, hreal⟩ := scalePowerBarrier_subtractive_decrease
      (hlogLower hz) hK hKupper (hbound hz).2
      (hbiasSector z (hpositive hz) (hangular hz).2)
    rw [hidentity p z le_rfl hz] at hnorm hreal
    have heq := inwardBiasedCoupledBarrier_sub G i ub bias W K z
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hnorm
    · have hRe := congrArg Complex.re heq
      simp only [Complex.sub_re] at hRe
      linarith

/-- Compatible inward corrections on prescribed ready cuts in the member
window, with their common approximation error and pointwise full-barrier decrease. -/
theorem exists_inward_coupled_proxy_corrections_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (target : VanishingModulus) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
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
        (∀ z ∈ U, ‖bias z‖ ≤ 1 ∧ target.value z.re ≤ (bias z).re ∧
          17 ≤ (correctedCoupledLogarithm G i ub p z).re ∧
          16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        ∀ z ∈ U, ∀ W K : ℝ, 2 ≤ K → K ≤ 4 →
          ‖inwardBiasedCoupledBarrier G i ub bias W K z -
              correctedCoupledBarrier G i ub W K z + bias z‖ ≤ ‖bias z‖ / 8 ∧
          (inwardBiasedCoupledBarrier G i ub bias W K z).re ≤
            (correctedCoupledBarrier G i ub W K z).re - (3 / 4 : ℝ) * (bias z).re := by
  obtain ⟨far, error, bias, cutFloor, hfloor, hQ, hanalytic, hlimit, hsector, _, hcuts⟩ :=
    exists_inward_coupled_proxy_corrections_with_global_bias_bounds G Q target
  exact ⟨far, error, bias, cutFloor, hfloor, hQ, hanalytic, hlimit, hsector, hcuts⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_vertical_decay_modulus
#print axioms Hilbert16.Separation.inwardBiasedCoupledBarrier_sub
#print axioms Hilbert16.Separation.exists_inward_coupled_proxy_corrections_on_ready_cuts

#print axioms Hilbert16.Separation.exists_inward_coupled_proxy_corrections_with_global_bias_bounds
