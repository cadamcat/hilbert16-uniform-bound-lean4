import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.TerminalOpenDomain
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerBackgroundClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalJoinClock
import Hilbert16.Separation.BackgroundSensitivity
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.ExponentialInterpolation
import Hilbert16.Separation.InnerCollarDefects
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.Pending.InnerApproximations
import Hilbert16.Separation.Pending.InnerCorrections
import Hilbert16.Separation.Pending.InnerCoverage
import Hilbert16.Separation.Pending.InnerFullGlue
import Hilbert16.Separation.Pending.InnerLateralGlue
import Hilbert16.Separation.Pending.InnerProxiesExist
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.UniformDecay
/-! # The inner holomorphic proxies at a bounded clock

The glued scales and logarithms have exponentially small defects before
the holomorphic correction. The correction and comparison gates use
absolute positions and numerical comparisons of reference scales.
The proxies have zero additional working-anchor offset and retain the
clock allowance of their input.
Source: `03-separation.tex:321–433,435–500`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

open private innerLateralGlue_cases mem_rootClipped_level
  from Hilbert16.Separation.Pending.InnerApproximations

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- The direct defect of the glued scale and logarithm at every inner level. -/
theorem exists_inner_defect_decay_clockWithin (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) {v : ℝ} (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (l q : Fin m) (hq : q ≤ p) z, q ≤ l →
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (innerFullScale G i l q hq) z‖ ≤ K * Real.exp (-z.re) ∧
        ‖pathDefect (innerFullLog G i l q hq) z‖ ≤ K * Real.exp (-z.re) := by
  choose band Kb hKb bandClock hbandBase hband using fun q : Fin m =>
    exists_inward_band_defect_decay_threshold_at_clockWithin G I q clock
  choose comparison D hD comparisonClock _ hcomparison using fun q : Fin m =>
    exists_adjacent_band_join_estimate_at_clockWithin G I q clock
  choose damping dampingClock hdampingBase hdamping using fun q : Fin m =>
    exists_join_damping_threshold_at_clockWithin G I q
      (combineCoupledFarThreshold (band q) (comparison q)) (hD q).le clock
      (clockValuesAtMost_combine (bandClock q) (comparisonClock q))
  let far := combineCoupledFarThresholds (damping p) damping
  let total : Fin m → ℝ := fun q => 2 * Kb q + 4 * G.bounds.constant
  have htotal (q : Fin m) : Kb q < total q := by
    dsimp only [total]
    linarith [hKb q, G.bounds.constant_positive]
  let K := ∑ q, total q
  have hle (q : Fin m) : total q ≤ K :=
    Finset.single_le_sum (fun a _ => ((hKb a).trans (htotal a)).le) (Finset.mem_univ q)
  refine ⟨far, K, (hKb p).trans ((htotal p).trans_le (hle p)), clockValuesAtMost_combineLevels (dampingClock p) dampingClock, ?_, ?_⟩
  · intro i u h
    exact hbandBase p i u (combineCoupledFarThreshold_ready
      (hdampingBase p i u (combineCoupledFarThresholds_ready h).1)).1
  intro i l q hq z hql hz hw hready
  obtain ⟨sign, hzs⟩ := hz
  have hdampReady := (combineCoupledFarThresholds_ready hready).2 q
  obtain ⟨hbandReady, hcomparisonReady⟩ :=
    combineCoupledFarThreshold_ready (hdampingBase q i z.re hdampReady)
  have hIready := hbandBase q i z.re hbandReady
  have hopen : IsOpen (coupledDomain (rootClippedGeometry (A.test i).geometry) sign q) :=
    rootClipped_coupledDomain_isOpen (A.test i).geometry C.firstBand_zero sign q
      (isOpen_coupledDomain (A.test i).geometry sign q)
  have hd : z ∈ coupledDomain (A.test i).geometry sign q :=
    (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hzs
  obtain ⟨hscaleEq, hlogEq, -⟩ := innerFullGlue_local G i q hq l
  let vs : Fin m → ℂ → ℂ := fun j => ((A.test i).geometry.determination sign j).scale l
  let vl : Fin m → ℂ → ℂ := fun j => ((A.test i).geometry.determination sign j).logarithm l
  have hscaleGerm : innerFullScale G i l q hq =ᶠ[𝓝 z] innerLateralGlue G i sign q hq vs :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hzs) (hscaleEq sign)
  have hlogGerm : innerFullLog G i l q hq =ᶠ[𝓝 z] innerLateralGlue G i sign q hq vl :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hzs) (hlogEq sign)
  rw [pathDefect_congr hscaleGerm, pathDefect_congr hlogGerm]
  have hql' : q.val ≤ l.val + 1 := by change q.val ≤ l.val at hql; omega
  have hmono : total q * Real.exp (-z.re) ≤ K * Real.exp (-z.re) :=
    mul_le_mul_of_nonneg_right (hle q) (Real.exp_pos _).le
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hzj⟩ | ⟨j, hj, hzj⟩
  · have hside := (coupledClosedInterior_below_own_side (A.test i).geometry hjq hzj hd).le
    obtain ⟨hlogBound, hscaleBound⟩ :=
      hband q i sign j l l z hzj.1 hside hjq hql' le_rfl hw hbandReady
    have hKbK : Kb q * Real.exp (-z.re) ≤ K * Real.exp (-z.re) :=
      (mul_le_mul_of_nonneg_right (htotal q).le (Real.exp_pos _).le).trans hmono
    rw [pathDefect_congr ((innerLateralGlue_local G i sign q hq vs).1 j hjq z hzj),
      pathDefect_congr ((innerLateralGlue_local G i sign q hq vl).1 j hjq z hzj)]
    exact ⟨(hscaleBound hql).trans hKbK, hlogBound.trans hKbK⟩
  · have hjp : j < p := lt_of_lt_of_le hj hq
    have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    obtain ⟨hnextBand, hownSide, hnextSide⟩ := collar_inward_next (A.test i).geometry hjnext hzj
    have hnextq : next ≤ q := by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj
    obtain ⟨hlogA, hscaleA⟩ :=
      hband q i sign j l l z hzj.1 hownSide.le hj.le hql' le_rfl hw hbandReady
    obtain ⟨hlogB, hscaleB⟩ :=
      hband q i sign next l l z hnextBand hnextSide.le hnextq hql' le_rfl hw hbandReady
    obtain ⟨hgapLog, hgapScale⟩ := hcomparison q i sign j hj l z hzj hql' hcomparisonReady
    have hcutoff := join_cutoff_defect_le_inputs I hjp hzj hIready
    have hdamp := hdamping q i j z.re hj.le hdampReady
      ((A.test i).geometry.commonStart_lt_of_mem_room hzj.1)
    have hproduct {x y : ℂ}
        (hxy : ‖x - y‖ ≤ G.bounds.constant * Real.exp (D q * (A.test i).path.referenceLog q z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) :
        ‖y - x‖ * ‖pathDefect ((G.packet i sign).joinRule j hjp).value z‖ ≤
          4 * G.bounds.constant * Real.exp (-z.re) := by
      calc
        _ = ‖x - y‖ * ‖pathDefect ((G.packet i sign).joinRule j hjp).value z‖ := by
          rw [norm_sub_rev]
        _ ≤ (G.bounds.constant * Real.exp (D q * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) *
            (2 * Real.exp (I.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re)) :=
          mul_le_mul hxy hcutoff (norm_nonneg _)
            (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le)
        _ = (2 * G.bounds.constant) * Real.exp (D q * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
                I.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) := by
          rw [Real.exp_add]
          ring
        _ ≤ (2 * G.bounds.constant) * (2 * Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left hdamp (mul_nonneg (by norm_num) G.bounds.constant_positive.le)
        _ = _ := by ring
    have hχ : DifferentiableAt ℝ ((G.packet i sign).joinRule j hjp).value z :=
      (I.join_cutoff_smooth i sign j hjp z hzj).differentiableAt (by norm_num)
    obtain ⟨hχ0, hχ1⟩ := join_cutoff_norms G hjp hzj
    have hla := band_logarithm_differentiableAt (A.test i).geometry hzj.1 l
    have hlb := band_logarithm_differentiableAt (A.test i).geometry hnextBand l
    have hfinal : 2 * (Kb q * Real.exp (-z.re)) + 4 * G.bounds.constant * Real.exp (-z.re) =
        total q * Real.exp (-z.re) := by
      dsimp only [total]
      ring
    rw [pathDefect_congr ((innerLateralGlue_local G i sign q hq vs).2.1 j hj z hzj),
      pathDefect_congr ((innerLateralGlue_local G i sign q hq vl).2.1 j hj z hzj)]
    exact ⟨((norm_pathDefect_interpolation_le hχ hla.cexp hlb.cexp hχ0 hχ1 (hscaleA hql)
        (hscaleB hql) (hproduct (hgapScale hql))).trans_eq hfinal).trans hmono,
      ((norm_pathDefect_interpolation_le hχ hla hlb hχ0 hχ1 hlogA hlogB
        (hproduct hgapLog)).trans_eq hfinal).trans hmono⟩

/-- An exponential bound for the ratio of the glued scale to the exponential of its logarithm. -/
theorem exists_inner_ratio_decay_clockWithin (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) {v : ℝ} (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (q : Fin m) (hq : q ≤ p) z,
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
          K * Real.exp (-z.re) := by
  choose gap Kg hKg gapClock hgapBase hgap using fun q : Fin m =>
    exists_adjacent_logarithm_decay_at_clockWithin G I q clock
  let K := ∑ q, 2 * Kg q
  have hle (q : Fin m) : 2 * Kg q ≤ K :=
    Finset.single_le_sum (fun a _ => (mul_pos two_pos (hKg a)).le) (Finset.mem_univ q)
  refine ⟨combineCoupledFarThresholds (gap p) gap, K, (mul_pos two_pos (hKg p)).trans_le (hle p), clockValuesAtMost_combineLevels (gapClock p) gapClock,
    fun i u h => hgapBase p i u (combineCoupledFarThresholds_ready h).1, ?_⟩
  rintro i q hq z ⟨sign, hz⟩ hready
  have hgapReady := (combineCoupledFarThresholds_ready hready).2 q
  have hd := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hz
  obtain ⟨hscaleEq, hlogEq, -⟩ := innerFullGlue_local G i q hq q
  rw [hscaleEq sign hz, hlogEq sign hz]
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale q)).1 j hjq z
          hpiece).eq_of_nhds,
      ((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm q)).1 j hjq z
          hpiece).eq_of_nhds]
    beta_reduce
    rw [BandDetermination.scale, div_self (Complex.exp_ne_zero _), sub_self, norm_zero]
    exact mul_nonneg ((mul_pos two_pos (hKg p)).le.trans (hle p)) (Real.exp_pos _).le
  · obtain ⟨hbound, hsmall⟩ := hgap q i sign j hj q z hcollar (by omega) hgapReady
    have hsmall' : ‖((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm q z -
        ((A.test i).geometry.determination sign j).logarithm q z‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hsmall
    obtain ⟨θ, hθ, heq⟩ :=
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).real_range z hcollar
    rw [((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale q)).2.1 j hj z
          hcollar).eq_of_nhds,
      ((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm q)).2.1 j hj z
          hcollar).eq_of_nhds]
    beta_reduce
    rw [← heq]
    apply (norm_exp_interpolation_ratio_sub_one_le
      (((A.test i).geometry.determination sign j).logarithm q z)
      (((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm q z)
      hθ hsmall').trans
    rw [norm_sub_rev]
    exact ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (hle q) (Real.exp_pos _).le)

/-- Actual adjacent scales and logarithms differ by a common exponentially small amount. -/
theorem exists_inner_join_difference_clockWithin (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {v : ℝ} (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → j ≤ r →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale r z‖ ≤
            K * Real.exp (-z.re) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  have hβ : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  obtain ⟨base, baseClock, hbase, herror⟩ := exists_coupled_threshold_error_and_height_clockWithin I.far clock zero_lt_one
  let Q := CoupledQuantitativeControl.ofInputs I
    (fun positive => Classical.choice (exists_coupled_inner_proxies G I positive))
  obtain ⟨join, joinClock, _, hjoin⟩ := exists_joinCost_reference_threshold_clockWithin G Q clock hβ
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * (D + 1))
    (2 + G.bounds.constant) 0 zero_lt_one zero_lt_one
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) 1
  have hlevel : 0 ≤ level := zero_le_one.trans (le_max_right _ _)
  let far := enlargeCoupledFarThresholdClockFree combined level
  have hCb := G.bounds.constant_positive
  refine ⟨far, 2 * G.bounds.constant, by positivity, (clockValuesAtMost_combine baseClock joinClock).enlargeClockFree _, fun i u h =>
    hbase i u (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i sign j hj r z hz hjr hready
  have hcombined := raiseComparisonThreshold_ready_base hready
  obtain ⟨hbaseReady, hjoinReady⟩ := combineCoupledFarThreshold_ready hcombined
  have hpacket := far.packet_ready i z.re hready
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  let P := (A.test i).path
  let next : Fin m := ⟨j.val + 1, hj⟩
  let f := P.referenceLog j z.re
  let J := P.joinCost j z.re
  let V := (G.bounds.joinPrecision / 4) * J
  let B := G.bounds.constant * Real.exp (-G.bounds.joinPrecision * J)
  have hB : 0 ≤ B := mul_nonneg hCb.le (Real.exp_pos _).le
  -- the second adjacent room
  have hnextpos : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnextpos
    simpa only [hprev] using hz
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤ B := by
    have h := G.bounds.background_join i sign j hj l z hz hpacket
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  have horder := referenceLog_antitone_of_clockFree_enlargement combined hlevel hready
  have herr := (herror i z.re hbaseReady hstart).1
  obtain ⟨hlog, hscale⟩ := hmultiplier P (A.test i).geometry sign sign j next next r r z B
    hz.1 hz' (by change j.val ≤ j.val + 1; omega) le_rfl
    (by change j.val + 1 ≤ r.val + 1; have := hjr; change j.val ≤ r.val at this; omega)
    le_rfl horder herr hB hbackground
  -- the size of the reference logarithm and of the join cost
  have hfnext : P.referenceLog next z.re ≤ f := horder (show j ≤ next by
    change j.val ≤ j.val + 1; omega)
  have hclock : Real.exp z.re ≤ f := exp_le_referenceLog_of_clockFree_enlargement combined hlevel hready
    ((A.test i).geometry.path_start.trans_lt hstart) j
  have hf0 : 0 ≤ f := (Real.exp_pos z.re).le.trans hclock
  have hfT : 2 * T ≤ f := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hupper : Real.exp (f / 2) ≤ V := hjoin i j z.re hjoinReady hstart
  have hpoly : (D + 1) * f + (2 + G.bounds.constant) ≤ Real.exp (f / 2) := by
    have h := hT (f / 2) (by linarith)
    norm_num at h
    linarith
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j z.re (far.room_ready i z.re hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hβ.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-z.re) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp z.re ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one
      (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  have hβJ : G.bounds.joinPrecision * J = 4 * V := by dsimp only [V]; ring
  -- the common exponential bound
  have hmain : Real.exp (D * P.referenceLog next z.re) * B ≤ G.bounds.constant * Real.exp (-V) := by
    have hexp : D * P.referenceLog next z.re + -G.bounds.joinPrecision * J ≤ -V := by
      have := mul_le_mul_of_nonneg_left hfnext hD.le
      nlinarith
    calc
      _ = G.bounds.constant * Real.exp (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J) := by
        dsimp only [B]; rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCb.le
  have hK : G.bounds.constant * Real.exp (-V) ≤ 2 * G.bounds.constant * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) := mul_le_mul_of_nonneg_left hspare hCb.le
      _ = _ := by ring
  refine ⟨hlog.trans (hmain.trans hK), ?_⟩
  by_cases hnr : next ≤ r
  · exact (hscale hnr).trans (hmain.trans hK)
  · -- the scale of index `r = j` across the join `j`
    have hrj : r = j := by
      apply Fin.ext
      have h1 := hjr; have h2 := hnr
      change j.val ≤ r.val at h1
      change ¬ (j.val + 1 ≤ r.val) at h2
      omega
    subst hrj
    set a := ((A.test i).geometry.determination sign r).logarithm r z
    set c := ((A.test i).geometry.determination sign next).logarithm r z
    have hδ : ‖a - c‖ ≤ G.bounds.constant * Real.exp (-V) := hlog.trans hmain
    have hδ1 : ‖a - c‖ ≤ 1 := by
      refine hδ.trans ?_
      have hDf : 0 ≤ (D + 1) * f := mul_nonneg (by linarith) hf0
      have hVC : G.bounds.constant ≤ V := by linarith
      calc
        G.bounds.constant * Real.exp (-V) ≤ G.bounds.constant * Real.exp (-G.bounds.constant) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCb.le
        _ ≤ 1 := by
          have := Real.add_one_le_exp G.bounds.constant
          rw [Real.exp_neg]
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith
    have hare : a.re ≤ f + 1 := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign r r z le_rfl hz.1)).2
      change a.re - f ≤ _ at h
      linarith
    have hcre : c.re ≤ f + 2 := by
      have h1 : (c - a).re ≤ ‖c - a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, norm_sub_rev] at h1
      linarith
    have hexp := norm_exp_sub_exp_le_of_re_le (hare.trans (by linarith)) hcre
    change ‖Complex.exp a - Complex.exp c‖ ≤ _
    calc
      ‖Complex.exp a - Complex.exp c‖ ≤ Real.exp (f + 2) * ‖a - c‖ := hexp
      _ ≤ Real.exp (f + 2) * (Real.exp (D * P.referenceLog next z.re) * B) :=
        mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      _ ≤ G.bounds.constant * Real.exp (-V) := by
        have hexp2 : f + 2 + (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J) ≤ -V := by
          have := mul_le_mul_of_nonneg_left hfnext hD.le
          nlinarith
        calc
          _ = G.bounds.constant * (Real.exp (f + 2) *
              (Real.exp (D * P.referenceLog next z.re) * Real.exp (-G.bounds.joinPrecision * J))) := by
            dsimp only [B]; ring
          _ = G.bounds.constant *
              Real.exp (f + 2 + (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J)) := by
            rw [Real.exp_add (f + 2), Real.exp_add (D * P.referenceLog next z.re)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2) hCb.le
      _ ≤ _ := hK

/-- The glued functions approximate their lateral determinations. -/
theorem exists_inner_glue_approximation_clockWithin (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) {v : ℝ} (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus), ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      (∀ i (q l : Fin m) (hl : l ≤ p) sign (j : Fin m) z, q < p → q ≤ l →
        l.val ≤ q.val + 1 → j.val ≤ q.val + 1 →
        z ∈ innerProxyDomain (A.test i).geometry q →
        0 ≤ signedHeight sign z →
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re →
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
          ((A.test i).geometry.room sign j).collarWidth z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullScale G i l l hl z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
          error.value z.re) ∧
      (∀ i (q : Fin m) (hq : q ≤ p) sign (j : Fin m) z, q < p → j ≤ q →
        z ∈ innerProxyDomain (A.test i).geometry q →
        0 ≤ signedHeight sign z →
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re →
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
          ((A.test i).geometry.room sign j).collarWidth z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullLog G i q q hq z - ((A.test i).geometry.determination sign j).logarithm q z‖ ≤
          error.value z.re) := by
  obtain ⟨far, K, hK, farClock, hbase, hdiff⟩ := exists_inner_join_difference_clockWithin G I clock
  let error : VanishingModulus :=
    { value := fun u => K * Real.exp (-u)
      nonnegative := fun u => mul_nonneg hK.le (Real.exp_pos _).le
      tends_zero := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K }
  refine ⟨far, error, farClock, hbase, ?_, ?_⟩
  · intro i q l hl sign j z hqp hql hlq hjq hzq hh0 hhq hz htop hready
    have hstart : (A.test i).geometry.commonStart < z.re := hzq.1
    have hjL : j.val ≤ l.val + 1 := by
      have := hql; change q.val ≤ l.val at this; omega
    have hLtop : j.val = l.val + 1 → signedHeight sign z <
        ((A.test i).geometry.room sign l).good z.re +
          ((A.test i).geometry.room sign l).collarWidth z.re := by
      intro hjv
      have hlq' : l = q := by
        apply Fin.ext
        have := hql; change q.val ≤ l.val at this; omega
      rw [hlq']; exact hhq
    have hmem := mem_rootClipped_level (A.test i).geometry sign l j z hstart hz hh0 htop hjL hLtop
    rw [(innerFullGlue_local G i l hl l).1 sign hmem]
    rcases innerLateralGlue_cases G i sign l hl
        (fun k => ((A.test i).geometry.determination sign k).scale l) j z hstart hz htop hjL hLtop
      with h1 | ⟨hjl, hj1, χ, hχ, hcol, h2⟩ | ⟨hj0, χ, hχ, hcol, h3⟩
    · rw [h1, sub_self, norm_zero]; exact error.nonnegative _
    · rw [h2, add_sub_cancel_left, norm_mul]
      have hd := (hdiff i sign j hj1 l z hcol hjl.le hready).2
      rw [norm_sub_rev] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
    · rw [h3, add_sub_cancel_left, norm_mul]
      let jm : Fin m := ⟨j.val - 1, by omega⟩
      have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
      have hjml : jm ≤ l := by
        change j.val - 1 ≤ l.val; have := hql; change q.val ≤ l.val at this; omega
      have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j :=
        Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hd := (hdiff i sign jm hjm1 l z hcol hjml hready).2
      rw [hidx] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
  · intro i q hq sign j z hqp hjq hzq hh0 hhq hz htop hready
    have hstart : (A.test i).geometry.commonStart < z.re := hzq.1
    have hjL : j.val ≤ q.val + 1 := by have := hjq; change j.val ≤ q.val at this; omega
    have hLtop : j.val = q.val + 1 → signedHeight sign z <
        ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re := by
      intro hjv; have := hjq; change j.val ≤ q.val at this; omega
    have hmem := mem_rootClipped_level (A.test i).geometry sign q j z hstart hz hh0 htop hjL hLtop
    rw [(innerFullGlue_local G i q hq q).2.1 sign hmem]
    rcases innerLateralGlue_cases G i sign q hq
        (fun k => ((A.test i).geometry.determination sign k).logarithm q) j z hstart hz htop
        hjL hLtop
      with h1 | ⟨hjl, hj1, χ, hχ, hcol, h2⟩ | ⟨hj0, χ, hχ, hcol, h3⟩
    · rw [h1, sub_self, norm_zero]; exact error.nonnegative _
    · rw [h2, add_sub_cancel_left, norm_mul]
      have hd := (hdiff i sign j hj1 q z hcol hjl.le hready).1
      rw [norm_sub_rev] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
    · rw [h3, add_sub_cancel_left, norm_mul]
      let jm : Fin m := ⟨j.val - 1, by omega⟩
      have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
      have hjmq : jm ≤ q := by
        change j.val - 1 ≤ q.val; have := hjq; change j.val ≤ q.val at this; omega
      have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j :=
        Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hd := (hdiff i sign jm hjm1 q z hcol hjmq hready).1
      rw [hidx] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _

/-- The holomorphic correction and logarithm preserve the clock allowance. -/
theorem exists_inner_corrections_clockWithin (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) {v : ℝ} (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (scaleError logError : VanishingModulus) (cutFloor : ℝ), ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ (q : Fin m) (hq : q ≤ p),
          (∀ l, q ≤ l →
            AnalyticOnNhd ℂ (innerProxyScale G i l q hq ub)
              (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
                {z : ℂ | ub < z.re}) ∧
            ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q,
              far.threshold.Ready (A.test i).path z.re →
              ‖innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z‖ ≤
                scaleError.value z.re) ∧
          AnalyticOnNhd ℂ (innerProxyLog G i q hq ub)
            (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
              {z : ℂ | ub < z.re}) ∧
          (∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩
              {z : ℂ | ub < z.re},
            Complex.exp (innerProxyLog G i q hq ub z) = innerProxyScale G i q q hq ub z) ∧
          ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q,
            far.threshold.Ready (A.test i).path z.re →
            ‖innerProxyLog G i q hq ub z - innerFullLog G i q q hq z‖ ≤ logError.value z.re := by
  obtain ⟨defectFar, M, hM, defectClock, hdefectBase, hdefect⟩ := exists_inner_defect_decay_clockWithin G I clock
  obtain ⟨ratioFar, D, hD, ratioClock, _, hratio⟩ := exists_inner_ratio_decay_clockWithin G I clock
  obtain ⟨control, controlClock, hcontrolBase, hcontrol⟩ := exists_coupled_threshold_error_and_height_clockWithin
    (combineCoupledFarThreshold defectFar ratioFar) (clockValuesAtMost_combine defectClock ratioClock) zero_lt_one
  obtain ⟨C₀, _, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  obtain ⟨δ, hδ, hδlim, hcommon⟩ :=
    exists_areaCauchyTransform_common_decay_modulus (-1) 1 0 M (by norm_num) hM.le
  let ρ : ℝ → ℝ := fun u => D * Real.exp (-u) + δ u
  have hρ : ∀ u, 0 ≤ ρ u := fun u => add_nonneg (mul_nonneg hD.le (Real.exp_pos _).le) (hδ u)
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, mul_zero, zero_add] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).add hδlim
  obtain ⟨smallStart, hsmallStart⟩ := eventually_atTop.mp
    (hρlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨far, farClock, hfarBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin control controlClock smallStart
  let logError : VanishingModulus := ⟨fun u => 2 * ρ u,
    fun u => mul_nonneg (by norm_num) (hρ u), by simpa only [mul_zero] using hρlim.const_mul 2⟩
  refine ⟨far, ⟨δ, hδ, hδlim⟩, logError, 0, farClock, fun i u h => hdefectBase i u
    (combineCoupledFarThreshold_ready (hcontrolBase i u (hfarBase i u h))).1, ?_⟩
  intro i ub hub hwin hcutReady q hq
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U := (innerFullGlue_local G i q hq q).2.2.1.inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hpath {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) :
      ∃ sign j, z ∈ ((A.test i).geometry.room sign j).domain := by
    obtain ⟨sign, hsign⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hsign
    exact ⟨sign, j, hband⟩
  have hparts {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      defectFar.threshold.Ready (A.test i).path z.re ∧
        ratioFar.threshold.Ready (A.test i).path z.re ∧
        (A.test i).geometry.error.value z.re ≤ 1 ∧ ρ z.re < 1 / 2 ∧
        (∀ sign j, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) := by
    obtain ⟨sign, j, hband⟩ := hpath hz
    have hstart := path_start_lt_of_band_mem (A.test i).geometry hband
    obtain ⟨hdefectReady, hratioReady⟩ :=
      combineCoupledFarThreshold_ready (hcontrolBase i z.re (hfarBase i z.re hready))
    obtain ⟨herror, hheight⟩ := hcontrol i z.re (hfarBase i z.re hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hband)
    exact ⟨hdefectReady, hratioReady, herror,
      hsmallStart z.re (hfloor i z.re hstart.le hready).le,
      fun sign' j' h => hheight sign' j' z rfl h⟩
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, j, hband⟩ := hpath hz.1
    exact ⟨hz.2, abs_le.mp ((hparts hz.1 (hcutReady z.re hz.2.le)).2.2.2.2 sign j hband)⟩
  have hstrip0 : ∀ z ∈ U, (0 : ℝ) < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 :=
    fun z hz => ⟨hub.trans_lt (hstrip z hz).1, (hstrip z hz).2⟩
  have hscale (l : Fin m) (hql : q ≤ l) :
      DifferentiableOn ℂ (innerProxyScale G i l q hq ub) U ∧
        ∀ z, ‖innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z‖ ≤ δ z.re := by
    have hbound : ∀ z ∈ U, ‖pathDefect (innerFullScale G i l q hq) z‖ ≤ M * Real.exp (-z.re) :=
      fun z hz => (hdefect i l q hq z hql hz.1 (hwin.trans hz.2.le) (hparts hz.1 (hcutReady z.re hz.2.le)).1).1
    obtain ⟨hint, hhol, _, _, _⟩ := hcorrection U (innerFullScale G i l q hq) (-1) 1 ub M hU
      ((innerFullGlue_local G i q hq l).2.2.2.1.mono inter_subset_left) (by norm_num) hM.le
      hstrip hbound
    refine ⟨hhol, fun z => ?_⟩
    have hdifference : innerProxyScale G i l q hq ub z - innerFullScale G i l q hq z =
        -((Complex.I / 2) * areaCauchyTransform
          (zeroExtendedPathDefect U (innerFullScale G i l q hq)) z) := by
      simp only [innerProxyScale, innerScaleCorrection, U]
      ring
    rw [hdifference, norm_neg, norm_mul]
    calc
      _ ≤ ‖areaCauchyTransform (zeroExtendedPathDefect U (innerFullScale G i l q hq)) z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by norm_num [norm_div])
      _ ≤ δ z.re := hcommon _ hint.aestronglyMeasurable
        (Eventually.of_forall (norm_zeroExtendedPathDefect_le hM.le hstrip0 hbound)) z
  obtain ⟨hscaleHol, hscaleErr⟩ := hscale q le_rfl
  have hrelative {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
        ρ z.re := by
    obtain ⟨_, hratioReady, herror, _, _⟩ := hparts hz hready
    obtain ⟨sign, j, hband⟩ := hpath hz
    have hreference := (A.test i).geometry.reference_positive sign j q z.re hband.1
    have hden : 1 ≤ ‖Complex.exp (innerFullLog G i q q hq z)‖ := by
      rw [Complex.norm_exp]
      calc
        1 = Real.exp 0 := by simp
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [innerFullLog_re_lower G hq le_rfl hz])
    have heq : innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1 =
        (innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1) +
          (innerProxyScale G i q q hq ub z - innerFullScale G i q q hq z) /
            Complex.exp (innerFullLog G i q q hq z) := by ring
    rw [heq]
    calc
      _ ≤ ‖innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1‖ +
          ‖(innerProxyScale G i q q hq ub z - innerFullScale G i q q hq z) /
            Complex.exp (innerFullLog G i q q hq z)‖ := norm_add_le _ _
      _ ≤ D * Real.exp (-z.re) + δ z.re := add_le_add (hratio i q hq z hz hratioReady)
        (by rw [norm_div]; exact (div_le_self (norm_nonneg _) hden).trans (hscaleErr z))
  have hsmall {z : ℂ} (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q)
      (hready : far.threshold.Ready (A.test i).path z.re) :
      ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
        (1 : ℝ) / 2 :=
    (hrelative hz hready).trans (hparts hz hready).2.2.2.1.le
  obtain ⟨_, hlog, hidentity, _⟩ := perturbedLogarithm_properties hU
    (((innerFullGlue_local G i q hq q).2.2.2.2.continuousOn).mono inter_subset_left) hscaleHol
    (fun z hz => hsmall hz.1 (hcutReady z.re hz.2.le))
  refine ⟨fun l hql => ⟨(hscale l hql).1.analyticOnNhd hU,
    fun z _ _ => (hscale l hql).2 z⟩, hlog, hidentity, ?_⟩
  intro z hz hready
  have hlift : ‖innerProxyLog G i q hq ub z - innerFullLog G i q q hq z‖ ≤
      2 * ‖innerProxyScale G i q q hq ub z / Complex.exp (innerFullLog G i q q hq z) - 1‖ := by
    simpa only [innerProxyLog, perturbedLogarithm, add_sub_cancel_left] using
      norm_log_le_two_mul_norm_sub_one (hsmall hz hready)
  exact hlift.trans (mul_le_mul_of_nonneg_left (hrelative hz hready) (by norm_num))

/-- The constructed proxies preserve the clock allowance and have zero offset. -/
theorem exists_coupled_inner_proxies_clockWithin (G : CoupledFamily A E p ell) (I : InnerProxyInputs G)
    (hp : 0 < p.val) {v : ℝ} (clock : ClockValuesAtMost I.far.threshold v) :
    ∃ B : CoupledInnerProxies G, ClockValuesAtMost B.far.threshold v ∧ B.offset = 0 := by
  obtain ⟨corrFar, scaleError, logError, cutFloor, corrClock, hcorrBase, hcorr⟩ :=
    exists_inner_corrections_clockWithin G I clock
  obtain ⟨apxFar, apxError, apxClock, _, hapxScale, hapxLog⟩ :=
    exists_inner_glue_approximation_clockWithin G I clock
  obtain ⟨far, farClock, hfarBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin
    (combineCoupledFarThreshold corrFar apxFar) (clockValuesAtMost_combine corrClock apxClock) (cutFloor + 1)
  have hcorrReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      corrFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hfarBase i u h)).1
  have hapxReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      apxFar.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hfarBase i u h)).2
  obtain ⟨T, hT⟩ := I.forward_ready hp far.threshold far.expressions
  -- each member is cut past its start, past one far position and past the clock positions of `far`
  let ub : ι → ℝ := fun i =>
    clockReach (A.test i).path far.threshold (max ((A.test i).workingAnchor - R.backstep) T)
  have hbase (i : ι) : max ((A.test i).workingAnchor - R.backstep) T ≤ ub i :=
    base_le_clockReach _ _ _
  have hanchor (i : ι) : (A.test i).workingAnchor - R.backstep ≤ ub i :=
    (le_max_left _ _).trans (hbase i)
  have hfarReady (i : ι) : ∀ u, ub i ≤ u → far.threshold.Ready (A.test i).path u := by
    intro u hu
    refine hT i u ?_ ((le_max_right _ _).trans ((hbase i).trans hu))
      (fun e he hc => (clock_le_clockReach _ he hc).trans hu)
    rw [(A.test i).geometry_backstep]
    exact (hanchor i).trans hu
  have hcut (i : ι) : cutFloor ≤ ub i := by
    have hstart : (A.test i).path.start ≤ ub i := by
      have h := (A.test i).geometry.path_start
      rw [(A.test i).geometry_backstep] at h
      exact h.trans (hanchor i)
    linarith [hfloor i (ub i) hstart (hfarReady i (ub i) le_rfl)]
  have hcutReady (i : ι) : ∀ u, ub i ≤ u → corrFar.threshold.Ready (A.test i).path u :=
    fun u hu => hcorrReady (hfarReady i u hu)
  have hub (i : ι) (z : ℂ) (hz : (A.test i).workingAnchor - R.backstep + 0 < z.re ∧ T < z.re ∧
      ∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < z.re) : ub i < z.re :=
    clockReach_lt (max_lt (by linarith [hz.1]) hz.2.1) hz.2.2
  let S : ι → Fin m → ℂ → ℂ := fun i l =>
    if hl : l ≤ p then innerProxyScale G i l l hl (ub i) else fun _ => 0
  let L : ι → Fin m → ℂ → ℂ := fun i q =>
    if hq : q ≤ p then innerProxyLog G i q hq (ub i) else fun _ => 0
  have hS (i : ι) (l : Fin m) (hl : l ≤ p) : S i l = innerProxyScale G i l l hl (ub i) :=
    dif_pos hl
  have hL (i : ι) (q : Fin m) (hq : q ≤ p) : L i q = innerProxyLog G i q hq (ub i) :=
    dif_pos hq
  have hlevel {q l : Fin m} (hqp : q < p) (hl : l = q ∨ l.val = q.val + 1) :
      q ≤ l ∧ l.val ≤ q.val + 1 ∧ l ≤ p := by
    rcases hl with rfl | hl
    · exact ⟨le_rfl, Nat.le_succ _, hqp.le⟩
    · refine ⟨?_, hl.le, ?_⟩
      · change q.val ≤ l.val; omega
      · change l.val ≤ p.val; change q.val < p.val at hqp; omega
  let error : VanishingModulus :=
    { value := fun u => scaleError.value u + logError.value u + apxError.value u
      nonnegative := fun u => add_nonneg (add_nonneg (scaleError.nonnegative u)
        (logError.nonnegative u)) (apxError.nonnegative u)
      tends_zero := by
        simpa only [add_zero] using
          (scaleError.tends_zero.add logError.tends_zero).add apxError.tends_zero }
  refine ⟨{
    far := far
    offset := 0
    offset_nonnegative := le_rfl
    position := T
    error := error
    scale := S
    logarithm := L
    scale_holomorphic := ?_
    logarithm_holomorphic := ?_
    lifted_identity := ?_
    scale_approximation := ?_
    logarithm_approximation := ?_ }, farClock, rfl⟩
  · intro i q l hqp hl
    obtain ⟨hql, hlq, hlp⟩ := hlevel hqp hl
    rw [hS i l hlp]
    exact (((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) l hlp).1 l le_rfl).1.differentiableOn).mono
      (fun z hz => ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q l hql hlq hz.1,
        hub i z hz.2⟩)
  · intro i q hqp
    rw [hL i q hqp.le]
    exact ((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.1.differentiableOn).mono
      (fun z hz => ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl
        (Nat.le_succ _) hz.1, hub i z hz.2⟩)
  · intro i q z hqp hz hre
    rw [hL i q hqp.le, hS i q hqp.le]
    exact (hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.2.1 z
      ⟨innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl (Nat.le_succ _) hz,
        hub i z hre⟩
  · intro i q l sign j z hqp hl hjq hz hh0 hhq hband hhj hready
    obtain ⟨hql, hlq, hlp⟩ := hlevel hqp hl
    rw [hS i l hlp]
    have hcorrection := ((hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) l hlp).1 l le_rfl).2 z
      (innerProxyDomain_subset_rootClipped (A.test i).geometry q l hql hlq hz) (hcorrReady hready)
    have hglue := hapxScale i q l hlp sign j z hqp hql hlq hjq hz hh0 hhq hband hhj
      (hapxReady hready)
    calc
      _ ≤ ‖innerProxyScale G i l l hlp (ub i) z - innerFullScale G i l l hlp z‖ +
          ‖innerFullScale G i l l hlp z - ((A.test i).geometry.determination sign j).scale l z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ scaleError.value z.re + apxError.value z.re := add_le_add hcorrection hglue
      _ ≤ error.value z.re := by
        change _ ≤ scaleError.value z.re + logError.value z.re + apxError.value z.re
        linarith [logError.nonnegative z.re]
  · intro i q sign j z hqp hjq hz hh0 hhq hband hhj hready
    rw [hL i q hqp.le]
    have hcorrection := (hcorr i (ub i) (hcut i) (hanchor i) (hcutReady i) q hqp.le).2.2.2 z
      (innerProxyDomain_subset_rootClipped (A.test i).geometry q q le_rfl (Nat.le_succ _) hz)
      (hcorrReady hready)
    have hglue := hapxLog i q hqp.le sign j z hqp hjq hz hh0 hhq hband hhj (hapxReady hready)
    calc
      _ ≤ ‖innerProxyLog G i q hqp.le (ub i) z - innerFullLog G i q q hqp.le z‖ +
          ‖innerFullLog G i q q hqp.le z -
            ((A.test i).geometry.determination sign j).logarithm q z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ logError.value z.re + apxError.value z.re := add_le_add hcorrection hglue
      _ ≤ error.value z.re := by
        change _ ≤ scaleError.value z.re + logError.value z.re + apxError.value z.re
        linarith [scaleError.nonnegative z.re]

#print axioms exists_inner_corrections_clockWithin
#print axioms exists_coupled_inner_proxies_clockWithin

end Hilbert16.CleanRoom
