import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterBandClock
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.InnerBarrier
import Hilbert16.Separation.InnerPositivity
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
/-! # Outer barrier positivity on the retained contours

The absolute comparisons through the inner collars and the positivity
of each pure band give a common gate without increasing the clock.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem exists_adjacent_band_absolute_decay_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            K * Real.exp (-z.re)) := by
  obtain ⟨comparison, D, hD, comparisonClock, hQ, hcomparison⟩ :=
    exists_adjacent_band_join_estimate_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  obtain ⟨far, farClock, hbase, hdamping⟩ :=
    exists_join_damping_threshold_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p comparison hD.le clock comparisonClock
  let K := 2 * G.bounds.constant
  have hK : 0 < K := mul_pos (by norm_num) G.bounds.constant_positive
  refine ⟨far, K, hK, farClock, fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  have hcost : 0 ≤ (A.test i).path.joinCost j z.re := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive sign j z.re
      (far.room_ready i z.re hstart hready sign j)).le
  have hloss : 0 ≤ Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (Q.cutoffLoss.nonnegative _) hcost
  have hbound : G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ≤ K * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
            Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss))
          G.bounds.constant_positive.le
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hready hstart)
          G.bounds.constant_positive.le
      _ = _ := by dsimp only [K]; ring
  obtain ⟨hlog, hscale⟩ := hcomparison i sign j hj r z hz hpr (hbase i z.re hready)
  exact ⟨hlog.trans hbound, fun hr => (hscale hr).trans hbound⟩


theorem exists_fullRaw_inner_band_approximation_clockWithin (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (baseClock : ClockValuesAtMost base.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign z, z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
        far.threshold.Ready (A.test i).path z.re →
        ∃ j : Fin m, j ≤ p ∧ z ∈ ((A.test i).geometry.room sign j).domain ∧
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re ∧
          (∀ r, p ≤ r →
            ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign j).scale r z‖ ≤
              K * Real.exp (-z.re)) ∧
          ∀ r, p ≤ r ∨ r.val + 1 = p.val →
            ‖fullRawLog G i r z - ((A.test i).geometry.determination sign j).logarithm r z‖ ≤
              K * Real.exp (-z.re) := by
  obtain ⟨adjacent, K, hK, adjacentClock, _, hbound⟩ := exists_adjacent_band_absolute_decay_clockWithin G Q clock
  let far := combineCoupledFarThreshold base adjacent
  refine ⟨far, K, hK, clockValuesAtMost_combine baseClock adjacentClock, fun _ _ h => (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i sign z hz hgood hready
  have hadj := (combineCoupledFarThreshold_ready hready).2
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz
  have hnonnegative : 0 ≤ K * Real.exp (-z.re) := mul_nonneg hK.le (Real.exp_pos _).le
  rcases (G.packet i sign).cover z horiginal with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hjgood : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re := by
      by_cases hj : j < p
      · have hupper := hpiece.2.2 hj
        have hcollarPos := ((A.test i).geometry.room sign j).collar_positive z.re hpiece.1.1
        linarith
      · have hjEq : j = p := le_antisymm hjp (le_of_not_gt hj)
        simpa only [hjEq] using hgood
    refine ⟨j, hjp, hpiece.1, hjgood, ?_, ?_⟩
    · intro r hr
      have hraw := (fullCoupledRate_eqOn Q i sign r hr horiginal).trans
        ((G.packet i sign).closed_rate_local j hjp r z hr hpiece horiginal).eq_of_nhds
      rw [hraw, sub_self, norm_zero]
      exact hnonnegative
    · intro r _hr
      have hlog := (fullRawLog_eqOn G i sign r hz).trans
        (rawLateralLog_eventuallyEq_on_closed_piece G hjp hpiece r).eq_of_nhds
      rw [hlog, sub_self, norm_zero]
      exact hnonnegative
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj
    obtain ⟨hnextBand, hnextGood⟩ := collar_below_next_good (A.test i).geometry hjnext hcollar
    obtain ⟨θ, hθ, hcutoff⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    refine ⟨next, hnextp, hnextBand, hnextGood.le, ?_, ?_⟩
    · intro r hr
      have hindex : p.val ≤ r.val + 1 := by change p.val ≤ r.val at hr; omega
      rw [fullCoupledRate_eqOn Q i sign r hr horiginal,
        (G.packet i sign).rate_interpolation j hj r z hr hcollar horiginal, ← hcutoff]
      exact (norm_interpolation_sub_right_le _ _ hθ).trans
        ((hbound i sign j hj r z hcollar hindex hadj).2 hr)
    · intro r hr
      have hindex : p.val ≤ r.val + 1 := by
        rcases hr with hr | hr
        · change p.val ≤ r.val at hr
          omega
        · omega
      rw [fullRawLog_on_collar G hj hcollar hz r, ← hcutoff]
      exact (norm_interpolation_sub_right_le _ _ hθ).trans
        (hbound i sign j hj r z hcollar hindex hadj).1


theorem exists_belowGood_barrier_positive_threshold_clockWithin (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (baseClock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign j z (scale : Fin m → ℂ) (L : ℂ) (W K : ℝ),
        j ≤ p → z ∈ ((A.test i).geometry.room sign j).domain →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        far.threshold.Ready (A.test i).path z.re → 0 ≤ W → W ≤ weightBound → 2 ≤ K →
        (∀ r, p ≤ r →
          ‖scale r - ((A.test i).geometry.determination sign j).scale r z‖ ≤ error.value z.re) →
        ‖L - ((A.test i).geometry.determination sign j).logarithm p z‖ ≤ error.value z.re →
        let barrier := scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
          scale p / Complex.exp ((K : ℂ) * Complex.log L)
        0 < barrier.re ∧
          (((A.test i).geometry.determination sign j).scale p z).re / 2 ≤ barrier.re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let c := min (1 / 2 : ℝ) (e / (4 * A.commonBound))
  have hc : 0 < c := lt_min (by norm_num)
    (div_pos he (mul_pos (by norm_num) A.commonBound_positive))
  let B := 1 + |weightBound| * (m : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let δ := 1 / (8 * B)
  have hδ : 0 < δ := div_pos zero_lt_one (by positivity)
  obtain ⟨tail, tailClock, _, hgeometry, htail⟩ := exists_belowGood_tail_threshold_clockWithin G Q clock hδ
  obtain ⟨Tquad, hTquad, hquadratic⟩ := exists_polylog_speed_quadratic_threshold
    A.commonBound c Q.polylogPower A.commonBound_positive hc
  let a := c / (8 * B * Real.exp 1)
  have ha : 0 < a := div_pos hc (by positivity)
  obtain ⟨Tsize, hTsize, hsize⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    (1 + A.commonBound) a Q.polylogPower (by linarith [A.commonBound_positive]) ha
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clockFar, clockBound, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin
    (combineCoupledFarThreshold base tail) (clockValuesAtMost_combine baseClock tailClock) Uerror
  let level := max Tquad Tsize
  let far := enlargeCoupledFarThresholdClockFree clockFar level
  have hclock {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      clockFar.threshold.Ready (A.test i).path u := raiseComparisonThreshold_ready_base h
  have htailReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      tail.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hclockBase i u (hclock h))).2
  refine ⟨far, clockBound.enlargeClockFree _, fun i u h =>
    (combineCoupledFarThreshold_ready (hclockBase i u (hclock h))).1, ?_⟩
  intro i sign j z scale L W K hjp hz hheight hgood hready hW hWupper hK hscale hlog
  let geometry := (A.test i).geometry
  let f := (A.test i).path.referenceLog p z.re
  let rate := (A.test i).path.rate p z.re
  let raw (r : Fin m) := (geometry.determination sign j).scale r z
  let rawLog := (geometry.determination sign j).logarithm p z
  have hstart : geometry.commonStart < z.re := by
    have hroomStart : (geometry.room sign j).start < z.re := hz.1
    simpa only [geometry.common_start] using hroomStart
  have hpath := geometry.path_start.trans_lt hstart
  have herr : geometry.error.value z.re ≤ 1 / 2 :=
    (hgeometry i z.re (htailReady hready) hstart).1
  have hsmall : error.value z.re ≤ 1 := (herror z.re
    (hfloor i z.re hpath.le (hclock hready)).le).le
  have hscaleOne : ∀ r, p ≤ r → ‖scale r - raw r‖ ≤ 1 := fun r hr => (hscale r hr).trans hsmall
  have hlogOne : ‖L - rawLog‖ ≤ 1 := hlog.trans hsmall
  obtain ⟨eLog, heLog, hLogExpr⟩ := A.logarithm_comparisons p
  have hlevel := enlargeClockFree_level hready heLog (by rw [hLogExpr]; trivial)
  rw [hLogExpr] at hlevel
  change level ≤ f at hlevel
  have hfquad : Tquad ≤ f := (le_max_left _ _).trans hlevel
  have hfsize : Tsize ≤ f := (le_max_right _ _).trans hlevel
  have hf4 : 4 ≤ f := hTquad.trans hfquad
  have hf1 : 1 ≤ f := by linarith
  have hrstart : (geometry.room sign p).start < z.re := by rwa [geometry.common_start]
  have hrate : 0 < rate := geometry.rates_positive sign p z.re hrstart
  have hpoly := rate_le_common_polylog Q p hstart hf1
  have hquad := hquadratic f rate hfquad hpoly
  have hcos : c / (1 + rate) ≤ Real.cos rawLog.im :=
    cosine_ge_inverse_retained_speed_of_below geometry A.commonBound_positive he
      (A.geometry_bound i) (hepsilon i j) hz hjp hheight hgood (by linarith)
  have hraw : f - 1 ≤ rawLog.re := by
    have h := (abs_le.mp (geometry.angular_real sign j p z hjp hz)).1
    dsimp only [f, rawLog]
    linarith
  have hquotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (raw p).re / 8 :=
    norm_power_quotient_le_eighth_of_cosine hf4 hc hrate.le hK hraw hcos hquad
      (hscaleOne p le_rfl) hlogOne
  have hPbound : Real.exp (f - 1) * c / (1 + rate) ≤ (raw p).re := by
    change _ ≤ (Complex.exp rawLog).re
    rw [Complex.exp_re]
    calc
      _ = Real.exp (f - 1) * (c / (1 + rate)) := by ring
      _ ≤ Real.exp rawLog.re * (c / (1 + rate)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hraw) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hpolyOne : 1 + rate ≤ (1 + A.commonBound) * f * (1 + Real.log f) ^ Q.polylogPower := by
    have hpow : 1 ≤ (1 + Real.log f) ^ Q.polylogPower :=
      one_le_pow₀ (by linarith [Real.log_nonneg hf1])
    have hfactor : 1 ≤ f * (1 + Real.log f) ^ Q.polylogPower := one_le_mul_of_one_le_of_one_le hf1 hpow
    nlinarith
  have hexp := hsize f (1 + rate) hfsize (by positivity) hpolyOne
  have hPbig : 8 * B ≤ (raw p).re := by
    apply le_trans ?_ hPbound
    calc
      8 * B ≤ (8 * B) * Real.exp (f / 2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_exp (show 0 ≤ f / 2 by linarith)) (show 0 ≤ 8 * B by positivity)
      _ ≤ (8 * B) * (a * (Real.exp f / (1 + rate))) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (f - 1) * c / (1 + rate) := by
        rw [Real.exp_sub]
        dsimp only [a]
        field_simp
  have hlater : ∀ r, p < r → (raw r).re ≤ (raw p).re / (8 * B) := by
    intro r hr
    have h := htail i sign j p r z hz (htailReady hready) hjp hr hheight hgood
    dsimp only [δ] at h
    simpa only [one_div, inv_mul_eq_div] using h
  have hWB : 1 + W * (m : ℝ) ≤ B := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hbound := barrier_re_ge_half_of_small_real_later_scales p raw scale L hW hWB
    hPbig hlater hscaleOne hquotient
  exact ⟨(show 0 < (raw p).re / 2 by linarith).trans_le hbound, hbound⟩

theorem exists_fullCoupled_inner_barrier_positive_threshold_clockWithin (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (baseClock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign z (scale : Fin m → ℂ) (L : ℂ) (W K : ℝ),
        z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
        far.threshold.Ready (A.test i).path z.re → 0 ≤ W → W ≤ weightBound → 2 ≤ K →
        (∀ r, p ≤ r → ‖scale r - fullCoupledRate G i r z‖ ≤ error.value z.re) →
        ‖L - fullRawLog G i p z‖ ≤ error.value z.re →
        0 < (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
          scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  obtain ⟨approximation, M, hM, approximationClock, hbase, happroximation⟩ :=
    exists_fullRaw_inner_band_approximation_clockWithin base Q clock baseClock
  let combinedError : VanishingModulus :=
    ⟨fun u => error.value u + M * Real.exp (-u),
      fun u => add_nonneg (error.nonnegative u) (mul_nonneg hM.le (Real.exp_pos _).le), by
      simpa only [mul_zero, add_zero] using error.tends_zero.add
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul M)⟩
  obtain ⟨far, farClock, hready, hpositive⟩ :=
    exists_belowGood_barrier_positive_threshold_clockWithin approximation Q combinedError weightBound clock approximationClock
  refine ⟨far, farClock, fun i u h => hbase i u (hready i u h), ?_⟩
  intro i sign z scale L W K hz hheight hgood hfar hW hWupper hK hscale hlog
  obtain ⟨j, hjp, hband, hjgood, hscaleBand, hlogBand⟩ :=
    happroximation i sign z hz hgood (hready i z.re hfar)
  have hscaleError : ∀ r, p ≤ r →
      ‖scale r - ((A.test i).geometry.determination sign j).scale r z‖ ≤
        combinedError.value z.re := by
    intro r hr
    calc
      _ ≤ ‖scale r - fullCoupledRate G i r z‖ +
          ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign j).scale r z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (hscale r hr) (hscaleBand r hr)
  have hlogError : ‖L - ((A.test i).geometry.determination sign j).logarithm p z‖ ≤
      combinedError.value z.re := by
    calc
      _ ≤ ‖L - fullRawLog G i p z‖ +
          ‖fullRawLog G i p z - ((A.test i).geometry.determination sign j).logarithm p z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hlog (hlogBand p (Or.inl le_rfl))
  exact (hpositive i sign j z scale L W K hjp hband hheight hjgood hfar hW hWupper hK
    hscaleError hlogError).1

#print axioms exists_adjacent_band_absolute_decay_clockWithin
#print axioms exists_fullRaw_inner_band_approximation_clockWithin
#print axioms exists_belowGood_barrier_positive_threshold_clockWithin
#print axioms exists_fullCoupled_inner_barrier_positive_threshold_clockWithin

end Hilbert16.CleanRoom
