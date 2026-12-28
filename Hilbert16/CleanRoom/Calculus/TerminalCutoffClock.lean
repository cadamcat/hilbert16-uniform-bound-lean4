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
import Hilbert16.Separation.BelowGoodRatio
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-! # Cutoff source estimates at bounded clock values

The error, real-part tail and secondary-cosine estimates enlarge only
comparisons of logarithms, rates and gaps. Thus they preserve any bound on
the clock comparisons in the coupled threshold.
Source: `03-separation.tex:379–411,630–704,765–794`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Error and height bounds using the smallest logarithm and the band speed. -/
theorem exists_coupled_threshold_error_and_height_clockWithin (base : CoupledFarThreshold G)
    {v δ : ℝ} (clock : ClockValuesAtMost base.threshold v) (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ δ ∧
        ∀ sign j z, z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1 := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds hδ))
  let level := max (Real.exp U) A.commonBound
  let far := enlargeCoupledFarThresholdClockFree base level
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hready hstart
  let P := (A.test i).path
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
  have hclock := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hclock
  change level ≤ P.referenceLog P.smallestNode u at hclock
  rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at hclock
  have hu : U ≤ u := Real.exp_le_exp.mp ((le_max_left _ _).trans hclock)
  have hcut : (A.test i).workingAnchor - R.backstep ≤ u := by
    have h := far.room_ready i u hstart hready true P.smallestNode
    rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep] at h
    exact h.le
  refine ⟨(A.geometry_error_bound i u hcut).trans (hU u hu).le, ?_⟩
  intro sign j z hzu hz
  obtain ⟨e, he, hexpr⟩ := A.speed_comparisons j
  have hspeed := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hspeed
  change level ≤ P.rate j u at hspeed
  have hpos := (A.test i).geometry.rates_positive sign j u (far.room_ready i u hstart hready sign j)
  have hconstant : (A.test i).geometry.constant ≤ P.rate j u :=
    (A.geometry_bound i).trans ((le_max_right _ _).trans hspeed)
  have hwidth := (A.test i).geometry.angular_width sign j z hz
  rw [hzu] at hwidth
  exact hwidth.trans ((div_le_one hpos).mpr hconstant)

/-- Below a good contour, a later real-part tail is small at a sufficiently large gap. -/
theorem exists_belowGood_tail_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v δ : ℝ}
    (clock : ClockValuesAtMost Q.far.threshold v) (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        j ≤ child → child < l → 0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K Q.polylogPower A.commonBound_positive hK hδ
  obtain ⟨base, baseClock, hbase, hcontrol⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin Q.far clock
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let far := enlargeCoupledFarThresholdClockFree base T
  refine ⟨far, baseClock.enlargeClockFree _, (fun i u h => hbase i u (raiseComparisonThreshold_ready_base h)),
    (fun i u h hstart => hcontrol i u (raiseComparisonThreshold_ready_base h) hstart), ?_⟩
  intro i sign j child l z hz hready hjchild hchildl hheight hgood
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  obtain ⟨t, ht, hexpr⟩ := A.gap_comparisons child l hchildl
  have hgap := enlargeClockFree_level hready ht (by rw [hexpr]; trivial)
  rw [hexpr] at hgap
  change T ≤ P.referenceLog child z.re + -1 * P.referenceLog l z.re at hgap
  have hg : T ≤ g := by dsimp only [g]; linarith
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hT g r hg hrate'
  have hr : 0 ≤ r := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps : e ≤ geometry.epsilon j := hepsilon i j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ K := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ K := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) A.commonBound_positive.le) he heps
  obtain ⟨herror, _⟩ := hcontrol i z.re (raiseComparisonThreshold_ready_base hready)
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * r) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + K * r) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

/-- The real part of an inward dependent logarithm retains a fixed polynomial buffer. -/
theorem exists_inward_cutoff_log_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j r child : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ child →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        (F.coefficient r child * (A.test i).path.scale child z.re) /
            (2 * (A.commonBound + 1) *
              (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign j).logarithm r z).re := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨base, baseClock, hbase, _, htail⟩ := exists_belowGood_tail_threshold_clockWithin G Q clock hδ
  obtain ⟨far, farClock, hfar, hcontrol⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin base baseClock
    (lt_min hδ (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨far, farClock, (fun i u h => hbase i u (hfar i u h)), ?_, ?_⟩
  · intro i u h hstart
    obtain ⟨herr, hheight⟩ := hcontrol i u h hstart
    exact ⟨herr.trans (min_le_right _ _), hheight⟩
  · intro i sign j r child z hband hside hready hr hrj hjchild hpositive hbefore
    let geometry := (A.test i).geometry
    obtain ⟨herror, hheight⟩ := hcontrol i z.re hready
      ((A.test i).geometry.commonStart_lt_of_mem_room hband)
    have him := hheight sign j z rfl hband
    have hf := geometry.reference_positive sign j child z.re hband.1
    have hnormalize := common_buffer_le_later hpositive.le (zero_lt_one.trans hf).le
      A.commonBound_positive (Q.buffer_bound i)
    rcases lt_or_eq_of_le hjchild with hjchild | rfl
    · have hlog : F.coefficient r child / 2 *
          ((A.test i).path.scale child z.re /
            (1 + (A.test i).path.referenceLog child z.re) ^ geometry.bufferPower) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          ((geometry.determination sign j).logarithm r z).re := by
        by_cases hfringe : (geometry.room sign j).good z.re -
            (geometry.room sign j).collarWidth z.re < signedHeight sign z
        · have hs : z ∈ (geometry.room sign j).fringe := ⟨hband, hfringe, hside⟩
          apply cutoff_log_ge_later_fringe hs him hr hjchild hpositive hbefore
          exact (mul_le_mul_of_nonneg_right (herror.trans (min_le_left _ _))
            (Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient r l))).trans
              (hcoeff r child hpositive)
        · have hcollar := (geometry.room sign j).collar_positive z.re hband.1
          have hbelow : signedHeight sign z ≤ (geometry.room sign j).good z.re := by
            have hlt := le_of_not_gt hfringe
            linarith
          have hnonroot : 0 < j.val := by have := r.isLt; change r.val < j.val at hrj; omega
          have hpositiveheight := signedHeight_positive_of_nonroot geometry hnonroot hband
          apply dependent_log_ge_half_buffer_of_tail A hband him hr hjchild.le hpositive hbefore hδ.le
            (hcoeff r child hpositive)
          intro l hchildl
          exact htail i sign j child l z hband (hfar i z.re hready) hjchild.le hchildl
            hpositiveheight.le hbelow
      exact (sub_le_sub_right hnormalize _).trans hlog
    · have hown := dependent_log_ge_owning_buffer Q hband hside him hr hrj hpositive hbefore
      have hnormalized := common_buffer_le_owning Q.bufferPower hpositive.le hf.le
        geometry.constant_positive A.commonBound_positive (A.geometry_bound i) geometry.sidePower_upper
      exact (sub_le_sub_right hnormalized _).trans hown

/-- An active source is inward in its own band, so the dependent logarithm estimate applies. -/
theorem exists_supported_cutoff_log_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (r child : Fin m) z,
        z ∈ coupledDomain (A.test i).geometry sign p → far.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 → r ∉ Set.range F.freeNode →
        r < (G.packet i sign).sourceBand q → (G.packet i sign).sourceBand q ≤ child →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        (F.coefficient r child * (A.test i).path.scale child z.re) /
            (2 * (A.commonBound + 1) *
              (1 + (A.test i).path.referenceLog child z.re) ^ (Q.bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re := by
  obtain ⟨far, farClock, hbase, hcontrol, hlog⟩ := exists_inward_cutoff_log_threshold_clockWithin G Q clock
  refine ⟨far, farClock, hbase, hcontrol, ?_⟩
  intro i sign q r child z hz hready hnonzero hr hrj hjchild hpositive hbefore
  exact hlog i sign ((G.packet i sign).sourceBand q) r child z
    ((G.packet i sign).source_in_band q hnonzero)
    (activeSource_below_own_side Q hz hnonzero).le hready hr hrj hjchild hpositive hbefore

/-- Raising the logarithm gaps orders the real reference logarithms. -/
theorem referenceLog_antitone_of_clockFree_enlargement (base : CoupledFarThreshold G)
    {level : ℝ} (hlevel : 0 ≤ level) {i : ι} {u : ℝ}
    (hready : (enlargeCoupledFarThresholdClockFree base level).threshold.Ready (A.test i).path u) :
    Antitone (fun l => (A.test i).path.referenceLog l u) := by
  intro r l hrl
  rcases lt_or_eq_of_le hrl with hrl | rfl
  · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r l hrl
    have hgap := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    linarith
  · exact le_rfl

/-- The logarithmic bound for the secondary cosine on the same permitted clock range. -/
theorem exists_secondary_cosine_threshold_clockWithin (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 1 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ l → (∀ t, t < child → F.coefficient r t = 0) →
        Real.exp (-1 - (Q.bufferPower : ℝ) *
            ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
          Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  obtain ⟨K, hK, hreference⟩ := exists_secondary_reference_log_bound A
  obtain ⟨base', baseClock, hbase', hcontrol⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin base clock zero_lt_one
  let far := enlargeCoupledFarThresholdClockFree base' 1
  refine ⟨far, K, hK, baseClock.enlargeClockFree _, fun i u h => hbase' i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j r child l z hz hready hr hrj hjl hbefore
  have horder := referenceLog_antitone_of_clockFree_enlargement base' zero_le_one hready
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have herr := (hcontrol i z.re (raiseComparisonThreshold_ready_base hready) hstart).1
  exact retained_cosine_ge_exp_leading Q hz hjl herr
    (hreference i r child l z.re hstart hr (hrj.le.trans hjl) hbefore horder)

#print axioms exists_supported_cutoff_log_threshold_clockWithin
#print axioms exists_secondary_cosine_threshold_clockWithin

end Hilbert16.CleanRoom
