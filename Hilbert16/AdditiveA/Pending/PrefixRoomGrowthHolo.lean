import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBall
import Hilbert16.AdditiveA.Pending.PrefixValueHolo
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-!
# Room growth of the prefix labels on the holomorphic bands
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A norm bounded by an exponential bounds the logarithmic norm by the exponent. -/
private theorem holoLogPlusNorm_le_of_norm_le_exp {x : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ≤ Real.exp t) : logPlusNorm x ≤ t := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le (by simpa using Real.one_le_exp ht) h

/-- Existence of the ball constants of a prefix label, packaged as a four-tuple. -/
private theorem holoBall_exists (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j) (hw : ¬ additiveWeightedBand hmodel G j) :
    ∃ p : ℝ × ℝ × ℝ × ℝ, 1 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
          complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
          (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
          AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
            (Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1))) ∧
          ∀ x ∈ Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1)),
            ‖additivePrefixValue hmodel X G word sign j hj α x‖ ≤
              p.2.2.1 * Real.exp (p.2.2.2 * s) := by
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, hM, hc, hball⟩ :=
    additivePrefix_ball hmodel X G word sign j hj α hlead hw
  exact ⟨(C₀, ε₀, M, c), hC₀, hε₀, hM, hc, hball⟩

/-- The selected ball constants of a prefix label, with harmless defaults off the range
of the ball estimate. -/
private noncomputable def holoBallConstants (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (α : Space j) : ℝ × ℝ × ℝ × ℝ := by
  classical
  exact if h : (additiveOuterLeadNode hmodel G).val < j ∧ ¬ additiveWeightedBand hmodel G j ∧
      j ≤ m then
    Classical.choose (holoBall_exists hmodel X G word sign j h.2.2 α h.1 h.2.1)
  else (1, 1, 0, 0)

/-- The properties of the selected ball constants on the range of the ball estimate. -/
private theorem holoBallConstants_spec (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j) (hw : ¬ additiveWeightedBand hmodel G j) :
    1 ≤ (holoBallConstants hmodel X G word sign j α).1 ∧
    0 < (holoBallConstants hmodel X G word sign j α).2.1 ∧
    0 ≤ (holoBallConstants hmodel X G word sign j α).2.2.1 ∧
    0 ≤ (holoBallConstants hmodel X G word sign j α).2.2.2 ∧
    ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
          (Metric.ball x₀ ((holoBallConstants hmodel X G word sign j α).2.1 *
            Real.exp (-((holoBallConstants hmodel X G word sign j α).2.2.2 * s)) /
            ((holoBallConstants hmodel X G word sign j α).1 * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ ((holoBallConstants hmodel X G word sign j α).2.1 *
            Real.exp (-((holoBallConstants hmodel X G word sign j α).2.2.2 * s)) /
            ((holoBallConstants hmodel X G word sign j α).1 * W) ^ (m + 1)),
          ‖additivePrefixValue hmodel X G word sign j hj α x‖ ≤
            (holoBallConstants hmodel X G word sign j α).2.2.1 *
              Real.exp ((holoBallConstants hmodel X G word sign j α).2.2.2 * s) := by
  unfold holoBallConstants
  rw [dif_pos (show (additiveOuterLeadNode hmodel G).val < j ∧
      ¬ additiveWeightedBand hmodel G j ∧ j ≤ m from ⟨hlead, hw, hj⟩)]
  exact Classical.choose_spec (holoBall_exists hmodel X G word sign j hj α hlead hw)

/-- The ball constants are nonnegative in the form used by the growth estimate. -/
private theorem holoBallConstants_bounds (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (α : Space j) :
    1 ≤ (holoBallConstants hmodel X G word sign j α).1 ∧
    0 < (holoBallConstants hmodel X G word sign j α).2.1 ∧
    0 ≤ (holoBallConstants hmodel X G word sign j α).2.2.1 ∧
    0 ≤ (holoBallConstants hmodel X G word sign j α).2.2.2 := by
  unfold holoBallConstants
  by_cases h : (additiveOuterLeadNode hmodel G).val < j ∧ ¬ additiveWeightedBand hmodel G j ∧
      j ≤ m
  · rw [dif_pos h]
    obtain ⟨h1, h2, h3, h4, -⟩ :=
      Classical.choose_spec (holoBall_exists hmodel X G word sign j h.2.2 α h.1 h.2.1)
    exact ⟨h1, h2, h3, h4⟩
  · rw [dif_neg h]
    norm_num

/-- The plan room of the prefix data contains the ordinary parts of the test points, so these
lie in the ordinary ball of the prefix data (as in `additivePrefix_coverage`). -/
private theorem holoOrdinaryMem (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b)
    {T : PacketTest F n b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working}
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    T.ordinary.value z ∈ Metric.ball (complexify b) (additiveOrdRadius X G) := by
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let hm := additiveMap_nodes_pos hmodel G
  let P_init := buildInitialPlan_local (J.toCore hm) R'
  have hmem : T.ordinary.value z ∈
      additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working :=
    fitPlanRoom_inside P_init
      (additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working)
      (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working)
      (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd P_init.working)
      ((T.room_ordinary_range hz).2)
  exact hmem.2.2

/-- The raw function of a present prefix label after the leading node is the prefix raw function. -/
private theorem holoRaw_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α) :
    (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw
        sign ⟨j.castSucc, α⟩ =
      additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ := by
  obtain ⟨h0, ha, -⟩ := hp
  have hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    apply h0
    have hv := congrArg Fin.val h
    simpa using hv
  have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro hlast
    have hv := congrArg Fin.val hlast
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    exact Nat.ne_of_lt j.isLt hv
  change additiveRaw X (additiveChartData G) word
      (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
  unfold additiveRaw
  rw [ite_eq_right hroot, ite_eq_right ha, dite_eq_right hnotlast]

/-- On a requested present label after the leading node, the raw jets of a re-evaluation are the
independent jets of the prefix value at the test input, which lies in the prefix domain. -/
private theorem holoJet_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b)
    {T : PacketTest F n b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working}
    (Ev : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
    {z : ℂ} (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ additivePrefixDomain hmodel X G sign j.val ∧ ∀ w,
      (Ev.raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
          (T.input z) := by
  have hgt : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (additiveOuterLeadNode hmodel G).val :=
    not_le.mpr hp.2.2
  have hraw := (holoRaw_eq hmodel X G word hp).trans
    (additivePrefixRaw_eq_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ hgt)
  have hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ := hz
  obtain ⟨r', hdom, hjet⟩ :=
    liftedEvaluation_jet_of_eq_local hraw (Ev.raw sign ⟨j.castSucc, α⟩) hz'
  exact ⟨hdom.1, hjet⟩

/- Proof sketch. As the proved `layer_prefixLateRoomGrowth_of_ball`
(`OneRateLayers/Pending/PrefixLateRoomGrowth.lean`), with `additivePrefix_ball` (`Pending/PrefixBall.lean`)
in place of `layerPrefixLate_ball`. Per label `(sign, j, α)` with `lead < j` and `¬ additiveWeightedBand`,
choose the ball constants `(C₀, ε₀, M, c)` (`Classical.choose`, defaults off that range) and take
`Finset.sup'`/`inf'` over the finite requested main labels of the working plan. At a test point `z` below the
side of band `j` with the threshold ready: the raw jet of `E' i` is that of `seed i` (`(hE i).raw_jet` on the
requested band, `(seed i).requested_band`), and the raw function of the label is `additivePrefixRaw` with the
`j > lead` branch (`additivePrefixRaw_eq_of_gt`, `PrefixValues.lean`), so the jet is the independent jet of
`additivePrefixValue` at `x₀ := T.input z` and `x₀ ∈ additivePrefixDomain hmodel X G sign j`
(`liftedEvaluation_jet_of_eq_local`, `PrefixValues.lean`). The ordinary part
`complexOrdinaryPart x₀ = T.ordinary.value z` (`complexOrdinaryPart_test_input_local`) lies in
`ball (complexify b) (additiveOrdRadius X G)`: the plan room is inside the prefix room
(`fitPlanRoom_inside`, as `hord_mem`/`hord_ball` in the proof of `additivePrefix_coverage`,
`Pending/PrefixCoverage.lean`). The scales of `x₀` are the band scales (`flagScales_input_eq_scale_local`), so
`W` and `s` come from the band as in the layer proof (`belowSide_scale_re_lower_local`). Cauchy estimates on the
ball (`complexIndependentJet_bound_of_ball_local`) cost `exp (C (Re Z_j + L_j))`, absorbed by the inward buffer
(`exists_log_absorb_local`); `hrooms` is not needed. Source: `07-regular.tex:459–509,528–557`;
`06-additive.tex:1209–1300,1385–1434`. -/
/-- Post-lead room growth of the labels on the bands without bin weights (holomorphic prefix
values) on planned controlled families. Source: `06-additive.tex:1209–1300,1385–1434`;
`07-regular.tex:528–557`. -/
theorem additivePrefix_holomorphicRoomGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' fun sign j α =>
      additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α ∧
        ¬ additiveWeightedBand hmodel G j.val := by
  classical
  unfold RawRoomGrowthOn
  let Rw : PacketRequest m n k b :=
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  let requested := requestedMainLabels Rw
  by_cases hne : requested.Nonempty
  · let Cfun : Bool × PacketLabel m → ℝ :=
      fun l => (holoBallConstants hmodel X G word l.1 l.2.1.val l.2.2).1
    let Efun : Bool × PacketLabel m → ℝ :=
      fun l => (holoBallConstants hmodel X G word l.1 l.2.1.val l.2.2).2.1
    let Mfun : Bool × PacketLabel m → ℝ :=
      fun l => (holoBallConstants hmodel X G word l.1 l.2.1.val l.2.2).2.2.1
    let cfun : Bool × PacketLabel m → ℝ :=
      fun l => (holoBallConstants hmodel X G word l.1 l.2.1.val l.2.2).2.2.2
    let Cbar : ℝ := requested.sup' hne Cfun
    let εinf : ℝ := requested.inf' hne Efun
    let εbar : ℝ := min εinf 1
    let Mbar : ℝ := requested.sup' hne Mfun
    let cbar : ℝ := requested.sup' hne cfun
    have hεbar_pos : 0 < εbar := by
      have hinf : 0 < εinf := by
        dsimp only [εinf]
        rw [Finset.lt_inf'_iff]
        intro l _
        exact (holoBallConstants_bounds hmodel X G word l.1 l.2.1.val l.2.2).2.1
      dsimp only [εbar]
      exact lt_min hinf one_pos
    have hεbar_one : εbar ≤ 1 := by
      dsimp only [εbar]
      exact min_le_right _ _
    have hCbar_one : 1 ≤ Cbar := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 1 ≤ Cfun l := (holoBallConstants_bounds hmodel X G word l.1 l.2.1.val l.2.2).1
      have h2 : Cfun l ≤ Cbar :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := Cfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    have hCbar_pos : 0 < Cbar := lt_of_lt_of_le one_pos hCbar_one
    have hMbar_nonneg : 0 ≤ Mbar := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 0 ≤ Mfun l := (holoBallConstants_bounds hmodel X G word l.1 l.2.1.val l.2.2).2.2.1
      have h2 : Mfun l ≤ Mbar :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := Mfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    have hcbar_nonneg : 0 ≤ cbar := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 0 ≤ cfun l := (holoBallConstants_bounds hmodel X G word l.1 l.2.1.val l.2.2).2.2.2
      have h2 : cfun l ≤ cbar :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := cfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u : ℝ, U ≤ u → T.geometry_error.value u ≤ 1 :=
      Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds zero_lt_one))
    let last : Fin m := ⟨m - 1, by omega⟩
    let nmax : ℕ := Rw.derivatives.sup List.length
    let M₁ : ℝ := max 1 Mbar
    let Aa : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
      (nmax : ℝ) * (-Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1))
    let cc : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
    obtain ⟨T₀, hT₀_one, habsorb⟩ :=
      exists_log_absorb_local Aa cc T.commonBound T.commonBound_positive
    let K' : ℝ := |Aa| + |cc|
    have hK'_nonneg : 0 ≤ K' := by
      dsimp only [K']
      positivity
    let K₀ : ℝ := (1 + (nmax : ℝ)) * cbar + K'
    let H₀ : RateThreshold m := ⟨List.ofFn (fun j : Fin m =>
        (RateExpression.logarithm j, T₀)) ++
      ((RateExpression.logarithm last, Real.exp U) :: allGapComparisons m 0)⟩
    have hK₀_nonneg : 0 ≤ K₀ := by
      have h1 : (0 : ℝ) ≤ (1 + (nmax : ℝ)) * cbar := by
        apply mul_nonneg (by positivity) hcbar_nonneg
      dsimp only [K₀]
      linarith
    have hH₀_covers : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
      intro e he
      simp only [H₀, List.mem_append, List.mem_cons] at he
      rcases he with he | rfl | he
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
        obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨a', bb, hab, rfl⟩ := mem_allGapComparisons_local.mp he
        obtain ⟨t, ht, hte⟩ := T.gap_comparisons a' bb hab
        exact ⟨t, ht, hte.symm⟩
    refine ⟨K₀, H₀, hK₀_nonneg, hH₀_covers, ?_⟩
    intro i sign j α hl hP w hw z hz admitted hready
    have listed : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ requested :=
      mem_requestedMainLabels.mpr hl
    let T' : PacketTest F n b Rw := T.test i
    let u : ℝ := z.re
    let L : ℝ := T'.path.referenceLog j u
    let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
    let x₀ : ComplexSpace (n + k) := T'.input z
    let W : ℝ := Real.exp (L + 1)
    have hzD : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
    have hzSide : signedHeight sign z ≤ (T'.geometry.room sign j).side z.re := hz.2
    have hlead : (additiveOuterLeadNode hmodel G).val < j.val := hP.1.2.2
    have hwt : ¬ additiveWeightedBand hmodel G j.val := hP.2
    have hpre : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word)
        sign j α := hP.1
    -- readiness consequences
    have hL_T0 : T₀ ≤ L := by
      have hmem : (RateExpression.logarithm j, T₀) ∈
          List.ofFn (fun j' : Fin m => (RateExpression.logarithm j', T₀)) :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      have h := hready (RateExpression.logarithm j, T₀) (by simp [H₀, hmem])
      change T₀ ≤ T'.path.referenceLog j z.re at h
      exact h
    have hstart : T'.path.start < u := by
      have h1 := hzD.1
      rw [T'.geometry.common_start] at h1
      exact lt_of_le_of_lt T'.geometry.path_start h1
    have hlast : T'.path.smallestNode = last := by
      apply Fin.ext
      have h := T'.path.smallest_last
      simp only [last]
      omega
    have hUu : U ≤ u := by
      have hmem : (RateExpression.logarithm last, Real.exp U) ∈
          ((RateExpression.logarithm last, Real.exp U) :: allGapComparisons m 0) :=
        List.mem_cons_self
      have h := hready (RateExpression.logarithm last, Real.exp U) (by simp [H₀, hmem])
      change Real.exp U ≤ T'.path.referenceLog last u at h
      rw [← hlast, T'.path.smallest_log u hstart, Real.exp_le_exp] at h
      exact h
    have herr1 : T'.geometry.error.value u ≤ 1 :=
      (T.geometry_error_bound i u (T'.cut_le_re_of_mem_room hzD)).trans (hU u hUu)
    have hLpos : 1 < L := T'.geometry.reference_positive sign j j u hzD.1
    have hL_nonneg : 0 ≤ L := by linarith
    have hgap : ∀ l : Fin m, j < l → T'.path.referenceLog l u ≤ L := by
      intro l hjl
      have hmem : (gapExpression j l, (0 : ℝ)) ∈ allGapComparisons m 0 :=
        mem_allGapComparisons_local.mpr ⟨j, l, hjl, rfl⟩
      have h := hready (gapExpression j l, 0) (by simp [H₀, hmem])
      change 0 ≤ T'.path.referenceLog j u + -1 * T'.path.referenceLog l u at h
      linarith
    -- the scales at the test input are the band scales
    have hbg : ∀ l, (T'.geometry.determination sign j).background z l =
        (additiveChartExtension G).background (T'.ordinary.value z) l :=
      fun l => chartBackground_of_evaluation_local
        (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)) hm (E' i)
        sign j z hzD l
    have hscale_eq : ∀ l, flagScales (additiveChartExtension G) x₀ l =
        (T'.geometry.determination sign j).scale l z :=
      fun l => flagScales_input_eq_scale_local (additiveChartExtension G) T' hzD hbg l
    -- positivity and the real part of the own scale
    have hre_pos : ∀ l : Fin m, j ≤ l →
        0 < ((T'.geometry.determination sign j).scale l z).re := by
      intro l hjl
      have hbuf := T'.geometry.retained_buffer sign j l z hjl hzD
      have hpos : 0 < T'.path.scale l u /
          (1 + T'.path.referenceLog l u) ^ T'.geometry.bufferPower := by
        apply div_pos
        · simp only [FreePath.scale]
          exact Real.exp_pos _
        · exact pow_pos (by linarith [T'.geometry.reference_positive sign j l u hzD.1]) _
      exact lt_of_lt_of_le hpos hbuf
    have hs_pos : 0 < s := by
      dsimp only [s]
      exact hre_pos j le_rfl
    have hs_nonneg : 0 ≤ s := hs_pos.le
    have hW_one : 1 ≤ W := by
      dsimp only [W]
      exact Real.one_le_exp (by linarith)
    have hW_pos : 0 < W := lt_of_lt_of_le one_pos hW_one
    -- norm bounds on the scales from the own node on
    have hWx : ∀ l : Fin m, j ≤ l → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W := by
      intro l hjl
      rw [hscale_eq l]
      have hLl : T'.path.referenceLog l u ≤ L := by
        by_cases hlj : l = j
        · subst hlj
          exact le_rfl
        · exact hgap l (lt_of_le_of_ne hjl (Ne.symm hlj))
      have hlog := T'.geometry.angular_real sign j l z hjl hzD
      have hre : ((T'.geometry.determination sign j).logarithm l z).re ≤ L + 1 := by
        have h1 : ((T'.geometry.determination sign j).logarithm l z).re ≤
            T'.path.referenceLog l u + T'.geometry.error.value u := by
          linarith [(abs_le.mp hlog).2]
        linarith
      have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ =
          Real.exp (((T'.geometry.determination sign j).logarithm l z).re) := by
        rw [BandDetermination.scale]
        exact Complex.norm_exp _
      rw [hnorm]
      exact Real.exp_le_exp.mpr hre
    -- the real parts of the scales from the own node on
    have hsx : ∀ l : Fin m, j ≤ l → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s := by
      intro l hjl
      rw [hscale_eq l]
      by_cases hlj : l = j
      · subst hlj
        dsimp only [s]
        rw [abs_of_pos hs_pos]
      · have hlt : j < l := lt_of_le_of_ne hjl (Ne.symm hlj)
        have hpos : 0 < ((T'.geometry.determination sign j).scale l z).re :=
          hre_pos l (le_of_lt hlt)
        rw [abs_of_pos hpos]
        have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re := by
          apply Finset.sum_nonneg
          intro i hi
          rw [Finset.mem_filter] at hi
          exact (hre_pos i (le_of_lt hi.2)).le
        have hsingle : ((T'.geometry.determination sign j).scale l z).re ≤
            ∑ i ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale i z).re := by
          exact Finset.single_le_sum
            (f := fun i : Fin m => ((T'.geometry.determination sign j).scale i z).re)
            (s := Finset.univ.filter (j < ·)) (a := l)
            (fun i hi => by
              rw [Finset.mem_filter] at hi
              exact (hre_pos i (le_of_lt hi.2)).le)
            (by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hlt⟩)
        have hin := T'.geometry.inward_buffer sign j z hzD hzSide
        simp only [FreePath.scale] at hin
        have hterm : 0 < Real.exp (T'.path.referenceLog j u) /
            (T'.geometry.constant *
              Real.rpow (T'.path.referenceLog j u) (T'.geometry.sidePower + 1)) := by
          apply div_pos (Real.exp_pos _)
          exact mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [T'.geometry.reference_positive sign j j u hzD.1]) _)
        have hsw : T'.geometry.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) ≤ s := by
          dsimp only [s]
          linarith
        have hsum_le : (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) ≤ s := by
          have hsw1 : 1 ≤ T'.geometry.sideWeight :=
            le_trans (by norm_num) T'.geometry.sideWeight_large
          nlinarith
        exact hsingle.trans hsum_le
    have hWx' : ∀ l : Fin m, j.val ≤ l.val →
        ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W :=
      fun l hl' => hWx l (Fin.le_iff_val_le_val.mpr hl')
    have hsx' : ∀ l : Fin m, j.val ≤ l.val →
        |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s :=
      fun l hl' => hsx l (Fin.le_iff_val_le_val.mpr hl')
    -- the inward buffer in the form used by the log absorption
    have hbufG : Real.exp L / (T.commonBound * Real.rpow L (T'.geometry.sidePower + 1)) ≤ s :=
      (belowSide_scale_re_lower_local T' (T.geometry_bound i) hz).2
    -- the ordinary part of the test input lies in the ordinary ball
    have hordx : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) := by
      rw [complexOrdinaryPart_test_input_local T' z]
      exact holoOrdinaryMem hmodel X G word R' hzD
    -- the jet identity and the selected ball constants
    have hseedmem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
      by rwa [← (hE i).domain]
    have hjetE : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        ((seed i).raw sign ⟨j.castSucc, α⟩).jet w z :=
      (hE i).raw_jet sign ⟨j.castSucc, α⟩ w z hseedmem
    obtain ⟨hx₀dom, hjetseed⟩ := holoJet_eq hmodel X G word R' (seed i) hpre hseedmem
    have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) x₀ := by
      rw [hjetE, hjetseed w]
    have hpC_le : (holoBallConstants hmodel X G word sign j.val α).1 ≤ Cbar :=
      (Finset.le_sup'_iff (H := hne) (f := Cfun)).2 ⟨(sign, ⟨j.castSucc, α⟩), listed, le_rfl⟩
    have hpE_le : εinf ≤ (holoBallConstants hmodel X G word sign j.val α).2.1 :=
      (Finset.inf'_le_iff (H := hne) (f := Efun)).2 ⟨(sign, ⟨j.castSucc, α⟩), listed, le_rfl⟩
    have hεbar_le : εbar ≤ (holoBallConstants hmodel X G word sign j.val α).2.1 :=
      (min_le_left _ _).trans hpE_le
    have hpM_le : (holoBallConstants hmodel X G word sign j.val α).2.2.1 ≤ Mbar :=
      (Finset.le_sup'_iff (H := hne) (f := Mfun)).2 ⟨(sign, ⟨j.castSucc, α⟩), listed, le_rfl⟩
    have hpc_le : (holoBallConstants hmodel X G word sign j.val α).2.2.2 ≤ cbar :=
      (Finset.le_sup'_iff (H := hne) (f := cfun)).2 ⟨(sign, ⟨j.castSucc, α⟩), listed, le_rfl⟩
    obtain ⟨hpC1, hpE0, hpM0, hpc0, hpball⟩ :=
      holoBallConstants_spec hmodel X G word sign j.val j.isLt.le α hlead hwt
    -- the ball on which analyticity and boundedness hold
    let r : ℝ := εbar * Real.exp (-(cbar * s)) / (Cbar * W) ^ (m + 1)
    have hr_pos : 0 < r := by
      dsimp only [r]
      have hden : 0 < (Cbar * W) ^ (m + 1) :=
        pow_pos (mul_pos hCbar_pos hW_pos) _
      exact div_pos (mul_pos hεbar_pos (Real.exp_pos _)) hden
    have hr_le : r ≤ (holoBallConstants hmodel X G word sign j.val α).2.1 *
        Real.exp (-((holoBallConstants hmodel X G word sign j.val α).2.2.2 * s)) /
        ((holoBallConstants hmodel X G word sign j.val α).1 * W) ^ (m + 1) := by
      dsimp only [r]
      apply div_le_div₀
      · exact mul_nonneg hpE0.le (Real.exp_pos _).le
      · exact mul_le_mul hεbar_le
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hpE0.le
      · exact pow_pos (mul_pos (by linarith [hpC1]) hW_pos) _
      · apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right hpC_le hW_pos.le
    have hball_at := hpball W s hW_one hs_nonneg x₀ hx₀dom hordx hWx' hsx'
    have hana_lab := hball_at.1
    have hbnd_lab := hball_at.2
    have hana : AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
        (Metric.ball x₀ r) :=
      fun x hx => hana_lab x (Metric.ball_subset_ball hr_le hx)
    have hbnd : ∀ x ∈ Metric.ball x₀ r,
        ‖additivePrefixValue hmodel X G word sign j.val j.isLt.le α x‖ ≤
          Mbar * Real.exp (cbar * s) := by
      intro x hx
      have h1 := hbnd_lab x (Metric.ball_subset_ball hr_le hx)
      have hexp : Real.exp ((holoBallConstants hmodel X G word sign j.val α).2.2.2 * s) ≤
          Real.exp (cbar * s) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc ‖additivePrefixValue hmodel X G word sign j.val j.isLt.le α x‖
          ≤ (holoBallConstants hmodel X G word sign j.val α).2.2.1 *
              Real.exp ((holoBallConstants hmodel X G word sign j.val α).2.2.2 * s) := h1
        _ ≤ Mbar * Real.exp (cbar * s) :=
            mul_le_mul hpM_le hexp (Real.exp_pos _).le hMbar_nonneg
    -- Cauchy estimates with one radius share per derivative order
    let δ : ℝ := r / ((w.length : ℝ) + 1)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact div_pos hr_pos (by positivity)
    have hcenter : x₀ ∈ Metric.ball x₀ (r - (w.length : ℝ) * δ) := by
      rw [Metric.mem_ball, dist_self]
      have hNpos : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
      have hfrac : (w.length : ℝ) / ((w.length : ℝ) + 1) < 1 := by
        rw [div_lt_one hNpos]
        linarith
      have hmul : (w.length : ℝ) * δ =
          r * ((w.length : ℝ) / ((w.length : ℝ) + 1)) := by
        dsimp only [δ]
        field_simp
      rw [hmul]
      nlinarith
    have hcauchy := complexIndependentJet_bound_of_ball_local hana hbnd w hδ_pos hcenter
    -- the Cauchy loss converted to a logarithm
    have hNw_le : (w.length : ℝ) ≤ (nmax : ℝ) := by
      have h := Finset.le_sup (s := Rw.derivatives) (f := List.length) hw
      dsimp only [nmax]
      exact_mod_cast h
    have hlog_r : Real.log r = Real.log εbar - cbar * s -
        ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) := by
      dsimp only [r]
      have h1 : εbar * Real.exp (-(cbar * s)) ≠ 0 :=
        (mul_pos hεbar_pos (Real.exp_pos _)).ne'
      have h2 : (Cbar * W) ^ (m + 1) ≠ 0 :=
        (pow_pos (mul_pos hCbar_pos hW_pos) _).ne'
      rw [Real.log_div h1 h2, Real.log_mul hεbar_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow]
      have h3 : Real.log (Cbar * W) = Real.log Cbar + (L + 1) := by
        rw [Real.log_mul hCbar_pos.ne' hW_pos.ne']
        dsimp only [W]
        rw [Real.log_exp]
      rw [h3]
      push_cast
      ring
    have hlog_δ : Real.log δ = Real.log r - Real.log ((w.length : ℝ) + 1) := by
      dsimp only [δ]
      exact Real.log_div hr_pos.ne' (by positivity)
    have hlogN_nonneg : 0 ≤ Real.log ((w.length : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hlogε_nonpos : Real.log εbar ≤ 0 := Real.log_nonpos hεbar_pos.le hεbar_one
    have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hcs_nonneg : 0 ≤ cbar * s := mul_nonneg hcbar_nonneg hs_nonneg
    have hrest_nonneg : 0 ≤ -Real.log εbar + cbar * s +
        ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) := by
      have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)) :=
        mul_nonneg hm1_nonneg (by linarith [Real.log_nonneg hCbar_one])
      linarith
    have hlogN_le : Real.log ((w.length : ℝ) + 1) ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      linarith
    have hkey : (w.length : ℝ) *
        (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
          ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) ≤
        (nmax : ℝ) *
        (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
          ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by
      have h1 : (w.length : ℝ) * Real.log ((w.length : ℝ) + 1) ≤
          (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
        mul_le_mul hNw_le hlogN_le hlogN_nonneg (by positivity)
      have h2 : (w.length : ℝ) * (-Real.log εbar + cbar * s +
          ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) ≤
          (nmax : ℝ) * (-Real.log εbar + cbar * s +
            ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) :=
        mul_le_mul_of_nonneg_right hNw_le hrest_nonneg
      have hwsplit : (w.length : ℝ) *
          (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
            ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) =
          (w.length : ℝ) * Real.log ((w.length : ℝ) + 1) +
            (w.length : ℝ) * (-Real.log εbar + cbar * s +
              ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by ring
      have hnsplit : (nmax : ℝ) *
          (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
            ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) =
          (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
            (nmax : ℝ) * (-Real.log εbar + cbar * s +
              ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by ring
      rw [hwsplit, hnsplit]
      linarith
    have hlog_cauchy : Real.log ((M₁ * Real.exp (cbar * s)) / δ ^ w.length) ≤
        Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
      have hM1pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hδpowpos : 0 < δ ^ w.length := pow_pos hδ_pos _
      have hnum_pos : 0 < M₁ * Real.exp (cbar * s) := mul_pos hM1pos (Real.exp_pos _)
      have hmain : Real.log ((M₁ * Real.exp (cbar * s)) / δ ^ w.length) =
          Real.log M₁ + cbar * s +
            (w.length : ℝ) *
              (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
                ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by
        rw [Real.log_div hnum_pos.ne' hδpowpos.ne', Real.log_mul hM1pos.ne'
          (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, hlog_δ, hlog_r]
        ring
      have hright : Real.log M₁ + cbar * s +
            (nmax : ℝ) *
              (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
                ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) =
          Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
        dsimp only [Aa, cc]
        ring
      rw [hmain]
      calc Real.log M₁ + cbar * s +
            (w.length : ℝ) *
              (Real.log ((w.length : ℝ) + 1) - Real.log εbar + cbar * s +
                ((m : ℝ) + 1) * (Real.log Cbar + (L + 1)))
          ≤ Real.log M₁ + cbar * s +
              (nmax : ℝ) *
                (Real.log ((nmax : ℝ) + 1) - Real.log εbar + cbar * s +
                  ((m : ℝ) + 1) * (Real.log Cbar + (L + 1))) := by
            linarith [hkey]
        _ = Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := hright
    -- passage from the exponential bound to `log⁺`
    have hexp_bound : ‖complexIndependentJet w
        (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) x₀‖ ≤
        Real.exp (Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L)) := by
      have hMle : Mbar * Real.exp (cbar * s) ≤ M₁ * Real.exp (cbar * s) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      refine hcauchy.trans ?_
      have hδpowpos : 0 < δ ^ w.length := pow_pos hδ_pos _
      have hrhs_pos : 0 < (M₁ * Real.exp (cbar * s)) / δ ^ w.length :=
        div_pos (mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
          (Real.exp_pos _)) hδpowpos
      calc (Mbar * Real.exp (cbar * s)) / δ ^ w.length
          ≤ (M₁ * Real.exp (cbar * s)) / δ ^ w.length :=
            div_le_div_of_nonneg_right hMle hδpowpos.le
        _ = Real.exp (Real.log ((M₁ * Real.exp (cbar * s)) / δ ^ w.length)) :=
            (Real.exp_log hrhs_pos).symm
        _ ≤ Real.exp (Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L)) :=
            Real.exp_le_exp.mpr hlog_cauchy
    -- nonnegativity of the exponent
    have ht_nonneg : 0 ≤ Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
      have hnm : (0 : ℝ) ≤ (nmax : ℝ) := by positivity
      have hlogM₁ : 0 ≤ Real.log M₁ := Real.log_nonneg (le_max_left _ _)
      have hlognmax : 0 ≤ Real.log ((nmax : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hlogC : 0 ≤ Real.log Cbar := Real.log_nonneg hCbar_one
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hcs : 0 ≤ cbar * s := mul_nonneg hcbar_nonneg hs_nonneg
      have hinner : 0 ≤ -Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1) := by
        have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log Cbar + 1) :=
          mul_nonneg hm1 (by linarith)
        linarith
      have hterm1 : 0 ≤ (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
        mul_nonneg hnm hlognmax
      have hterm2 : 0 ≤ (nmax : ℝ) *
          (-Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1)) :=
        mul_nonneg hnm hinner
      have hterm3 : 0 ≤ (nmax : ℝ) * ((m : ℝ) + 1) * L :=
        mul_nonneg (mul_nonneg hnm hm1) hL_nonneg
      have hterm4 : 0 ≤ (nmax : ℝ) * (cbar * s) := mul_nonneg hnm hcs
      have hexp : Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) =
          Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
            (nmax : ℝ) * (-Real.log εbar + ((m : ℝ) + 1) * (Real.log Cbar + 1)) +
            cbar * s + (nmax : ℝ) * (cbar * s) +
            (nmax : ℝ) * ((m : ℝ) + 1) * L := by
        dsimp only [Aa, cc]
        ring
      rw [hexp]
      linarith
    have hlogPlus : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
        Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := by
      rw [hjet]
      exact holoLogPlusNorm_le_of_norm_le_exp ht_nonneg hexp_bound
    -- the inward buffer absorbs the affine logarithm
    have habs : Aa + cc * L ≤ K' * s := by
      have h1 := habsorb L T'.geometry.sidePower hL_T0
        (by linarith [T'.geometry.sidePower_lower]) T'.geometry.sidePower_upper
      exact h1.trans (mul_le_mul_of_nonneg_left hbufG (by positivity))
    have hK₀_final : (cbar + (nmax : ℝ) * cbar) * s + K' * s = K₀ * s := by
      dsimp only [K₀]
      ring
    calc logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z)
        ≤ Aa + ((cbar + (nmax : ℝ) * cbar) * s + cc * L) := hlogPlus
      _ = (cbar + (nmax : ℝ) * cbar) * s + (Aa + cc * L) := by ring
      _ ≤ (cbar + (nmax : ℝ) * cbar) * s + K' * s := by linarith
      _ = K₀ * s := hK₀_final
  · have hempty : requested = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, ⟨[]⟩, le_rfl, ?_, ?_⟩
    · intro e he
      exact absurd he (by simp)
    · intro i sign j α hl hP w hw z hz admitted hready
      have listed : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ requested :=
        mem_requestedMainLabels.mpr hl
      rw [hempty] at listed
      exact (Finset.notMem_empty _ listed).elim

end Hilbert16.AdditiveA
