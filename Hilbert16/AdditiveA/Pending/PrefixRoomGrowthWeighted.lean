import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.Retest.FormalArray
/-!
# Room growth of the prefix labels on the weighted bands
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The raw function of a present prefix label after the leading node is the prefix raw function. -/
private theorem weightedRaw_eq (hmodel : IsAdditiveModel model)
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
private theorem weightedJet_eq (hmodel : IsAdditiveModel model)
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
  have hraw := (weightedRaw_eq hmodel X G word hp).trans
    (additivePrefixRaw_eq_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ hgt)
  have hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ := hz
  obtain ⟨r', hdom, hjet⟩ :=
    liftedEvaluation_jet_of_eq_local hraw (Ev.raw sign ⟨j.castSucc, α⟩) hz'
  exact ⟨hdom.1, hjet⟩

/-- The weighted scale estimate of one label, packaged as two constants and a threshold. -/
private theorem weightedLabel_exists (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (N : ℕ) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlead : (additiveOuterLeadNode hmodel G).val < j.val)
    (hweighted : additiveWeightedBand hmodel G j.val) :
    ∃ p : ℝ × ℝ × RateThreshold m, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧
      (∀ e ∈ p.2.2.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        p.2.2.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
            ((T.test i).input z)) ≤ p.1 + p.2.1 * t := by
  obtain ⟨A, B, hA, hB, H, hcov, hbound⟩ :=
    additivePrefix_weightedScaleBound hmodel X G word R' _ (PacketRequest.refines_refl _) T hrooms
      sign j α hlead hweighted N
  exact ⟨(A, B, H), hA, hB, hcov, hbound⟩

/-- The selected constants and threshold of a label, with zero defaults off the range of the
weighted estimate. -/
private noncomputable def weightedLabelData (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (N : ℕ) (sign : Bool) (j : ℕ) (α : Space j) : ℝ × ℝ × RateThreshold m := by
  classical
  exact if h : (additiveOuterLeadNode hmodel G).val < j ∧ additiveWeightedBand hmodel G j ∧
      j < m then
    Classical.choose (weightedLabel_exists hmodel X G word R' T hrooms N sign ⟨j, h.2.2⟩ α
      h.1 h.2.1)
  else (0, 0, ⟨[]⟩)

/-- The selected constants are nonnegative, and their thresholds are comparisons of the family. -/
private theorem weightedLabelData_facts (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (N : ℕ) (sign : Bool) (j : ℕ) (α : Space j) :
    0 ≤ (weightedLabelData hmodel X G word R' T hrooms N sign j α).1 ∧
      0 ≤ (weightedLabelData hmodel X G word R' T hrooms N sign j α).2.1 ∧
      ∀ e ∈ (weightedLabelData hmodel X G word R' T hrooms N sign j α).2.2.comparisons,
        ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  unfold weightedLabelData
  by_cases h : (additiveOuterLeadNode hmodel G).val < j ∧ additiveWeightedBand hmodel G j ∧
      j < m
  · rw [dif_pos h]
    obtain ⟨hA, hB, hcov, -⟩ := Classical.choose_spec
      (weightedLabel_exists hmodel X G word R' T hrooms N sign ⟨j, h.2.2⟩ α h.1 h.2.1)
    exact ⟨hA, hB, hcov⟩
  · rw [dif_neg h]
    exact ⟨le_rfl, le_rfl, fun e he => absurd he (by simp)⟩

/-- The bound of a label on the weighted bands, with the selected constants and threshold. -/
private theorem weightedLabelData_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (N : ℕ) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlead : (additiveOuterLeadNode hmodel G).val < j.val)
    (hweighted : additiveWeightedBand hmodel G j.val) :
    ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
      (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).2.2.Ready
        (T.test i).path z.re →
      (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
      ∀ t : ℝ, 0 ≤ t →
      (∀ l : Fin m, j ≤ l →
        ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
      (∀ l : Fin m, j ≤ l →
        |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (complexIndependentJet w
          (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
          ((T.test i).input z)) ≤
          (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).1 +
            (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).2.1 * t := by
  unfold weightedLabelData
  rw [dif_pos (show (additiveOuterLeadNode hmodel G).val < j.val ∧
      additiveWeightedBand hmodel G j.val ∧ j.val < m from ⟨hlead, hweighted, j.isLt⟩)]
  exact (Classical.choose_spec
    (weightedLabel_exists hmodel X G word R' T hrooms N sign j α hlead hweighted)).2.2.2

/- Proof outline. The room growth of the labels on the weighted bands follows the argument for
the holomorphic bands, with the ball estimate replaced by the weighted scale estimate. Each label
has constants `A`, `B` and a threshold from that estimate. The constants are maximised over the
finitely many labels, and the thresholds are concatenated. At a test point below the side of its
band, take `t = (L + 1) + s`, where `L` is the reference logarithm of the band and `s` is the real
part of its own scale. The scales are bounded by `exp (L + 1) ≤ exp t`, and their real parts by
`s ≤ t`. The affine term `A + B (L + 1)` is absorbed by the inward buffer through the logarithmic
absorption estimate, which gives the constant `K₀ = B + K'`. Source: `06-additive.tex:1209–1300,
1436–1550`; `07-regular.tex:459–526,528–557`. -/
/-- Post-lead room growth of the labels on the weighted bands (bin series in the outer or inner
anchor) on planned controlled families. Source: `06-additive.tex:1209–1300`;
`07-regular.tex:459–526,528–557`. -/
theorem additivePrefix_weightedRoomGrowth (hmodel : IsAdditiveModel model)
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
        additiveWeightedBand hmodel G j.val := by
  classical
  unfold RawRoomGrowthOn
  let Rw : PacketRequest m n k b :=
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  let requested := requestedMainLabels Rw
  by_cases hne : requested.Nonempty
  · let N : ℕ := Rw.derivatives.sup List.length
    let Afun : Bool × PacketLabel m → ℝ :=
      fun l => (weightedLabelData hmodel X G word R' T hrooms N l.1 l.2.1.val l.2.2).1
    let Bfun : Bool × PacketLabel m → ℝ :=
      fun l => (weightedLabelData hmodel X G word R' T hrooms N l.1 l.2.1.val l.2.2).2.1
    let Hfun : Bool × PacketLabel m → RateThreshold m :=
      fun l => (weightedLabelData hmodel X G word R' T hrooms N l.1 l.2.1.val l.2.2).2.2
    let Aw : ℝ := requested.sup' hne Afun
    let Bw : ℝ := requested.sup' hne Bfun
    have hBw_nonneg : 0 ≤ Bw := by
      obtain ⟨l, hl⟩ := hne
      have h1 : 0 ≤ Bfun l :=
        (weightedLabelData_facts hmodel X G word R' T hrooms N l.1 l.2.1.val l.2.2).2.1
      have h2 : Bfun l ≤ Bw :=
        (Finset.le_sup'_iff (H := ⟨l, hl⟩) (f := Bfun)).2 ⟨l, hl, le_rfl⟩
      exact h1.trans h2
    obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u : ℝ, U ≤ u → T.geometry_error.value u ≤ 1 :=
      Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds zero_lt_one))
    let last : Fin m := ⟨m - 1, by omega⟩
    obtain ⟨T₀, hT₀_one, habsorb⟩ :=
      exists_log_absorb_local (Aw + Bw) Bw T.commonBound T.commonBound_positive
    let K' : ℝ := |Aw + Bw| + |Bw|
    have hK'_nonneg : 0 ≤ K' := by
      dsimp only [K']
      positivity
    let K₀ : ℝ := Bw + K'
    have hK₀_nonneg : 0 ≤ K₀ := by
      dsimp only [K₀]
      linarith
    let H₀ : RateThreshold m := ⟨List.ofFn (fun j : Fin m =>
        (RateExpression.logarithm j, T₀)) ++
      ((RateExpression.logarithm last, Real.exp U) :: allGapComparisons m 0)⟩
    let Hc : RateThreshold m := ⟨H₀.comparisons ++
      requested.toList.flatMap (fun l => (Hfun l).comparisons)⟩
    have hHc_covers : ∀ e ∈ Hc.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
      intro e he
      have he' : e ∈ H₀.comparisons ++ requested.toList.flatMap (fun l => (Hfun l).comparisons) :=
        he
      rcases List.mem_append.mp he' with he | he
      · simp only [H₀, List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
          obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
          exact ⟨t, ht, hte.symm⟩
        · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
          exact ⟨t, ht, hte.symm⟩
        · obtain ⟨a', bb, hab, rfl⟩ := mem_allGapComparisons_local.mp he
          obtain ⟨t, ht, hte⟩ := T.gap_comparisons a' bb hab
          exact ⟨t, ht, hte.symm⟩
      · obtain ⟨l, -, hel⟩ := List.mem_flatMap.mp he
        exact (weightedLabelData_facts hmodel X G word R' T hrooms N l.1 l.2.1.val l.2.2).2.2
          e hel
    refine ⟨K₀, Hc, hK₀_nonneg, hHc_covers, ?_⟩
    intro i sign j α hl hP w hw z hz admitted hready
    have listed : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ requested :=
      mem_requestedMainLabels.mpr hl
    let T' : PacketTest F n b Rw := T.test i
    let u : ℝ := z.re
    let L : ℝ := T'.path.referenceLog j u
    let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
    let x₀ : ComplexSpace (n + k) := T'.input z
    have hzD : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
    have hzSide : signedHeight sign z ≤ (T'.geometry.room sign j).side z.re := hz.2
    have hlead : (additiveOuterLeadNode hmodel G).val < j.val := hP.1.2.2
    have hwt : additiveWeightedBand hmodel G j.val := hP.2
    have hpre : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word)
        sign j α := hP.1
    -- readiness consequences
    have hL_T0 : T₀ ≤ L := by
      have hmem : (RateExpression.logarithm j, T₀) ∈
          List.ofFn (fun j' : Fin m => (RateExpression.logarithm j', T₀)) :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      have h := hready (RateExpression.logarithm j, T₀) (by simp [Hc, H₀, hmem])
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
      have h := hready (RateExpression.logarithm last, Real.exp U) (by simp [Hc, H₀])
      change Real.exp U ≤ T'.path.referenceLog last u at h
      rw [← hlast, T'.path.smallest_log u hstart, Real.exp_le_exp] at h
      exact h
    have herr1 : T'.geometry.error.value u ≤ 1 :=
      (T.geometry_error_bound i u ((T.test i).cut_le_re_of_mem_room hzD)).trans (hU u hUu)
    have hLpos : 1 < L := T'.geometry.reference_positive sign j j u hzD.1
    have hL_nonneg : 0 ≤ L := by linarith
    have hgap : ∀ l : Fin m, j < l → T'.path.referenceLog l u ≤ L := by
      intro l hjl
      have hmem : (gapExpression j l, (0 : ℝ)) ∈ allGapComparisons m 0 :=
        mem_allGapComparisons_local.mpr ⟨j, l, hjl, rfl⟩
      have h := hready (gapExpression j l, 0) (by simp [Hc, H₀, hmem])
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
    -- norm bounds on the scales from the own node on
    let W : ℝ := Real.exp (L + 1)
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
    -- the inward buffer in the form used by the log absorption
    have hbufG : Real.exp L / (T.commonBound * Real.rpow L (T'.geometry.sidePower + 1)) ≤ s :=
      (belowSide_scale_re_lower_local T' (T.geometry_bound i) hz).2
    -- the jet identity on the requested label
    have hseedmem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
      by rwa [← (hE i).domain]
    have hjetE : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        ((seed i).raw sign ⟨j.castSucc, α⟩).jet w z :=
      (hE i).raw_jet sign ⟨j.castSucc, α⟩ w z hseedmem
    have hpre' := weightedJet_eq hmodel X G word R' (seed i) hpre hseedmem
    obtain ⟨hx₀dom, hjetseed⟩ := hpre'
    have hjet : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) x₀ := by
      rw [hjetE, hjetseed w]
    -- the constants of this label are bounded by the maxima over the labels
    have hAl_le : (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).1 ≤ Aw :=
      (Finset.le_sup'_iff (H := hne) (f := Afun)).2 ⟨(sign, ⟨j.castSucc, α⟩), listed, le_rfl⟩
    have hBl_le : (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).2.1 ≤ Bw :=
      (Finset.le_sup'_iff (H := hne) (f := Bfun)).2 ⟨(sign, ⟨j.castSucc, α⟩), listed, le_rfl⟩
    -- the threshold of this label is among the comparisons of the concatenated threshold
    have hHl_ready : (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).2.2.Ready
        T'.path z.re := by
      intro e he
      apply hready e
      show e ∈ H₀.comparisons ++ requested.toList.flatMap (fun l => (Hfun l).comparisons)
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(sign, ⟨j.castSucc, α⟩), Finset.mem_toList.mpr listed, he⟩)
    have hwN : w.length ≤ N := Finset.le_sup (f := List.length) hw
    have ht : 0 ≤ L + 1 + s := by linarith
    have hWt : ∀ l : Fin m, j ≤ l →
        ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp (L + 1 + s) :=
      fun l hjl => (hWx l hjl).trans (Real.exp_le_exp.mpr (show L + 1 ≤ L + 1 + s by linarith))
    have hst : ∀ l : Fin m, j ≤ l →
        |(flagScales (additiveChartExtension G) x₀ l).re| ≤ L + 1 + s :=
      fun l hjl => (hsx l hjl).trans (show s ≤ L + 1 + s by linarith)
    have hbnd : logPlusNorm (complexIndependentJet w
          (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) x₀) ≤
        (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).1 +
          (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).2.1 * (L + 1 + s) :=
      weightedLabelData_bound hmodel X G word R' T hrooms N sign j α hlead hwt i z hzD
        hHl_ready hx₀dom (L + 1 + s) ht hWt hst w hwN
    have hlogW : logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
        Aw + Bw * (L + 1 + s) := by
      rw [hjet]
      have hmul : (weightedLabelData hmodel X G word R' T hrooms N sign j.val α).2.1 *
          (L + 1 + s) ≤ Bw * (L + 1 + s) :=
        mul_le_mul_of_nonneg_right hBl_le ht
      linarith [hbnd, hAl_le, hmul]
    -- the inward buffer absorbs the affine logarithm
    have habs : Aw + Bw + Bw * L ≤ K' * s := by
      have h1 := habsorb L T'.geometry.sidePower hL_T0
        (by linarith [T'.geometry.sidePower_lower]) T'.geometry.sidePower_upper
      exact h1.trans (mul_le_mul_of_nonneg_left hbufG (by positivity))
    have hfin : Aw + Bw * (L + 1 + s) ≤ K₀ * s := by
      have hK : K₀ * s = K' * s + Bw * s := by
        dsimp only [K₀]
        ring
      have hexp : Aw + Bw * (L + 1 + s) = (Aw + Bw + Bw * L) + Bw * s := by ring
      rw [hK, hexp]
      linarith
    exact hlogW.trans hfin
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
