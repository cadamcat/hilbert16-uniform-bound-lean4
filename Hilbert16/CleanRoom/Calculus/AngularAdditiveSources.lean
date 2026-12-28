import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSources
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.SourceLosses
import Hilbert16.AdditiveA.Pending.RawSourceLossEventOfModulus
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAdditivePathRate
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
/-! # The prescribed precision of additive cutoff sources

The weighted labels contribute the fixed decompositions from the
defect estimate. The analytic labels contribute no sources. The
raw bounds retain the common exponent, capped at one.
Source: 06-additive.tex:1436–1587; 04-calculus.tex:455–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

open private wsCost wsIndex wsDecomposition
  from Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted

open private additivePrefixJet_raw_eq_prefixRaw analyticOnNhd_additivePrefixRaw_of_not_weighted
  from Hilbert16.AdditiveA.Pending.PrefixSources

/-- The additive cutoff defect bound at a supplied exponent. -/
def AdditiveDefectEvent (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) (T.test i)) (c₀ : ℝ) : Prop :=
  EventuallyInThreshold T fun K H =>
    ∀ i sign (j : Fin m) (α : Space j.val),
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
        additiveWeightedBand hmodel G j.val →
        ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
        ∀ dir z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w dir z‖ ≤
            K * ∑ r ∈ cutoffNodes F j, Real.exp (-(c₀ *
              Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re))

/-- The nonzero weighted sources have the precision supplied by the defect estimate. -/
theorem additivePrefix_weighted_sources_atRate (hmodel : IsAdditiveModel model)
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
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdef : AdditiveDefectEvent hmodel X G word R' T E' c₀) :
    EventuallyInThreshold T fun K H =>
      let sourcePrecision := min c₀ 1
      ∃ (sourceCount : ℕ) (loss : VanishingModulus)
        (src : ∀ i sign (j : Fin m) (α : Space j.val),
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
          additiveWeightedBand hmodel G j.val →
          ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
          ∀ dir, SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H),
        (∀ i sign j α hα hp hb w hw dir q,
          ((src i sign j α hα hp hb w hw dir).source q).mechanism.joinIndex = none) ∧
        (∀ i sign j α hα hp hb w hw dir,
          (src i sign j α hα hp hb w hw dir).count ≤ sourceCount) ∧
        (∀ i sign j α hα hp hb w hw dir q,
          sourcePrecision ≤ ((src i sign j α hα hp hb w hw dir).source q).precision) ∧
        (∀ i sign j α hα hp hb w hw dir q,
          ((src i sign j α hα hp hb w hw dir).source q).prefactor ≤ K) ∧
        (∀ i sign j α hα hp hb w hw dir q,
          sourcePrecision ≤ ((src i sign j α hα hp hb w hw dir).source q).costLower) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
            1 ≤ loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
          ∀ sign' α',
            (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign' α' →
            ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
            z ∈ (E' i).lossDomain sign' α' →
              logPlusNorm (((E' i).raw sign' α').jet w' z) ≤
                loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
          ∀ r_n (hr_n : r_n ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.normalizations),
            r_n.band = j →
            ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
              logPlusNorm ((chartNormalization (E' i) sign r_n).jet w' z) ≤
                loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
          ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
            |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
              loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z + K) := by
  classical
  obtain ⟨K₀d, H₀d, hHd, hD⟩ := eventuallyInThreshold_and T hdef window.event
  obtain ⟨K₀l, H₀l, hHl, hL⟩ :=
    additivePrefix_weightedSourceLosses hmodel X G word R' T seed E' hT hrooms hE
  set K₁ : ℝ := max K₀d 1 with hK₁def
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (K₁ * m) K₀l, ⟨H₀d.comparisons ++ H₀l.comparisons⟩, ?_, fun K H hK hH => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHd e he
    · exact hHl e he
  have hHd' : ∀ e ∈ H₀d.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hHl' : ∀ e ∈ H₀l.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ he)
  obtain ⟨loss, hloss⟩ := hL K H ((le_max_right _ _).trans hK) hHl'
  obtain ⟨hDK, covered⟩ := hD K₁ H (le_max_left _ _) hHd'
  -- a coordinate for the cutoff rules
  have hcoord : ∀ i, Nonempty (Fin (n + k)) := fun i =>
    ⟨Fin.natAdd n (Classical.choose (T.test i).path.smallest_free)⟩
  -- the rooms lie in the chart preimage
  have hpre : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      z ∈ chartPreimage (T.test i) (additiveChartExtension G).domain := fun i sign j z hz =>
    ⟨((T.test i).room_ordinary_range hz).1,
      additiveRequestPlan_chart hmodel X G word (additiveChartData G)
        (additivePrefixData_mk hmodel X G word) R'
        ((T.test i).room_ordinary_range hz).2⟩
  let src : ∀ i sign (j : Fin m) (α : Space j.val),
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
      additiveWeightedBand hmodel G j.val →
      ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
      ∀ dir, SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H :=
    fun i sign j α hα hp hb w hw dir =>
      wsDecomposition hmodel X G word (E' i) sign j α w dir H (Classical.choice (hcoord i))
        c₀ K₁ hc₀ hK₁
        (fun c z hz => (hE i).cutoff_domain c (hpre i sign j z hz))
        (fun c z hz => (hE i).cutoff_jet c none [(Classical.choice (hcoord i), false)] z
          (hpre i sign j z hz))
        (fun z time use => by
          rw [(hE i).domain]
          exact (covered i z time).1 _ _ use)
        (hDK i sign j α hα hp hb w hw dir)
  have hnode : ∀ i sign j α hα hp hb w hw dir q,
      ((wsIndex F j q).1.1 ∈ cutoffNodes F j) ∧
      ((src i sign j α hα hp hb w hw dir).source q).cost =
        wsCost (T.test i) sign j (wsIndex F j q).1.1 := fun _ _ j _ _ _ _ _ _ _ q =>
    ⟨(wsIndex F j q).1.2, rfl⟩
  refine ⟨2 * m, loss, src, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign j α hα hp hb w hw dir q
    rfl
  · intro i sign j α hα hp hb w hw dir
    show (cutoffNodes F j).card * 2 ≤ 2 * m
    have := Finset.card_le_univ (cutoffNodes F j)
    simp only [Fintype.card_fin] at this
    omega
  · intro i sign j α hα hp hb w hw dir q
    exact min_le_left _ _
  · intro i sign j α hα hp hb w hw dir q
    exact (le_max_left _ _).trans hK
  · intro i sign j α hα hp hb w hw dir q
    exact min_le_right _ _
  · intro i sign j α hα hp hb w hw dir q z hz hready _
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).1
  · intro i sign j α hα hp hb w hw dir q z hz hready _ sign' α' hα' w' hw' hz'
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).2.1 sign' α' hα' w' hw' hz'
  · intro i sign j α hα hp hb w hw dir q z hz hready _ r_n hr_n hband w' hw'
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).2.2.1 r_n hr_n hband w' hw'
  · intro i sign j α hα hp hb w hw dir q z hz hready _ sign' j' l hjl hz'
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).2.2.2 sign' j' l hjl hz'

/-- Extending the same source bounds to holomorphic post-lead labels keeps the rate. -/
theorem additivePrefix_sources_afterLead_atRate (hmodel : IsAdditiveModel model)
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
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdef : AdditiveDefectEvent hmodel X G word R' T E' c₀) :
    EventuallyInThreshold T fun K H =>
      let sourcePrecision := min c₀ 1
      ∃ (sourceCount : ℕ) (loss : VanishingModulus)
        (src : ∀ i sign (j : Fin m) (α : Space j.val),
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
          ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
          ∀ dir, SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H),
        (∀ i sign j α hα hp w hw dir q,
          ((src i sign j α hα hp w hw dir).source q).mechanism.joinIndex = none) ∧
        (∀ i sign j α hα hp w hw dir,
          (src i sign j α hα hp w hw dir).count ≤ sourceCount) ∧
        (∀ i sign j α hα hp w hw dir q,
          sourcePrecision ≤ ((src i sign j α hα hp w hw dir).source q).precision) ∧
        (∀ i sign j α hα hp w hw dir q,
          ((src i sign j α hα hp w hw dir).source q).prefactor ≤ K) ∧
        (∀ i sign j α hα hp w hw dir q,
          sourcePrecision ≤ ((src i sign j α hα hp w hw dir).source q).costLower) ∧
        (∀ i sign j α hα hp w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp w hw dir).source q).value z ≠ 0 →
            1 ≤ loss.value z.re * ((src i sign j α hα hp w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp w hw dir).source q).value z ≠ 0 →
          ∀ sign' α',
            (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign' α' →
            ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
            z ∈ (E' i).lossDomain sign' α' →
              logPlusNorm (((E' i).raw sign' α').jet w' z) ≤
                loss.value z.re * ((src i sign j α hα hp w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp w hw dir).source q).value z ≠ 0 →
          ∀ r_n (hr_n : r_n ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.normalizations),
            r_n.band = j →
            ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
              logPlusNorm ((chartNormalization (E' i) sign r_n).jet w' z) ≤
                loss.value z.re * ((src i sign j α hα hp w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp w hw dir).source q).value z ≠ 0 →
          ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
            |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
              loss.value z.re * ((src i sign j α hα hp w hw dir).source q).cost z + K) := by
  classical
  obtain ⟨K₀, H₀, hexpr, hev⟩ :=
    eventuallyInThreshold_and T (additivePrefix_weighted_sources_atRate hmodel X G word R' T seed E' hT hrooms hE window hc₀ hdef) window.event
  refine ⟨K₀, H₀, hexpr, fun K H hK hH => ?_⟩
  obtain ⟨⟨sc, loss, src_w, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, covered⟩ := hev K H hK hH
  refine ⟨sc, loss, fun i sign j α hα hp w hw dir =>
    if hb : additiveWeightedBand hmodel G j.val then
      src_w i sign j α hα hp hb w hw dir
    else
      holomorphic_sourceDecomposition_zero_on_region (E' i) sign j α
        (additivePrefixJet_raw_eq_prefixRaw hmodel X G word sign hp)
        (analyticOnNhd_additivePrefixRaw_of_not_weighted hmodel X G word sign hp hb) w dir H
        (fun z hz => by
          rw [(hE i).domain]
          exact (covered i z hz.1.2).1 _ _ hz.2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c1 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c2 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; exact Nat.zero_le _
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c3 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c4 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c5 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c6 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c7 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c8 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim
  · intro i sign j α hα hp w hw dir
    try dsimp only
    by_cases hb : additiveWeightedBand hmodel G j.val
    · rw [dite_eq_left hb]; exact c9 i sign j α hα hp hb w hw dir
    · rw [dite_eq_right hb]; intro q; exact (Nat.not_lt_zero _ q.isLt).elim

/-- The raw column source bounds retain the prescribed defect exponent. -/
theorem additivePrefix_columnSources_atRate (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (T.test i)),
      T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd)
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      ∀ {c₀ : ℝ}, 0 < c₀ → AdditiveDefectEvent hmodel X G word R' T E' c₀ →
      EventuallyInThreshold T fun K H =>
        ∃ sources : RawSourceBounds T E' H K
          (fun i sign r _ => chartNormalization (E' i) sign r),
          sources.sourcePrecision = min c₀ 1 := by
  classical
  intro pd R' ι T seed E' hT hrooms hE window c₀ hc₀ hdef
  obtain ⟨K₀, H₀, hexpr, hev⟩ :=
    eventuallyInThreshold_and T (additivePrefix_sources_afterLead_atRate hmodel X G word R' T seed E' hT hrooms hE window hc₀ hdef) window.event
  refine ⟨K₀, H₀, hexpr, fun K H hK hH => ?_⟩
  obtain ⟨⟨sc, loss, src_after, hcut_a, hcnt_a, hprec_a, hpref_a, hcl_a,
    hcost_a, hraw_a, hnorm_a, hscale_a⟩, covered⟩ := hev K H hK hH
  let build_src (idx : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (additivePrefixPlan hmodel X G word pd R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (w : List (ComplexDerivativeSlot (n + k)))
      (hw : w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives)
      (dir : DefectDirection (n + k)) :
      SourceDecomposition (E' idx) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H :=
    if hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α then
      src_after idx sign j α hα hp w hw dir
    else if hc : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α then
      holomorphic_sourceDecomposition_zero_on_region (E' idx) sign j α
        (additiveCentral_raw_eq_local hmodel X G word hc)
        (fun _ => analyticOnNhd_additiveCentral X (additiveChartData G) word) w dir H
        (fun z hz => by
          rw [(hE idx).domain]
          exact (covered idx z hz.1.2).1 _ _ hz.2)
    else
      have habs : additiveLabelAbsent X G word (additivePrefixData_mk hmodel X G word) sign j α := by
        rcases additiveLabel_cover hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α with hc' | (hp' | ha')
        · exact False.elim (hc hc')
        · exact False.elim (hp hp')
        · exact ha'
      holomorphic_sourceDecomposition_zero_on_region (E' idx) sign j α
        (additiveAbsent_raw_eq_local hmodel X G word habs)
        (fun _ => analyticOnNhd_const) w dir H
        (fun z hz => by
          rw [(hE idx).domain]
          exact (covered idx z hz.1.2).1 _ _ hz.2)
  have build_src_prefix (idx : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (additivePrefixPlan hmodel X G word pd R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
      (w : List (ComplexDerivativeSlot (n + k)))
      (hw : w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives)
      (dir : DefectDirection (n + k)) :
      build_src idx sign j α hα w hw dir = src_after idx sign j α hα hp w hw dir :=
    dite_eq_left hp
  have build_src_not_prefix_count (idx : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
      (hα : (additivePrefixPlan hmodel X G word pd R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
      (hnp : ¬ additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
      (w : List (ComplexDerivativeSlot (n + k)))
      (hw : w ∈ (additivePrefixPlan hmodel X G word pd R').working.derivatives)
      (dir : DefectDirection (n + k)) :
      (build_src idx sign j α hα w hw dir).count = 0 := by
    dsimp only [build_src]
    rw [dite_eq_right hnp]
    by_cases hc : additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
    · rw [dite_eq_left hc]; rfl
    · rw [dite_eq_right hc]; rfl
  refine ⟨{
    sourceCount := sc
    sourcePrecision := min c₀ 1
    sourcePrecision_positive := lt_min hc₀ one_pos
    sources := build_src
    source_cutoff := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hcut_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    source_count := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hcnt_a idx sign j α hα hp w hw dir
      · rw [build_src_not_prefix_count idx sign j α hα hp w hw dir]
        exact Nat.zero_le _
    source_precision := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hprec_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    source_prefactor := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hpref_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    source_cost_lower := by
      intro idx sign j α hα w hw dir
      by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
      · rw [build_src_prefix idx sign j α hα hp w hw dir]
        exact hcl_a idx sign j α hα hp w hw dir
      · intro q
        exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
    sourceLossEvent := rawSourceLossEvent_of_modulus T E' H build_src
      (fun i sign r _ => chartNormalization (E' i) sign r) loss K
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hcost_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hraw_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          intro q z hz hr hne c r_node hr_lt hd hl cos hc_cos hmech w' _
          have hz_pre : z ∈ chartPreimage (T.test idx) (additiveChartExtension G).domain :=
            (chartBackgroundEvaluation_of_reevaluation_local hmodel X G word R' (hE idx)).1 sign j hz
          have hcut_jet := (hE idx).cutoff_jet c (flagBandLift (T.test idx).path j) w' z hz_pre
          let c' : Fin (n + k) × Bool := c
          have hzero : logPlusNorm (complexIndependentJet w'
              (((additivePrefixJet hmodel X G word pd).cutoff c).value (flagBandLift (T.test idx).path j))
              ((T.test idx).input z)) = 0 :=
            logPlusNorm_additivePrefixCutoff_jet_eq_zero G c' (flagBandLift (T.test idx).path j) w' ((T.test idx).input z)
          rw [hcut_jet, hzero]
          exact zero_le_one.trans (hcost_a idx sign j α hα hp w hw dir q z hz hr hne)
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hnorm_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
      (by
        intro idx sign j α hα w hw dir
        by_cases hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α
        · rw [build_src_prefix idx sign j α hα hp w hw dir]
          exact hscale_a idx sign j α hα hp w hw dir
        · intro q
          exact Fin.elim0 ((build_src_not_prefix_count idx sign j α hα hp w hw dir) ▸ q)
      )
  }, rfl⟩

#print axioms additivePrefix_columnSources_atRate

end Hilbert16.AdditiveA
