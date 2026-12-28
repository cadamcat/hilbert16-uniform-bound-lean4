import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted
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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.Retest.FormalArray
/-!
# A remaining estimate of the additive prefix data
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch (combination, no new estimate). Take the data of `additivePrefix_weighted_sources`
(`Pending/PrefixSourcesWeighted.lean`) at `K, H`; keep its `sourceCount`, `sourcePrecision` and `loss`.
Define `src i sign j α hα hp w hw dir` by cases on `additiveWeightedBand hmodel G j.val`: weighted →
its decomposition; otherwise the zero decomposition `holomorphic_sourceDecomposition_zero_on_region`
(`PrefixValues.lean:4218`, count `0`), with the raw identity `additiveCentral_raw_eq_local`-style
(`additivePrefixRaw` after the lead, `additiveRaw`) and holomorphy from
`analyticOnNhd_additivePrefixValue_of_not_weighted` (`Pending/PrefixValueHolo.lean`); `hE` transports
the raw functions of `E' i`. Every conjunct is the weighted one on the first branch and vacuous on
the second (`Fin.elim0`; count `0 ≤ sourceCount`). -/
/-- The raw function of a present label after the outer leading node is the prefix raw function. -/
private theorem additivePrefixJet_raw_eq_prefixRaw (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α) :
    (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw
        sign ⟨j.castSucc, α⟩ =
      additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ := by
  obtain ⟨h0, ha, _⟩ := hp
  have hne : ¬ ((⟨j.castSucc, α⟩ : PacketLabel m).1 = 0) := by
    intro h
    exact h0 (by simpa using congrArg Fin.val h)
  have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro hlast
    have hv := congrArg Fin.val hlast
    have hlt := j.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  change additiveRaw X (additiveChartData G) word
      (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
  unfold additiveRaw
  rw [ite_eq_right hne, ite_eq_right ha, dite_eq_right hnotlast]

/-- The prefix raw function of a present label after the outer leading node is holomorphic on its
domain when the label lies on a band without bin weights. -/
private theorem analyticOnNhd_additivePrefixRaw_of_not_weighted (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) {j : Fin m} {α : Space j.val}
    (hp : additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α)
    (hw : ¬ additiveWeightedBand hmodel G j.val) :
    ∀ r', AnalyticOnNhd ℂ
      ((additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩).value r')
      ((additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩).domain r') := by
  obtain ⟨_, _, hlead⟩ := hp
  have hnle : ¬ ((⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
      (additiveOuterLeadNode hmodel G).val) := by
    show ¬ (j.val ≤ (additiveOuterLeadNode hmodel G).val)
    omega
  unfold additivePrefixRaw
  rw [dite_eq_right hnle]
  exact fun r' => (analyticOnNhd_additivePrefixValue_of_not_weighted hmodel X G word sign j.val
    j.isLt.le α hlead hw).mono Set.inter_subset_left

/-- Cutoff anti-Cauchy–Riemann source bounds for post-lead present labels
(`additiveLabelPrefix`, `06-additive.tex:1436–1587`; `04-calculus.tex:455–489`).
Requires adjacent-anchor stability on `X.fringe` for active outer-anchor bin
derivatives and `ChartTestRooms` upper-height control on `(room sign' j').upper`
for `RawSourceBounds.scale_loss` and above-side `raw_loss`. -/
theorem additivePrefix_sources_afterLead (hmodel : IsAdditiveModel model)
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
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∃ (sourceCount : ℕ) (sourcePrecision : ℝ) (_ : 0 < sourcePrecision)
        (loss : VanishingModulus)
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
    eventuallyInThreshold_and T (additivePrefix_weighted_sources hmodel X G word R' T seed E' hT hrooms hE window) window.event
  refine ⟨K₀, H₀, hexpr, fun K H hK hH => ?_⟩
  obtain ⟨⟨sc, sp, hsp, loss, src_w, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, covered⟩ := hev K H hK hH
  refine ⟨sc, sp, hsp, loss, fun i sign j α hα hp w hw dir =>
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

end Hilbert16.AdditiveA
