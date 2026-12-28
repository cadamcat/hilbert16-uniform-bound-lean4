import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.HolomorphicScaleBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CentralPointBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.TerminalPointBound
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.Retest.FormalArray
/-!
# Pointwise growth of the requested raws of the additive prefix data

Every requested raw of the additive prefix data, at a point of the room of its own band (a terminal
label: at a point of its evaluation domain inside some band room), has independent jets of
logarithmic size affine in the logarithmic size of the current scales from its band on. The
central function has polynomial growth in `|Q|`; the absent labels vanish; the prefix values are
the ball and bin estimates of the prefix data; the terminal raws are ordinary coefficients.
Source: `06-additive.tex:1209–1300,1496–1518`; `07-regular.tex:528–557`; `04-calculus.tex:280–313`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The modulus and the real part of one chart scale with index at least `j` are bounded by the
exponential and by the logarithmic size `chartScaleMass`, which sums both over the indices from
`j` on. -/
private theorem additivePrefix_flagScale_le_chartScaleMass {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (x : ComplexSpace (n + k)) (j : ℕ) (l : Fin m) (hl : j ≤ l.val) :
    ‖flagScales E x l‖ ≤ Real.exp (chartScaleMass E x j) ∧
      |(flagScales E x l).re| ≤ chartScaleMass E x j := by
  classical
  have hterm : ∀ l' : Fin m,
      0 ≤ |(flagScales E x l').re| + logPlusNorm (flagScales E x l') := fun l' =>
    add_nonneg (abs_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hsum : |(flagScales E x l).re| + logPlusNorm (flagScales E x l) ≤
      chartScaleMass E x j := by
    unfold chartScaleMass
    exact Finset.single_le_sum (f := fun l' : Fin m =>
        |(flagScales E x l').re| + logPlusNorm (flagScales E x l'))
      (fun l' _ => hterm l') (by simpa using hl)
  have hlog : 0 ≤ logPlusNorm (flagScales E x l) := Real.log_nonneg (le_max_left _ _)
  have habs : 0 ≤ |(flagScales E x l).re| := abs_nonneg _
  refine ⟨?_, by linarith⟩
  have hpos : 0 < max 1 ‖flagScales E x l‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc ‖flagScales E x l‖ ≤ max 1 ‖flagScales E x l‖ := le_max_right _ _
    _ = Real.exp (logPlusNorm (flagScales E x l)) := by
        unfold logPlusNorm
        rw [Real.exp_log hpos]
    _ ≤ Real.exp (chartScaleMass E x j) := Real.exp_le_exp.mpr (by linarith)

/-- Band labels: the requested raw of band `j` has an affine logarithmic jet bound in the chart
scales from `j` on, on the room of its own band. The central, absent and holomorphic cases use
their own estimates, and the weighted case uses the weighted scale bound.
Source: `06-additive.tex:1209–1300,1436–1550`; `07-regular.tex:528–557`. -/
private theorem additivePrefix_bandRawGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (j : Fin m) (α : Space j.val) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
        H.Ready (T.test i).path z.re →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ A + B * t := by
  classical
  rcases additiveLabel_cover hmodel X G word (additivePrefixData_mk hmodel X G word)
    sign j α with hcentral | hprefix | habsent
  · obtain ⟨A, C, hA, hC, hbound⟩ := additivePrefix_centralPointBound hmodel X G word N
    refine ⟨A, C, hA, hC, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    intro i z _ hzraw _ t ht hscales _ w hw
    have hji : j ≤ additiveOuterLeadNode hmodel G := by
      rcases hcentral with h0 | ⟨_, hle⟩
      · exact Fin.le_def.mpr (by omega)
      · exact Fin.le_def.mpr hle
    obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local
      (additiveCentral_raw_eq_local hmodel X G word hcentral)
      ((E' i).raw sign ⟨j.castSucc, α⟩) hzraw
    rw [hjet w]
    exact hbound j hji ((T.test i).input z) hx t ht hscales w hw
  · have hnotroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
      intro h
      exact hprefix.1 (congrArg Fin.val h)
    have hnotlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    have hraw : (additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).raw sign ⟨j.castSucc, α⟩ =
        additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ := by
      change additiveRaw X (additiveChartData G) word
        (additiveTree X G word (additivePrefixData_mk hmodel X G word))
        (additivePrefixRaw hmodel X G word) sign ⟨j.castSucc, α⟩ = _
      unfold additiveRaw
      rw [ite_eq_right hnotroot, ite_eq_right hprefix.2.1, dite_eq_right hnotlast]
    have hafter : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤
        (additiveOuterLeadNode hmodel G).val := by
      exact not_le.mpr hprefix.2.2
    simp only [additivePrefixRaw, dif_neg hafter] at hraw
    by_cases hwgt : additiveWeightedBand hmodel G j.val
    · obtain ⟨A, B, hA, hB, H, hH, hbound⟩ :=
        additivePrefix_weightedScaleBound hmodel X G word R'
          ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working)
          (PacketRequest.refines_refl _) T hrooms sign j α hprefix.2.2 hwgt N
      refine ⟨A, B, hA, hB, H, hH, ?_⟩
      intro i z hz hzraw hr t ht hscales hre w hw
      obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local hraw
        ((E' i).raw sign ⟨j.castSucc, α⟩) hzraw
      rw [hjet w]
      exact hbound i z hz hr hx.1 t ht hscales hre w hw
    · obtain ⟨A, B, hA, hB, hbound⟩ := additivePrefix_holomorphicScaleBound
        hmodel X G word sign j.val j.isLt.le hprefix.2.2 hwgt α N
      refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      intro i z _ hzraw _ t ht hscales hre w hw
      obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local hraw
        ((E' i).raw sign ⟨j.castSucc, α⟩) hzraw
      rw [hjet w]
      exact hbound ((T.test i).input z) hx.1 hx.2 t ht
        (fun l hl => hscales l (Fin.le_def.mpr hl))
        (fun l hl => hre l (Fin.le_def.mpr hl)) w hw
  · refine ⟨0, 0, le_rfl, le_rfl, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    intro i z _ hzraw _ t _ _ _ w _
    obtain ⟨r, hx, hjet⟩ := liftedEvaluation_jet_of_eq_local
      (additiveAbsent_raw_eq_local hmodel X G word habsent)
      ((E' i).raw sign ⟨j.castSucc, α⟩) hzraw
    have hjet' : ((E' i).raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (fun _ : ComplexSpace (n + k) => (0 : ℂ))
          ((T.test i).input z) := hjet w
    rw [hjet', complexIndependentJet_const_zero_local]
    simp [logPlusNorm]

/-- Each requested label of the additive prefix plan has an affine logarithmic jet bound on the
points of its loss domain, with the scale mass from the index of the label on. Band labels use the
room of their own band; the terminal label uses the room of the point.
Source: `06-additive.tex:1496–1518`; `04-calculus.tex:280–313`. -/
private theorem additivePrefix_labelRawGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign' : Bool) (α' : PacketLabel m)
    (hα : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign' α')
    (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign₀ : Bool) (j₀ : Fin m) (z : ℂ),
        z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
        H.Ready (T.test i).path z.re →
        z ∈ (E' i).lossDomain sign' α' →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, α'.1.val ≤ l.val →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, α'.1.val ≤ l.val →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (((E' i).raw sign' α').jet w z) ≤ A + B * t := by
  classical
  obtain ⟨p, β⟩ := α'
  rcases Fin.eq_castSucc_or_eq_last p with ⟨j, rfl⟩ | rfl
  · obtain ⟨A, B, hA, hB, H, hH, hbound⟩ :=
      additivePrefix_bandRawGrowth hmodel X G word R' T E' hrooms sign' j β N
    refine ⟨A, B, hA, hB, H, hH, ?_⟩
    intro i sign₀ j₀ z _ hr hz t ht hscales hre w hw
    have hzd : z ∈ (E' i).domain sign' ⟨j.castSucc, β⟩ := by
      rw [PacketEvaluation.lossDomain_castSucc] at hz
      exact hz.2
    have hzr : z ∈ ((T.test i).geometry.room sign' j).domain :=
      PacketEvaluation.mem_room_of_mem_lossDomain (E := E' i)
        (α := ⟨j.castSucc, β⟩) j.isLt hz
    exact hbound i z hzr hzd hr t ht (fun l hl => hscales l (Fin.le_def.mp hl))
      (fun l hl => hre l (Fin.le_def.mp hl)) w hw
  · obtain ⟨A, hA, hbound⟩ :=
      additivePrefix_terminalPointBound hmodel X G word R' T E' sign' β hα N
    refine ⟨A, 0, hA, le_rfl, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    intro i sign₀ j₀ z hr₀ _ hz t _ _ _ w hw
    have hzd := PacketEvaluation.mem_domain_of_mem_lossDomain (E := E' i) (by simp) hz
    rw [zero_mul, add_zero]
    exact hbound i sign₀ j₀ z hr₀ hzd w hw

/-- Pointwise growth of the requested raws on their loss domains, affine in the logarithmic size
of the current scales from the band on.

Proof sketch (the pattern of the private `additivePrefix_nonterminalScaleBound` and of the
choose-and-maximize step of `additivePrefix_overlayScaleDomination`, `PrefixColumnStructure.lean:547–720`).
`N := working.derivatives.sup List.length`. For each requested label `L` (finitely many, `requestedMainLabels`):
* a band label `⟨j.castSucc, α⟩` (`α'.1.val < m`): by `additiveLabel_cover` — central:
  `additivePrefix_centralPointBound` (`CentralPointBound.lean`) through `additiveCentral_raw_eq_local` and
  `liftedEvaluation_jet_of_eq_local`; prefix on a weighted band: `additivePrefix_weightedScaleBound … R'
  _ (PacketRequest.refines_refl _) T hrooms sign j α hlead hw N` (`PrefixWeightedScale.lean:2394`, with its
  threshold), the raw being `additivePrefixValue` (`additivePrefixRaw_eq_of_gt`; the input lies in
  `additivePrefixDomain` by the raw domain); prefix on another band: `additivePrefix_holomorphicScaleBound`
  (`PrefixColumnStructure/HolomorphicScaleBound.lean:24`); absent: the jet is `0`
  (`additiveAbsent_raw_eq_local`, `complexIndependentJet_const_zero_local`);
* a terminal label `⟨Fin.last m, _⟩`: `additivePrefix_terminalPointBound` (`TerminalPointBound.lean`),
  the scale mass from `m` on being the empty sum.
Take `A, B` the maxima (or sums) of the finitely many constants and `H₀` the concatenation of the
thresholds. At a point of a band label's loss domain `z ∈ room (sign', j)` (`mem_room_of_mem_lossDomain`),
`z ∈ (E' i).domain` by `lossDomain_castSucc`; apply the bound with `t := chartScaleMass … j.val` (each term
is nonnegative, so `|Re Z_l| ≤ t` and `‖Z_l‖ ≤ exp (logPlusNorm Z_l) ≤ exp t` for `l ≥ j`).
Source: `06-additive.tex:1209–1300,1496–1518`; `07-regular.tex:528–557`. -/
theorem additivePrefix_rawPointGrowth (hmodel : IsAdditiveModel model)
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
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        ∀ sign' α',
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign' α' →
          ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
          z ∈ (E' i).lossDomain sign' α' →
            logPlusNorm (((E' i).raw sign' α').jet w' z) ≤
              A + B * chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val := by
  classical
  have : Nonempty (RateThreshold m) := ⟨⟨[]⟩⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w ∈ (additivePrefixPlan hmodel X G word
      (additivePrefixData_mk hmodel X G word) R').working.derivatives, w.length ≤ N :=
    ⟨_, fun w hw => Finset.le_sup (f := List.length) hw⟩
  set S := requestedMainLabels (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working
    with hS
  have hlab : ∀ L ∈ S, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (sign₀ : Bool) (j₀ : Fin m) (z : ℂ),
        z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
        H.Ready (T.test i).path z.re →
        z ∈ (E' i).lossDomain L.1 L.2 →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, L.2.1.val ≤ l.val →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, L.2.1.val ≤ l.val →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (((E' i).raw L.1 L.2).jet w z) ≤ A + B * t :=
    fun L hL => additivePrefix_labelRawGrowth hmodel X G word R' T E' hrooms L.1 L.2
      (mem_requestedMainLabels.mp hL) N
  choose! A B hA hB H hH hbound using hlab
  refine ⟨∑ L ∈ S, A L, ∑ L ∈ S, B L, Finset.sum_nonneg fun L hL => hA L hL,
    Finset.sum_nonneg fun L hL => hB L hL,
    ⟨S.toList.flatMap fun L => (H L).comparisons⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨L, hL, he⟩ := List.mem_flatMap.mp he
    exact hH L (Finset.mem_toList.mp hL) e he
  · intro H' hH' i sign j z hz hr sign' α' hα w' hw' hzl
    have hLS : (sign', α') ∈ S := mem_requestedMainLabels.mpr hα
    have hready : (H (sign', α')).Ready (T.test i).path z.re := by
      unfold RateThreshold.Ready at hr ⊢
      intro e he
      exact hr e (hH' e (List.mem_flatMap.mpr ⟨(sign', α'), Finset.mem_toList.mpr hLS, he⟩))
    have hsc1 : ∀ l : Fin m, α'.1.val ≤ l.val →
        ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤
          Real.exp (chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val) :=
      fun l hl => (additivePrefix_flagScale_le_chartScaleMass
        (additiveChartExtension G) ((T.test i).input z) α'.1.val l hl).1
    have hsc2 : ∀ l : Fin m, α'.1.val ≤ l.val →
        |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤
          chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val :=
      fun l hl => (additivePrefix_flagScale_le_chartScaleMass
        (additiveChartExtension G) ((T.test i).input z) α'.1.val l hl).2
    have key : logPlusNorm (((E' i).raw sign' α').jet w' z) ≤
        A (sign', α') + B (sign', α') *
          chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val :=
      hbound (sign', α') hLS i sign j z hz hready hzl
        (chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val)
        (chartScaleMass_nonneg _ _ _) hsc1 hsc2 w' (hN w' hw')
    have hA' : A (sign', α') ≤ ∑ L ∈ S, A L :=
      Finset.single_le_sum (fun L hL => hA L hL) hLS
    have hB' : B (sign', α') ≤ ∑ L ∈ S, B L :=
      Finset.single_le_sum (fun L hL => hB L hL) hLS
    have hBt := mul_le_mul_of_nonneg_right hB'
      (chartScaleMass_nonneg (additiveChartExtension G) ((T.test i).input z) α'.1.val)
    linarith

end Hilbert16.AdditiveA
