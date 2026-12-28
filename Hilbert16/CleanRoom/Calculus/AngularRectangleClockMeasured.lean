import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularEarlierJoinCost
import Hilbert16.CleanRoom.Calculus.AngularMeasuredBoundedRatios
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectangleTransfer
import Hilbert16.CleanRoom.Calculus.AngularRectangleClockCases
import Hilbert16.CleanRoom.Calculus.AngularRectangleCutoffSpare
import Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberRectangleCosts
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.TerminalTubeGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalTubeInputsClock
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.StripWeight
import Hilbert16.Separation.WeightedHeights
/-! # The measured rectangle and the fixed clock

A fixed precision-cost product is required for the gluing sources.
The cutoffs absorb the chosen coefficient by increasing the far threshold.
Their actual precision and cost still pay the strip weight. Increasing
the readiness threshold keeps the original clock bound.
Source: 03-separation.tex:959–1053,1335–1389.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

open private precedingProxyCost from Hilbert16.CleanRoom.Calculus.AngularRectangleMeasuredCosts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The amplitude determined by the measured floor on the critical sources. -/
noncomputable def measuredRectangleAmplitude (σ e ε : ℝ) : ℝ :=
  σ * min (Real.exp (-ε)) (smallReferenceCost 1 e * Real.exp (-ε)) /
    Real.exp (1 + (1 : ℝ) / 4 * (2 + 0 + ε))

/-- A floor on the older set of critical sources also bounds every gluing source. -/
theorem rectangleCritical_joinSourceFloor {σ : ℝ}
    (paid : ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G hp i sign q z →
      σ ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower) :
    JoinSourceFloor G σ := by
  intro i sign q z active j hj
  cases hm : ((G.packet i sign).source q).mechanism with
  | join t ht =>
    have htp : t < p := ht.trans_le ((G.packet i sign).sourceBand_le q)
    have hp : 0 < p.val := (Nat.zero_le t.val).trans_lt htp
    apply paid i sign hp q z active
    unfold CriticalRectangleSource CriticalRectangleMechanism
    rw [hm]
    trivial
  | cutoff => simp [hm, SourceMechanism.joinIndex] at hj

/-- The measured cost uses a fixed floor at the immediately preceding
join. The larger costs at earlier joins pay for their own precision. -/
theorem exists_preceding_proxy_measured_cost_clockWithin_of_precedingJoinFloor
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ) :
    ∃ (d : ℝ), d = σ * min (Real.exp (-ε)) (smallReferenceCost 1 elow * Real.exp (-ε)) ∧ 0 < d ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧ M = sourceCostSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        d * precedingProxyCost B hp i z ≤
          ((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z := by
  let small := smallReferenceCost 1 elow * Real.exp (-ε)
  have smallPos : 0 < small := by
    have angle : 0 < min (innerCosineConstant elow) 1 :=
      lt_min (lt_min (by positivity) (by norm_num)) one_pos
    exact mul_pos (mul_pos (mul_pos one_pos (half_pos angle)) (Real.exp_pos _)) (Real.exp_pos _)
  let d := σ * min (Real.exp (-ε)) small
  have d0 : 0 < d := mul_pos σ0 (lt_min (Real.exp_pos _) smallPos)
  let requested := d / G.sourcePrecision
  have requested0 : 0 < requested := div_pos d0 G.sourcePrecision_positive
  let baselineRequest := requested / G.sourcePrecision
  have baselineRequest0 : 0 < baselineRequest := div_pos requested0 G.sourcePrecision_positive
  let olderFactor := baselineRequest / Real.exp (-ε)
  have olderFactor0 : 0 < olderFactor := div_pos baselineRequest0 (Real.exp_pos _)
  obtain ⟨joinFar, Mj, joinClock, MjEq, Mj0, Mj64, ready0, joinBase⟩ :=
    exists_joinSource_preceding_proxy_withOlderFactor_clockWithin Q B base clock proxyClock
      olderFactor0 hW hε hεW
  obtain ⟨smallFar, Ms, smallClock, MsEq, _, _, readyJoin, smallBase⟩ :=
    exists_small_reference_cutoffSource_arbitrary_proxy_cost_clockWithin Q B joinFar joinClock
      proxyClock qClock hW hε hεW baselineRequest0 elow elow0 angles
  obtain ⟨earlyFar, Me, earlyClock, MeEq, _, _, readySmall, earlyCost⟩ :=
    exists_early_cutoffSource_arbitrary_cost_clockWithin Q B smallFar smallClock proxyClock qClock requested0 hW hε hεW
  obtain ⟨far, Ml, farClock, MlEq, _, _, readyEarly, largeCost⟩ :=
    exists_large_reference_cutoffSource_arbitrary_cost_clockWithin Q B earlyFar earlyClock proxyClock qClock requested0 hW hε hεW
  let M := max Mj (max Ms (max Me Ml))
  have Mj_le : Mj ≤ M := le_max_left _ _
  have Ms_le : Ms ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have Me_le : Me ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have Ml_le : Ml ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨d, rfl, d0,
    far, M, farClock, by
      simp only [M, MjEq, MsEq, MeEq, MlEq, sourceCostSlope, max_assoc, max_left_comm, max_comm],
    Mj0.trans_le Mj_le, Mj64.trans Mj_le, ?_, ?_⟩
  · intro i u h
    exact ready0 i u (readyJoin i u (readySmall i u (readyEarly i u h)))
  intro i sign hp q z hz hin start ready margin slope height active
  let src := (G.packet i sign).source q
  let x := precedingProxyCost B hp i z
  have rate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have x0 : 0 ≤ x := div_nonneg (Real.exp_pos _).le rate.le
  have cost0 : 0 ≤ src.cost z := (proxy_source_cost_positive B hz active).le
  have readyE := readyEarly i z.re ready
  have readyS := readySmall i z.re readyE
  have readyJ := readyJoin i z.re readyS
  have baseCost : src.costLower * src.mechanism.baseline sign (A.test i) z ≤ src.cost z :=
    src.cost_comparison z ((G.packet i sign).source_in_band q active) (far.packet_ready i z.re ready) active
  have fromLarge (cost : requested * x ≤ src.cost z) : d * x ≤ src.precision * src.cost z := by
    have cancel : G.sourcePrecision * requested = d := by
      dsimp only [requested]
      field_simp [G.sourcePrecision_positive.ne']
    calc
      d * x = G.sourcePrecision * (requested * x) := by rw [← mul_assoc, cancel]
      _ ≤ G.sourcePrecision * src.cost z := mul_le_mul_of_nonneg_left cost G.sourcePrecision_positive.le
      _ ≤ src.precision * src.cost z := mul_le_mul_of_nonneg_right (G.source_precision i sign q) cost0
  have fromBaseline (baseline : baselineRequest * x ≤ src.mechanism.baseline sign (A.test i) z) :
      d * x ≤ src.precision * src.cost z := by
    have nonneg : 0 ≤ src.mechanism.baseline sign (A.test i) z :=
      (mul_nonneg baselineRequest0.le x0).trans baseline
    apply fromLarge
    calc
      requested * x = G.sourcePrecision * (baselineRequest * x) := by
        dsimp only [baselineRequest]
        field_simp [G.sourcePrecision_positive.ne']
      _ ≤ G.sourcePrecision * src.mechanism.baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_left baseline G.sourcePrecision_positive.le
      _ ≤ src.costLower * src.mechanism.baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_right (G.source_cost i sign q) nonneg
      _ ≤ src.cost z := baseCost
  have fromJoin {c : ℝ} (c_ge : min (Real.exp (-ε)) small ≤ c)
      (baseline : c * x ≤ src.mechanism.baseline sign (A.test i) z)
      (physical : σ ≤ src.precision * src.costLower) : d * x ≤ src.precision * src.cost z := by
    have basenonneg : 0 ≤ src.mechanism.baseline sign (A.test i) z := by
      have c0 := (le_min (Real.exp_pos (-ε)).le smallPos.le).trans c_ge
      exact (mul_nonneg c0 x0).trans baseline
    calc
      d * x ≤ σ * (c * x) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c_ge σ0.le) x0
      _ ≤ σ * src.mechanism.baseline sign (A.test i) z := mul_le_mul_of_nonneg_left baseline σ0.le
      _ ≤ (src.precision * src.costLower) * src.mechanism.baseline sign (A.test i) z :=
        mul_le_mul_of_nonneg_right physical basenonneg
      _ ≤ src.precision * src.cost z := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left baseCost src.precision_positive.le
  cases mechanism : src.mechanism with
  | join j hj =>
    have prev : j ≤ previousLevel p hp := by
      have bound := (G.packet i sign).sourceBand_le q
      change j.val ≤ p.val - 1
      change j.val < ((G.packet i sign).sourceBand q).val at hj
      change ((G.packet i sign).sourceBand q).val ≤ p.val at bound
      omega
    have baseline := joinBase i sign hp q j hj z hin start readyJ margin (Mj_le.trans slope) height active
    rcases prev.lt_or_eq with before | same
    · rw [if_pos before] at baseline
      apply fromBaseline
      rw [mechanism]
      change _ ≤ (A.test i).path.joinCost j z.re
      calc
        _ = olderFactor * (Real.exp (-ε) * x) := by
          dsimp only [olderFactor]
          field_simp [Real.exp_ne_zero (-ε)]
        _ ≤ _ := baseline
    · rw [if_neg (not_lt.mpr same.ge), one_mul] at baseline
      apply fromJoin (min_le_left _ _)
      · rw [mechanism]
        exact baseline
      · apply paid i sign hp q z active
        change src.mechanism.joinIndex = some (previousLevel p hp)
        rw [mechanism, SourceMechanism.joinIndex, same]
  | cutoff rule r hrj hr hbefore cosine later =>
    obtain ⟨child, _, coefficient, before⟩ := F.leading r hr
    by_cases soon : child < p
    · exact fromLarge (earlyCost i sign hp q rule r hrj hr hbefore cosine later mechanism
        child coefficient before soon z hz hin start readyE margin (Me_le.trans slope) height active)
    · have hpchild := le_of_not_gt soon
      by_cases smallRef : (A.test i).path.referenceLog r z.re ≤
          Real.rpow ((A.test i).path.referenceLog (previousLevel p hp) z.re) ((3 : ℝ) / 2)
      · have baseline : baselineRequest * x ≤ src.mechanism.baseline sign (A.test i) z := by
          rw [mechanism]
          simpa only [x, precedingProxyCost, mul_div_assoc] using smallBase i sign hp q rule r hrj hr hbefore
            cosine later mechanism child coefficient before hpchild z hz hin start readyS margin
            (Ms_le.trans slope) height smallRef active
        exact fromBaseline baseline
      · exact fromLarge (largeCost i sign hp q rule r hrj hr hbefore cosine later mechanism
          child coefficient before hpchild z hz hin start ready margin (Ml_le.trans slope) height
          (lt_of_not_ge smallRef) active)

/-- A fixed gluing precision gives a measured cost at every actual source of the preceding rectangle. -/
theorem exists_preceding_proxy_measured_cost_clockWithin_of_joinFloor
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : JoinSourceFloor G σ) :
    ∃ (d : ℝ), d = σ * min (Real.exp (-ε)) (smallReferenceCost 1 elow * Real.exp (-ε)) ∧ 0 < d ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧ M = sourceCostSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        d * precedingProxyCost B hp i z ≤
          ((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z :=
  exists_preceding_proxy_measured_cost_clockWithin_of_precedingJoinFloor Q B base clock proxyClock qClock
    hW hε hεW σ0 elow0 angles (fun i sign _ q z active => paid i sign q z active _)

/-- A fixed lower rate on the critical sources gives a fixed measured
cost at every actual source of the preceding rectangle. -/
theorem exists_preceding_proxy_measured_cost_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G hp i sign q z →
      σ ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower) :
    ∃ (d : ℝ), d = σ * min (Real.exp (-ε)) (smallReferenceCost 1 elow * Real.exp (-ε)) ∧ 0 < d ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧ M = sourceCostSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        d * precedingProxyCost B hp i z ≤
          ((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z :=
  exists_preceding_proxy_measured_cost_clockWithin_of_joinFloor Q B base clock proxyClock qClock
    hW hε hεW σ0 elow0 angles (rectangleCritical_joinSourceFloor paid)

/-- The measured source costs give a positive rectangle amplitude fixed
by the prescribed product floor and angle. -/
theorem exists_preceding_rectangle_paid_measured_sources_clockWithin_of_precedingJoinFloor
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : PrecedingJoinSourceFloor G σ) :
    ∃ (a : ℝ), a = measuredRectangleAmplitude σ elow ε ∧ 0 < a ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = max (sourceCostSlope m W ε) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (t u₀ κ : ℝ) (z : ℂ),
        (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
        let weight := stripWeight κ (X₀ - 1)
          (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)
        X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
        (((G.packet i sign).source q).value z ≠ 0 →
          weight.re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤ G.commonBound := by
  obtain ⟨d, d_eq, d0, costFar, Mc, costClock, McEq, Mc0, Mc64, ready0, measured⟩ :=
    exists_preceding_proxy_measured_cost_clockWithin_of_precedingJoinFloor Q B base clock proxyClock qClock hW hε hεW σ0 elow0 angles paid
  obtain ⟨geometryFar, Mg, geometryClock, MgEq, _, _, readyCost, geometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q costFar costClock proxyClock hW hε hεW
  obtain ⟨far, farClock, readyGeometry, transport⟩ :=
    exists_coupled_rectangle_rate_transport_threshold_clockWithin geometryFar geometryClock (η := (1 : ℝ) / 4) (by norm_num)
  let slack := (1 : ℝ) / 4 * (2 + 0 + ε)
  let a := d / Real.exp (1 + slack)
  let M := max Mc Mg
  refine ⟨a, by rw [show a = d / Real.exp (1 + slack) from rfl, d_eq]; rfl, div_pos d0 (Real.exp_pos _),
    far, M, farClock, by rw [show M = max Mc Mg from rfl, McEq, MgEq], Mc0.trans_le (le_max_left _ _), Mc64.trans (le_max_left _ _), ?_, ?_⟩
  · intro i u h
    exact ready0 i u (readyCost i u (readyGeometry i u h))
  intro i sign hp q t u₀ κ z ht readyT htu₀ htz hκ hκsmall hz tube start ready margin slope height
  dsimp only
  intro hx
  have atGeometry := readyGeometry i z.re ready
  have coord := geometry i hp z tube start atGeometry margin ((le_max_right _ _).trans slope) height
  have error : |(A.test i).path.referenceLog (previousLevel p hp) z.re -
      (B.logarithm i (previousLevel p hp) z).re| ≤ ε := by
    rw [abs_sub_comm]
    exact coord.2.1
  have rate := rate_pos_of_proxy_mem B (previousLevel p hp) ⟨sign, hz⟩
  have rate₀ : 0 < (A.test i).path.rate (previousLevel p hp) u₀ :=
    (A.test i).geometry.rates_positive true (previousLevel p hp) u₀
      ((far.room_ready i t ht readyT true (previousLevel p hp)).trans_le htu₀)
  have comparison := transport i t ht readyT (previousLevel p hp) u₀ z.re
    ((A.test i).path.referenceLog (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) z).re 0 ε htu₀ htz hx (by simp) error
  have payment (active : ((G.packet i sign).source q).value z ≠ 0) :=
    stripWeight_re_le_of_measured_cost hκ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by linarith)
      d0 rate₀ rate hx comparison
      (measured i sign hp q z hz tube start (readyCost i z.re atGeometry) margin
        ((le_max_left _ _).trans slope) height active)
  let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
  let weight (w : ℂ) := stripWeight κ (X₀ - 1)
    (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
    (B.logarithm i (previousLevel p hp) w)
  exact ⟨payment, norm_exp_weight_mul_proxy_source_le_of_local_payment (weight := weight) (q := q) B hz payment⟩


/-- The measured source costs give a positive rectangle amplitude fixed
by the prescribed product floor and angle. -/
theorem exists_preceding_rectangle_paid_measured_sources_clockWithin_of_joinFloor
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : JoinSourceFloor G σ) :
    ∃ (a : ℝ), a = measuredRectangleAmplitude σ elow ε ∧ 0 < a ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = max (sourceCostSlope m W ε) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (t u₀ κ : ℝ) (z : ℂ),
        (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
        let weight := stripWeight κ (X₀ - 1)
          (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)
        X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
        (((G.packet i sign).source q).value z ≠ 0 →
          weight.re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤ G.commonBound :=
  exists_preceding_rectangle_paid_measured_sources_clockWithin_of_precedingJoinFloor Q B base clock proxyClock qClock
    hW hε hεW σ0 elow0 angles (fun i sign _ q z active => paid i sign q z active _)

/-- The measured source costs give a positive rectangle amplitude fixed
by the prescribed product floor and angle. -/
theorem exists_preceding_rectangle_paid_measured_sources_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (qClock : ClockValuesAtMost Q.far.threshold v)
    {W ε σ elow : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W)
    (σ0 : 0 < σ) (elow0 : 0 < elow) (angles : ∀ i j, j < p → elow ≤ (A.test i).geometry.epsilon j)
    (paid : ∀ i sign (hp : 0 < p.val) q z, ((G.packet i sign).source q).value z ≠ 0 →
      CriticalRectangleSource G hp i sign q z →
      σ ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower) :
    ∃ (a : ℝ), a = measuredRectangleAmplitude σ elow ε ∧ 0 < a ∧
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = max (sourceCostSlope m W ε) (admissibleTubeSlope m W ε) ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (t u₀ κ : ℝ) (z : ℂ),
        (A.test i).geometry.commonStart < t → far.threshold.Ready (A.test i).path t →
        t ≤ u₀ → t ≤ z.re → 0 ≤ κ → κ ≤ 3 / 4 →
        z ∈ coupledDomain (B.narrowing i).geometry sign p →
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        let X₀ := (A.test i).path.referenceLog (previousLevel p hp) u₀
        let weight := stripWeight κ (X₀ - 1)
          (a * Real.exp X₀ / (A.test i).path.rate (previousLevel p hp) u₀)
          (B.logarithm i (previousLevel p hp) z)
        X₀ - 1 ≤ (B.logarithm i (previousLevel p hp) z).re →
        (((G.packet i sign).source q).value z ≠ 0 →
          weight.re ≤ ((G.packet i sign).source q).precision / 2 * ((G.packet i sign).source q).cost z) ∧
        ‖Complex.exp weight * ((G.packet i sign).source q).value z‖ ≤ G.commonBound :=
  exists_preceding_rectangle_paid_measured_sources_clockWithin_of_joinFloor Q B base clock proxyClock qClock
    hW hε hεW σ0 elow0 angles (rectangleCritical_joinSourceFloor paid)

#print axioms exists_preceding_proxy_measured_cost_clockWithin_of_precedingJoinFloor
#print axioms exists_preceding_rectangle_paid_measured_sources_clockWithin_of_precedingJoinFloor
#print axioms exists_preceding_proxy_measured_cost_clockWithin_of_joinFloor
#print axioms exists_preceding_rectangle_paid_measured_sources_clockWithin_of_joinFloor
#print axioms exists_preceding_proxy_measured_cost_clockWithin
#print axioms exists_preceding_rectangle_paid_measured_sources_clockWithin

end Hilbert16.CleanRoom
