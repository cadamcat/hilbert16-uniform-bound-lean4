import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryTargets
import Hilbert16.ChartRoomContinuation.InitialWeightedChildren
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-! # Common numerical comparisons for retaining the entering collars -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open scoped Topology

/-- A fixed chart family admits one numerical threshold for the weighted
child estimates, the old geometry error, and the good-collar budget.
Source: `02-flags.tex:581–619,735–760`, `03-separation.tex:91–112`, `04-calculus.tex:795–812`. -/
theorem initialEntryThreshold_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}
    (E : FlagChartExtension C) (A : ControlledPacketTests F b R ι) (rooms : FixedChartRooms E A.test)
    (first : Fin m) (q : ℕ) (L : ℝ) {η : ℝ} (ηPositive : 0 < η) :
    ∃ (K θ : ℝ) (threshold : RateThreshold m),
      0 ≤ K ∧ 0 < θ ∧ (∀ i j, θ ≤ (A.test i).geometry.epsilon j) ∧ familyGate A threshold ∧
      ∀ i u, (A.test i).workingAnchor ≤ u → threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        (∀ l, 1 ≤ (A.test i).path.rate l u) ∧
        (∀ j, j ∉ range F.freeNode →
          ∑ l, |F.coefficient j l| * (Real.exp ((A.test i).path.referenceLog l u) * (A.test i).path.rate l u) ≤
            K * (A.test i).path.rate j u) ∧
        ∀ j, (2 * A.commonBound * (2 * (1 + Real.exp 1 * K) ^ m * L) * 6 ^ q) / θ ≤
          (A.test i).path.rate j u ∧ 6 / (A.test i).path.rate j u ≤ η := by
  obtain ⟨K, child, nonnegative, childShapes, childBound⟩ := initialWeightedChildren_exists A
  obtain ⟨θ, anglePositive, angles⟩ := fixed_chart_angle_floor E A rooms
  obtain ⟨start, errorBound⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨far, farShapes, startReady⟩ := far_start_threshold A first start
  let cost := (2 * A.commonBound * (2 * (1 + Real.exp 1 * K) ^ m * L) * 6 ^ q) / θ
  let level := max cost (6 / η)
  let speeds : List (RateExpression m × ℝ) :=
    (Finset.univ : Finset (Fin m)).toList.map fun j => (.speed j, level)
  let threshold : RateThreshold m := ⟨(child.comparisons ++ speeds) ++ far.comparisons⟩
  refine ⟨K, θ, threshold, nonnegative, anglePositive, angles, ?_, ?_⟩
  · intro e mem
    rcases List.mem_append.mp mem with inside | farMem
    · rcases List.mem_append.mp inside with childMem | speedMem
      · exact childShapes e childMem
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp speedMem
        obtain ⟨t, ht, he⟩ := A.speed_comparisons j
        exact ⟨t, ht, he.symm⟩
    · exact farShapes e farMem
  · intro i u anchor ready
    let T := A.test i
    have late : T.geometry.commonStart < u := T.commonStart_lt_workingAnchor.trans_le anchor
    have farReady : far.Ready T.path u :=
      fun e mem => ready e (List.mem_append_right _ mem)
    have childReady : child.Ready T.path u :=
      fun e mem => ready e (List.mem_append_left _ (List.mem_append_left _ mem))
    have error := (A.geometry_error_bound i u (T.cut_lt_of_commonStart_lt late).le).trans
      (errorBound u (startReady i u anchor farReady)).le
    obtain ⟨rates, weighted⟩ := childBound i u late childReady
    refine ⟨error, rates, weighted, fun j => ?_⟩
    have mem : (RateExpression.speed j, level) ∈ speeds :=
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have speed : level ≤ T.path.rate j u :=
      ready _ (List.mem_append_left _ (List.mem_append_right _ mem))
    refine ⟨(le_max_left _ _).trans speed, ?_⟩
    have ratePositive := zero_lt_one.trans_le (rates j)
    have bound := (div_le_iff₀ ηPositive).mp ((le_max_right _ _).trans speed)
    exact (div_le_iff₀ ratePositive).mpr (by simpa only [mul_comm] using bound)

#print axioms initialEntryThreshold_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
