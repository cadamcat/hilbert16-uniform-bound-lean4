import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.RetainedContours.Construction.Exponential
/-! # A common numerical allowance for the chart side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.RetainedContours
  Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open scoped Topology

/-- A common threshold bounds the original angular error and makes the
exponential in the side speed dominate the polynomial cost of the new
side width. Only original family comparisons are used.
Source `02-flags.tex:602–619,659–697`, `03-separation.tex:91–112`, and `04-calculus.tex:795–812`. -/
theorem initialOuterThreshold_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (first : Fin m) (C : ℝ) :
    ∃ threshold : RateThreshold m, familyGate A threshold ∧
      ∀ i u, (A.test i).workingAnchor ≤ u → threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 / 100 ∧
        ∀ j, 2 * C * (1 + (A.test i).path.referenceLog j u) ^ 8 ≤
          Real.exp ((A.test i).path.referenceLog j u) := by
  obtain ⟨floor, poly⟩ := eventually_atTop.mp (eventually_poly_le_exp (2 * C) 8)
  obtain ⟨start, errorBound⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  obtain ⟨far, farGate, farReady⟩ := far_start_threshold A first start
  let logs : List (RateExpression m × ℝ) :=
    (Finset.univ : Finset (Fin m)).toList.map fun j => (.logarithm j, floor)
  let threshold : RateThreshold m := ⟨logs ++ far.comparisons⟩
  refine ⟨threshold, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hlog | hfar
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlog
      obtain ⟨t, ht, shape⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, shape.symm⟩
    · exact farGate e hfar
  · intro i u anchor ready
    let T := A.test i
    have oldLate : T.geometry.commonStart < u := T.commonStart_lt_workingAnchor.trans_le anchor
    have farHere : far.Ready T.path u :=
      fun e he => ready e (List.mem_append_right _ he)
    have oldError := (A.geometry_error_bound i u (T.cut_lt_of_commonStart_lt oldLate).le).trans
      (errorBound u (farReady i u anchor farHere)).le
    refine ⟨oldError, fun j => ?_⟩
    have hlog : (RateExpression.logarithm j, floor) ∈ logs :=
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have level : floor ≤ T.path.referenceLog j u :=
      ready _ (List.mem_append_left _ hlog)
    exact poly _ level

#print axioms initialOuterThreshold_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
