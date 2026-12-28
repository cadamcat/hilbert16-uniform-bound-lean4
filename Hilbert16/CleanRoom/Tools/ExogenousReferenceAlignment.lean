import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Exogenous values and reference-record accuracy at a completed hit

The layout preserves the position of each exogenous input. If it
also keeps the prescribed reference value, the original exact hit
and record accuracy give the full power accuracy of the independent
inputs at the selected center. Source: `05-elimination.tex:84–98,383–401,636–673,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)

/-- The full independent vector at the completed hit differs from
the fixed reference by no more than the power error of the records. -/
theorem input_error_of_exogenous_kept (hits : C.Hits) (kept : L.ExogenousAnchorsKept)
    {ρ : ℕ → ℝ} {accuracy : ℕ}
    (error : L.RecordError ρ (fun a j => I.anchors.point (I.indexAt E C.earlier a) (L.records j)) accuracy)
    (positive : ∀ᶠ a in atTop, 0 ≤ ρ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (C.atStart (E.anchors.point a)) (I.anchors.point (I.indexAt E C.earlier a)) ≤ K * ρ a^accuracy := by
  obtain ⟨K,hK,record⟩ := error
  refine ⟨K,hK,?_⟩
  filter_upwards [(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually C.initial.project_anchors,
    kept,record,positive] with a start exo rec pos
  let x := C.atStart (E.anchors.point a)
  let y := I.anchors.point (I.indexAt E C.earlier a)
  have retained : C.retention.project x = C.retention.project y := (hits.exact_hit a).trans start.symm
  apply (dist_pi_le_iff (mul_nonneg hK.le (pow_nonneg pos _))).mpr
  intro i
  by_cases old : i ∈ range C.retention.position
  · obtain ⟨j,rfl⟩ := old
    have same := congrFun retained j
    rw [C.retention.project_eq] at same
    simp only [coordinateSelector_apply] at same
    rw [show (C.atStart (E.anchors.point a)) (C.retention.position j) =
      (I.anchors.point (I.indexAt E C.earlier a)) (C.retention.position j) from same,dist_self]
    exact mul_nonneg hK.le (pow_nonneg pos _)
  · rcases (L.added i).mpr old with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have h := norm_le_pi_norm (L.record (E.anchors.point a) -
        (fun j => I.anchors.point (I.indexAt E C.earlier a) (L.records j))) j
      rw [Real.dist_eq]
      have bound : |(C.atStart (E.anchors.point a)) (L.records j) -
          (I.anchors.point (I.indexAt E C.earlier a)) (L.records j)| ≤
          ‖L.record (E.anchors.point a) -
            (fun j => I.anchors.point (I.indexAt E C.earlier a) (L.records j))‖ := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply,Layout.record] using h
      exact bound.trans rec
    · rw [exo j,dist_self]
      exact mul_nonneg hK.le (pow_nonneg pos _)

#print axioms input_error_of_exogenous_kept

end Hilbert16.CleanRoom.Layout
