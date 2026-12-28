import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Unions of finite requests

Two finite requests have a canonical common refinement: the unions of their
finite demands, the stronger of their numerical controls and the intersection of
their ordinary rooms. Requests with the same controls as a third keep them.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–109.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The intersection of two ordinary rooms around the same germ. -/
def roomInter (X Y : OrdinaryRoom n b) : OrdinaryRoom n b where
  smaller := X.smaller ∩ Y.smaller
  larger := X.larger ∩ Y.larger
  smaller_open := X.smaller_open.inter Y.smaller_open
  larger_open := X.larger_open.inter Y.larger_open
  smaller_convex := X.smaller_convex.inter Y.smaller_convex
  larger_convex := X.larger_convex.inter Y.larger_convex
  contains_germ := ⟨X.contains_germ, Y.contains_germ⟩
  compact_closure := X.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  larger_compact_closure := X.larger_compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)
  closure_inside := fun x hx =>
    ⟨X.closure_inside (closure_mono Set.inter_subset_left hx),
      Y.closure_inside (closure_mono Set.inter_subset_right hx)⟩
  slack := min X.slack Y.slack
  slack_positive := lt_min X.slack_positive Y.slack_positive
  slack_ball := fun x hx =>
    Set.subset_inter
      ((Metric.ball_subset_ball (min_le_left _ _)).trans
        (X.slack_ball x (closure_mono Set.inter_subset_left hx)))
      ((Metric.ball_subset_ball (min_le_right _ _)).trans
        (Y.slack_ball x (closure_mono Set.inter_subset_right hx)))

open Classical in
/-- The union of two finite requests. -/
def unionReq (X Y : PacketRequest m n k b) : PacketRequest m n k b where
  labels := X.labels ∪ Y.labels
  retainedJoins := X.retainedJoins ∪ Y.retainedJoins
  domainUses := X.domainUses ++ Y.domainUses
  minimumSideWeight := max X.minimumSideWeight Y.minimumSideWeight
  minimumSideWeight_positive := lt_max_of_lt_left X.minimumSideWeight_positive
  maximumJoinEpsilon := fun j => min (X.maximumJoinEpsilon j) (Y.maximumJoinEpsilon j)
  maximumJoinEpsilon_positive := fun j =>
    lt_min (X.maximumJoinEpsilon_positive j) (Y.maximumJoinEpsilon_positive j)
  derivatives := X.derivatives ∪ Y.derivatives
  derivatives_sublist := X.derivatives_sublist.union Y.derivatives_sublist
  transitions := X.transitions ++ Y.transitions
  normalizations := X.normalizations ∪ Y.normalizations
  jetOrder := max X.jetOrder Y.jetOrder
  taylorOrder := max X.taylorOrder Y.taylorOrder
  backstep := max X.backstep Y.backstep
  backstep_positive := lt_max_of_lt_left X.backstep_positive
  angularBufferPowers := X.angularBufferPowers
  safeIntervalLength := min X.safeIntervalLength Y.safeIntervalLength
  safeIntervalLength_positive := lt_min X.safeIntervalLength_positive Y.safeIntervalLength_positive
  collarWindowConstant := max X.collarWindowConstant Y.collarWindowConstant
  collarWindowConstant_positive := lt_max_of_lt_left X.collarWindowConstant_positive
  ordinary := roomInter X.ordinary Y.ordinary
  ordinaryDomainRequirements := X.ordinaryDomainRequirements ++ Y.ordinaryDomainRequirements

open Classical in
theorem unionReq_refines_left (X Y : PacketRequest m n k b) : X.Refines (unionReq X Y) :=
  ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left,
    fun _ hu => List.mem_append_left _ hu, le_max_left _ _, fun _ => min_le_left _ _,
    fun _ ht => List.mem_append_left _ ht, Finset.subset_union_left, le_max_left _ _,
    le_max_left _ _, le_max_left _ _, Set.inter_subset_left, Set.inter_subset_left,
    fun _ hU => List.mem_append_left _ hU⟩

open Classical in
theorem unionReq_refines_right (X Y : PacketRequest m n k b) : Y.Refines (unionReq X Y) :=
  ⟨Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right,
    fun _ hu => List.mem_append_right _ hu, le_max_right _ _, fun _ => min_le_right _ _,
    fun _ ht => List.mem_append_right _ ht, Finset.subset_union_right, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, Set.inter_subset_right, Set.inter_subset_right,
    fun _ hU => List.mem_append_right _ hU⟩

open Classical in
/-- Two loose preparations of the same request have a loose union. -/
theorem unionReq_loose {X Y R : PacketRequest m n k b} (hX : RequestControlsLoose X R)
    (hY : RequestControlsLoose Y R) : RequestControlsLoose (unionReq X Y) R where
  retainedJoins := by
    show X.retainedJoins ∪ Y.retainedJoins = R.retainedJoins
    rw [hX.retainedJoins, hY.retainedJoins, Finset.union_self]
  derivatives := hX.derivatives.trans Finset.subset_union_left
  minimumSideWeight := by
    show max X.minimumSideWeight Y.minimumSideWeight = R.minimumSideWeight
    rw [hX.minimumSideWeight, hY.minimumSideWeight, max_self]
  maximumJoinEpsilon := by
    show (fun j => min (X.maximumJoinEpsilon j) (Y.maximumJoinEpsilon j)) = R.maximumJoinEpsilon
    rw [hX.maximumJoinEpsilon, hY.maximumJoinEpsilon]
    funext j
    exact min_self _
  normalizations := by
    show X.normalizations ∪ Y.normalizations = R.normalizations
    rw [hX.normalizations, hY.normalizations, Finset.union_self]
  jetOrder := hX.jetOrder.trans (le_max_left _ _)
  taylorOrder := hX.taylorOrder.trans (le_max_left _ _)
  backstep := by
    show max X.backstep Y.backstep = R.backstep
    rw [hX.backstep, hY.backstep, max_self]
  angularBufferPowers := hX.angularBufferPowers
  safeIntervalLength := by
    show min X.safeIntervalLength Y.safeIntervalLength = R.safeIntervalLength
    rw [hX.safeIntervalLength, hY.safeIntervalLength, min_self]
  collarWindowConstant := by
    show max X.collarWindowConstant Y.collarWindowConstant = R.collarWindowConstant
    rw [hX.collarWindowConstant, hY.collarWindowConstant, max_self]

theorem unionReq_jetOrder (X Y : PacketRequest m n k b) :
    (unionReq X Y).jetOrder = max X.jetOrder Y.jetOrder := rfl

theorem unionReq_taylorOrder (X Y : PacketRequest m n k b) :
    (unionReq X Y).taylorOrder = max X.taylorOrder Y.taylorOrder := rfl

end Hilbert16.OwningSymbols
