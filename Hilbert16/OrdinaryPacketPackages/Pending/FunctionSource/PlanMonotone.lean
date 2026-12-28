import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceRadiusAnti
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Monotonicity of finite ordinary function source plans -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Adding finite items can only decrease the fitted argument radius. -/
theorem Input.sourceRadius_anti (I : Input n b) (P : RealPacketField Tag F n b)
    {R R' : PacketRequest m n k b} (h : R.Refines R') :
    I.sourceRadius P R' ≤ I.sourceRadius P R :=
  min_le_min (coordinateSourceRadius_anti P.core h) le_rfl

/-- Every refinement of the source plan has its closed larger room inside
the holomorphic argument domain. -/
theorem Input.preplan_closure (I : Input n b) (P : RealPacketField Tag F n b)
    {R O : PacketRequest m n k b} (hO : (I.preplan P R).working.Refines O) :
    closure O.ordinary.larger ⊆ I.domain := by
  have hsub : O.ordinary.larger ⊆
      Metric.ball (fun j => (b j : ℂ)) (2 * I.radius) := by
    intro z hz
    have h := hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hz
    exact Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) h.2
  exact ((closure_mono hsub).trans Metric.closure_ball_subset_closedBall).trans
    I.closedBall_subset

private theorem preplan_domainUses_subset (P : RealPacketField Tag F n b) (I : Input n b)
    {R R' : PacketRequest m n k b} (h : R.Refines R') :
    ∀ u ∈ (I.preplan P R).working.domainUses,
      u ∈ (I.preplan P R').working.domainUses := by
  intro u hu
  apply (mem_buildInitialSourcePlan_domainUses (I.core P) R' u).mpr
  rcases (mem_buildInitialSourcePlan_domainUses (I.core P) R u).mp hu with
      (asked | band) | zero | ⟨t, transition, used⟩
  · exact Or.inl (Or.inl (h.2.2.2.1 _ asked))
  · obtain ⟨x, hx, useOfLabel⟩ := List.mem_flatMap.mp band
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr
      (h.1 (Finset.mem_toList.mp hx)), useOfLabel⟩))
  · exact Or.inr (Or.inl zero)
  · exact Or.inr (Or.inr ⟨t, h.2.2.2.2.2.2.1 _ transition, used⟩)

private theorem preplan_labels_subset (P : RealPacketField Tag F n b) (I : Input n b)
    {R R' : PacketRequest m n k b} (h : R.Refines R') :
    (I.preplan P R).working.labels ⊆ (I.preplan P R').working.labels := by
  intro x hx
  apply (mem_buildInitialSourcePlan_labels (I.core P) R' x).mpr
  rcases (mem_buildInitialSourcePlan_labels (I.core P) R x).mp hx with
      (listed | zero) | ⟨t, transition, parent⟩
  · exact Or.inl (Or.inl (h.1 listed))
  · exact Or.inl (Or.inr zero)
  · exact Or.inr ⟨t, h.2.2.2.2.2.2.1 _ transition, parent⟩

private theorem preplan_smaller_subset (P : RealPacketField Tag F n b) (I : Input n b)
    {R R' : PacketRequest m n k b} (h : R.Refines R') :
    (I.preplan P R').working.ordinary.smaller ⊆
      (I.preplan P R).working.ordinary.smaller := by
  have hfloor := sourceFloor_mono (I.core P) h.2.2.2.2.2.2.2.2.2.2.2.1
  have hradius := I.sourceRadius_anti P h
  intro z hz
  exact ⟨hfloor.1 hz.1, Metric.ball_subset_ball hradius hz.2⟩

private theorem preplan_larger_subset (P : RealPacketField Tag F n b) (I : Input n b)
    {R R' : PacketRequest m n k b} (h : R.Refines R') :
    (I.preplan P R').working.ordinary.larger ⊆
      (I.preplan P R).working.ordinary.larger := by
  have hfloor := sourceFloor_mono (I.core P) h.2.2.2.2.2.2.2.2.2.2.2.1
  have hradius : 2 * I.sourceRadius P R' ≤ 2 * I.sourceRadius P R := by
    linarith [I.sourceRadius_anti P h]
  intro z hz
  exact ⟨hfloor.2 hz.1, Metric.ball_subset_ball hradius hz.2⟩

theorem Input.preplan_refines_mono (I : Input n b) (P : RealPacketField Tag F n b)
    {R R' : PacketRequest m n k b} (h : R.Refines R') :
    (I.preplan P R).working.Refines (I.preplan P R').working := by
  have h_orig := h
  rcases h with ⟨h_labels, h_retainedJoins, h_derivatives, h_domainUses,
    h_minSideWeight, h_maxJoinEps, h_transitions, h_normalizations,
    h_jetOrder, h_taylorOrder, h_backstep, h_smaller, h_larger, h_reqs⟩
  refine ⟨preplan_labels_subset P I h_orig,
    h_retainedJoins,
    h_derivatives,
    preplan_domainUses_subset P I h_orig,
    h_minSideWeight,
    h_maxJoinEps,
    h_transitions,
    h_normalizations,
    h_jetOrder,
    h_taylorOrder,
    h_backstep,
    preplan_smaller_subset P I h_orig,
    preplan_larger_subset P I h_orig,
    h_reqs⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
