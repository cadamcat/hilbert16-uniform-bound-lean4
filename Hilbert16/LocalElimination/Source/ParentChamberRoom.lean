import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.ParentChamberForward
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.FiniteAffineRooms
/-! # The maximal free room of a finite strict chamber -/

noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets Set Filter
open scoped Topology

/-- Free inputs satisfying all chamber inequalities on the same closed
ordinary room. Source: 02-flags.tex:197–259; 11-counting.tex:838–871. -/
def parentChamberFreeRoom {m n k : ℕ} {I : Type} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n))
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ) : Set (Space k) :=
  {v ∈ C.freeDomain | ∀ t ∈ O, ∀ i, lower i < f i (Fin.append t v)}

/-- The room defined by the finite strict inequalities is open when
they hold across a compact ordinary room. A tube neighborhood of
each free input preserves all inequalities simultaneously.
Source: 02-flags.tex:197–259; 11-counting.tex:838–871. -/
theorem isOpen_parentChamberFreeRoom {m n k : ℕ} {I : Type} [Fintype I]
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) {O : Set (Space n)}
    (compact : IsCompact O) (contained : O ⊆ C.ordinaryDomain)
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ)
    (continuous : ∀ i, ContinuousOn (f i) C.domain) :
    IsOpen (parentChamberFreeRoom C O f lower) := by
  let append : Space n × Space k → Space (n + k) := fun p => Fin.append p.1 p.2
  have appendContinuous : Continuous append := by
    apply continuous_pi
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simp only [append, Fin.append_left]
      exact (continuous_apply j : Continuous (fun t : Space n => t j)).comp continuous_fst
    · simp only [append, Fin.append_right]
      exact (continuous_apply j : Continuous (fun v : Space k => v j)).comp continuous_snd
  let W := append ⁻¹' (C.domain ∩ ⋂ i, C.domain ∩ (f i) ⁻¹' Ioi (lower i))
  have openC := realFlagCoordinates_domain_open C
  have openW : IsOpen W := (openC.inter (isOpen_iInter_of_finite fun i =>
    (continuous i).isOpen_inter_preimage openC isOpen_Ioi)).preimage appendContinuous
  rw [isOpen_iff_mem_nhds]
  intro v hv
  have tube : O ×ˢ ({v} : Set (Space k)) ⊆ W := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have eq : w = v := mem_singleton_iff.mp hw
    subst w
    have point : Fin.append t v ∈ C.domain :=
      ⟨by simpa only [Fin.append_left] using contained ht,
        by simpa only [Fin.append_right] using hv.1⟩
    exact ⟨point, mem_iInter.mpr fun i => ⟨point, hv.2 t ht i⟩⟩
  obtain ⟨U, V, _, openV, hU, hV, fit⟩ :=
    generalized_tube_lemma compact isCompact_singleton openW tube
  refine Filter.mem_of_superset ((C.free_open.inter openV).mem_nhds
    ⟨hv.1, hV (mem_singleton _)⟩) ?_
  intro w hw
  refine ⟨hw.1, fun t ht i => ?_⟩
  exact (mem_iInter.mp (fit (show (t, w) ∈ U ×ˢ V from ⟨hU ht, hw.2⟩)).2 i).2

/-- An exact maximal chamber room gives the forward test law of the
chart. Source: 02-flags.tex:197–259,288–336;
03-separation.tex:78–112. -/
theorem forwardFreeSet_of_maximalChamber {I : Type} [Fintype I]
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) {r : ℝ} (radius : 0 < r)
    (ordinary : Metric.closedBall b r ⊆ C.ordinaryDomain)
    (full : ∀ v : Space k, (∀ j, 0 < v j) → v ∈ C.freeDomain)
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ) (affine : ∀ i, FlagAffine C (f i))
    (tail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈
      parentChamberFreeRoom C (Metric.closedBall b r) f lower) :
    ForwardFreeSet F b (parentChamberFreeRoom C (Metric.closedBall b r) f lower) := by
  have prior : ForwardFreeSet F b C.freeDomain :=
    (Hilbert16.CleanRoom.farPathFree_positive F b).mono fun v hv => full v hv
  apply ForwardFreeSet.of_chamber C radius ordinary prior f lower affine
  · filter_upwards [tail] with q hq t ht i
    exact hq.2 t ht i
  · exact fun v hv holds => ⟨hv, holds⟩

end Hilbert16.LocalElimination
