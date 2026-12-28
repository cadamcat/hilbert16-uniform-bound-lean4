import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Apply `minRadius_anti`: every radius of the list of `R` is a radius of the list of
`R'`. The zero-prefix part is the same list. A requested use of `R` is one of `R'` (`h.2.2.2.1`) and
a requested transition of `R` one of `R'` (`h.2.2.2.2.2.2.1`); `List.mem_append`, `List.mem_map`
and `List.mem_flatMap` carry the membership with the same radius.
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- The source radius of a later request is at most that of the earlier one: the later request has
every key of the earlier one.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem coordinateSourceRadius_anti (C : PacketCore Tag F n b) {R R' : PacketRequest m n k b}
    (h : R.Refines R') : coordinateSourceRadius C R' ≤ coordinateSourceRadius C R := by
  unfold coordinateSourceRadius
  refine minRadius_anti fun r hr => ?_
  unfold coordinateSourceRadii at hr ⊢
  rcases List.mem_append.mp hr with prior | labels
  · apply List.mem_append_left
    rcases List.mem_append.mp prior with prior | transitions
    · apply List.mem_append_left
      rcases List.mem_append.mp prior with zero | requested
      · exact List.mem_append_left _ zero
      · obtain ⟨u, asked, rfl⟩ := List.mem_map.mp requested
        exact List.mem_append_right _ (List.mem_map.mpr ⟨u, h.2.2.2.1 u asked, rfl⟩)
    · obtain ⟨t, transition, used⟩ := List.mem_flatMap.mp transitions
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, h.2.2.2.2.2.2.1 t transition, used⟩)
  · obtain ⟨u, used, rfl⟩ := List.mem_map.mp labels
    obtain ⟨x, announced, band⟩ := List.mem_flatMap.mp used
    have still : u ∈ R'.mainBandUses :=
      List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr (h.1 (Finset.mem_toList.mp announced)), band⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨u, still, rfl⟩)

end Hilbert16.OrdinaryPacketPackages
