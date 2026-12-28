import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Systems
/-! # Growth extensions retain the words of a later join -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Compose refinement with laterWordRequestJoin_refines_right. All numerical
controls are those of the right request. Its derivative words are included
in the joined union, so compose the given derivative inclusion with the right
union inclusion; no equality of the joined derivative lists is needed.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–109,288–304,356–402. -/
theorem PacketRequest.GrowthExtension.laterWordTarget {m n k : ℕ} {b : Space n}
    (Q : PacketRequest m n k b) {L R : PacketRequest m n k b}
    (h : L.GrowthExtension R) : L.GrowthExtension (laterWordRequestJoin Q R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.refines.trans (laterWordRequestJoin_refines_right Q R)
  · exact (laterWordRequestJoin_retainedJoins Q R).trans h.retainedJoins
  · exact h.derivatives.trans Finset.subset_union_right
  · exact h.maximumJoinEpsilon
  · exact h.normalizations
  · exact h.jetOrder
  · exact h.taylorOrder
  · exact h.backstep
  · exact h.angularBufferPowers
  · exact h.safeIntervalLength
  · exact h.collarWindowConstant

end Hilbert16.Blueprint
