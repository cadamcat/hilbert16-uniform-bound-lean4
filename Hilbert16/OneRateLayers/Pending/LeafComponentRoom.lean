import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-!
# The connected terminal coefficient room
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. The intersection of two finite intersections, over the domain uses (`List.finite_toSet`,
`Set.Finite.isOpen_biInter`) and over the label pairs (`isOpen_biInter_finset`), of `univ` or connected
components in an open set of the locally connected space `ComplexSpace n` (`IsOpen.connectedComponentIn`, the
domain is open by `OrdinaryCoefficient.domain_open`, `IsOpen.inter`); membership of the germ point in each
factor: `Set.mem_iInter₂`, `mem_connectedComponentIn` from `contains_germ` and `hb`. -/
/-- The connected terminal coefficient room in an open set containing the germ point is an open neighbourhood of it. -/
theorem leafComponentRoom_open_mem (A : PacketAtlas Tag F n b) (W : PacketRequest m n k b)
    {U : Set (ComplexSpace n)} (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    IsOpen (leafComponentRoom A W U) ∧ (fun j => (b j : ℂ)) ∈ leafComponentRoom A W U := by
  refine ⟨?_, ?_⟩
  · unfold leafComponentRoom
    refine (W.domainUses.finite_toSet.isOpen_biInter fun u _ => ?_).inter
      (isOpen_biInter_finset fun l _ => ?_)
    · split
      · exact ((A.coefficient _ _).domain_open.inter hU).connectedComponentIn
      · exact isOpen_univ
    · split
      · exact ((A.coefficient _ _).domain_open.inter hU).connectedComponentIn
      · exact isOpen_univ
  · unfold leafComponentRoom
    refine ⟨?_, ?_⟩
    · rw [Set.mem_iInter₂]
      intro u _
      split_ifs with h
      · exact mem_connectedComponentIn ⟨(A.coefficient _ _).contains_germ, hb⟩
      · exact Set.mem_univ _
    · rw [Set.mem_iInter₂]
      intro l _
      split_ifs with h
      · exact mem_connectedComponentIn ⟨(A.coefficient _ _).contains_germ, hb⟩
      · exact Set.mem_univ _

end Hilbert16.OneRateLayers
