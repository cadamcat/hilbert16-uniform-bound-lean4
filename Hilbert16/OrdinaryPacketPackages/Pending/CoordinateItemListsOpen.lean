import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceListsOpen
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Sketch. Mirror `coordinateItemLists_nhds` with `IsOpen`: the base lists by `ItemDomainLists.baseTransition_open`,
`baseLabel_open`, `baseUse_open` (Blueprint/FlagCalculus/DemandItemFits.lean), the source lists by the
laws of `coordinateSourceLists C` (`transition_open`, `use_open`).
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem coordinateItemLists_open (C : PacketCore Tag F n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ coordinateTransitionLists C t → IsOpen U) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ coordinateLabelLists C x → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateUseLists C u → IsOpen U) := by
  refine ⟨?_, ItemDomainLists.baseLabel_open C (coordinateSourceLists C),
    ItemDomainLists.baseUse_open C (coordinateSourceLists C)⟩
  intro t U hU
  unfold coordinateTransitionLists at hU
  rcases List.mem_append.mp hU with h | h
  · exact ItemDomainLists.baseTransition_open C (coordinateSourceLists C) t U h
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hu with h' | h'
    · exact ItemDomainLists.baseUse_open C ItemDomainLists.empty u U h'
    · exact ItemDomainLists.baseLabel_open C ItemDomainLists.empty (u.sign, u.label) U h'

end Hilbert16.OrdinaryPacketPackages
