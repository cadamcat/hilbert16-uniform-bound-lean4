import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Sketch. Mirror `coordinateSourceLists_nhds` (Pending/CoordinateSourceListsNhds.lean) with `IsOpen`: key
domains split into `baseUse C empty` / `baseLabel C empty` (`ItemDomainLists.baseUse_open`,
`baseLabel_open`, Blueprint/FlagCalculus/DemandItemFits.lean); the key balls by `Metric.isOpen_ball`.
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
private theorem coordinateKeyDomains_open (C : PacketCore Tag F n b)
    (y : PacketDomainUse m) (U : Set (ComplexSpace n))
    (hU : U ∈ coordinateKeyDomains C y) :
    IsOpen U := by
  simp only [coordinateKeyDomains, List.mem_flatMap] at hU
  rcases hU with ⟨y', -, hy'⟩
  simp only [coordinateUseCutDomains, List.mem_append] at hy'
  rcases hy' with hy' | hy'
  · exact ItemDomainLists.baseUse_open C ItemDomainLists.empty y' U hy'
  · exact ItemDomainLists.baseLabel_open C ItemDomainLists.empty (y'.sign, y'.label) U hy'

/-- Every listed domain is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem coordinateSourceLists_open (C : PacketCore Tag F n b) :
    (∀ (y : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateKeyDomains C y → IsOpen U) ∧
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ coordinateSourceTransitionList C t → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateSourceUseList C u → IsOpen U) := by
  have hkey : ∀ (y : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateKeyDomains C y → IsOpen U :=
    coordinateKeyDomains_open C
  refine ⟨hkey, fun t U hU => ?_, fun u U hU => ?_⟩
  · simp only [coordinateSourceTransitionList, List.mem_flatMap, List.mem_append,
      List.mem_singleton] at hU
    rcases hU with ⟨y, -, hU | rfl⟩
    · exact hkey y U hU
    · exact Metric.isOpen_ball
  · simp only [coordinateSourceUseList, List.mem_append, List.mem_singleton] at hU
    rcases hU with hU | rfl
    · exact hkey u U hU
    · exact Metric.isOpen_ball

end Hilbert16.OrdinaryPacketPackages
