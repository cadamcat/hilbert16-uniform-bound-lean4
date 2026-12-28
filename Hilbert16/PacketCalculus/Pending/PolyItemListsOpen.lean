import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Sketch. Mirror `polyItemLists_nhds` (same directory) with `IsOpen`: base and input core lists by the
`PacketCore` openness laws, `polyTerminalCoefficient` domains by `OrdinaryCoefficient.domain_open`, the
kept balls by `keptBall_open`.
source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
constants: none. -/
/-- Every listed domain is open.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem polyItemLists_open (A : PacketTuple C s) (p : PacketPolynomial s) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ polyTransitionLists A p t → IsOpen U) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ polyLabelLists A p x → IsOpen U) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ polyUseLists A p u → IsOpen U) := by
  have hbaseTransition : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ polyBaseTransition A t → IsOpen U := by
    intro t U hU
    unfold polyBaseTransition at hU
    rcases List.mem_flatMap.mp hU with ⟨X, hX, hU⟩
    exact ItemDomainLists.baseTransition_open X ItemDomainLists.empty t U hU
  have hbaseLabel : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ polyBaseLabel A x → IsOpen U := by
    intro x U hU
    unfold polyBaseLabel at hU
    rcases List.mem_flatMap.mp hU with ⟨X, hX, hU⟩
    exact ItemDomainLists.baseLabel_open X ItemDomainLists.empty x U hU
  have hbaseUse : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ polyBaseUse A u → IsOpen U := by
    intro u U hU
    unfold polyBaseUse at hU
    rcases List.mem_flatMap.mp hU with ⟨X, hX, hU⟩
    exact ItemDomainLists.baseUse_open X ItemDomainLists.empty u U hU
  have hlabels : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ polyLabelLists A p x → IsOpen U := by
    intro x U hU
    unfold polyLabelLists at hU
    rcases List.mem_append.mp hU with hU | hband
    swap
    · obtain ⟨u, _, used⟩ := List.mem_flatMap.mp hband
      exact hbaseUse u U used
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_flatMap.mp hU with ⟨x', hx', hU⟩
      exact hbaseLabel x' U hU
    · rw [List.mem_singleton.mp hU]
      exact keptBall_open _ _
  have hpolyUses : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ polyUseLists A p u → IsOpen U := by
    intro u U hU
    unfold polyUseLists at hU
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_flatMap.mp hU with ⟨u', hu', hU⟩
      exact hbaseUse u' U hU
    · rw [List.mem_singleton.mp hU]
      exact keptBall_open _ _
  refine ⟨?_, ?_, ?_⟩
  · intro t U hU
    unfold polyTransitionLists at hU
    rcases List.mem_append.mp hU with hU | huses
    swap
    · obtain ⟨u, _, used⟩ := List.mem_flatMap.mp huses
      exact hbaseUse u U used
    rcases List.mem_append.mp hU with hU | hballs
    swap
    · rcases List.mem_cons.mp hballs with rfl | hleaf
      · exact keptBall_open _ _
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hleaf
        exact keptBall_open _ _
    rcases List.mem_append.mp hU with hprefix | hleaves
    · rcases List.mem_append.mp hprefix with hprefix | husePart
      · rcases List.mem_append.mp hprefix with htransitions | hlabels
        · rcases List.mem_flatMap.mp htransitions with ⟨t', ht', hU⟩
          exact hbaseTransition t' U hU
        · rcases List.mem_flatMap.mp hlabels with ⟨x, hx, hU⟩
          exact hbaseLabel x U hU
      · rcases List.mem_flatMap.mp husePart with ⟨u, hu, hU⟩
        exact hpolyUses u U hU
    · rcases List.mem_map.mp hleaves with ⟨x, hx, hEq⟩
      rw [← hEq]
      exact (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain_open
  · exact hlabels
  · exact hpolyUses

end Hilbert16.PacketCalculus
