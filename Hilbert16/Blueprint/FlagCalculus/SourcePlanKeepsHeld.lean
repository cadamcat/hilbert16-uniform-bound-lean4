import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The finite source plan keeps the held demands

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A preparation which keeps the whole guard keeps the items and entering
prefixes of the earlier request. -/
theorem PreparationKeepsHeld.of_heldDemandsKept (C : PacketCore Tag F n b)
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    (law : ∀ {L R}, HeldDemandsKept L R → HeldDemandsKept (prepare L) (prepare R)) :
    PreparationKeepsHeld C prepare :=
  fun _ kept => ⟨(law kept).items, (law kept).entries⟩

/-- The finite source plan lists the fixed zero items of its core. -/
theorem listsFixedZeros_buildInitialSourcePlan (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : ListsFixedZeros C (buildInitialSourcePlan C R).working :=
  ⟨fun _ fixed => Finset.mem_union_left _ (Finset.mem_union_right _ fixed),
    fun _ fixed => buildInitialSourcePlan_fixedZeroUse C R fixed⟩

/-- The finite source plan passes on the items and entering prefixes of every
held join. -/
theorem buildInitialSourcePlan_keepsHeld (C : PacketCore Tag F n b) :
    PreparationKeepsHeld C (fun R => (buildInitialSourcePlan C R).working) :=
  PreparationKeepsHeld.of_heldDemandsKept C (buildInitialSourcePlan_heldDemandsKept C)

#print axioms buildInitialSourcePlan_keepsHeld

end Hilbert16.Blueprint
