import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledHeldItems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # The fixed zero items of a held operand

Before forming an operand, include the zero labels on the bands and
their main and background uses. Every later extension of that operand
has already paid those items, even at its first held join.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:34–77,141–158,280–304,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {R Q O : PacketRequest m n k b}

theorem fixedItems_before (C : PacketCore Tag F n b) (same : R.SameBeforeCeiling Q) :
    (withZeros C R).SameBeforeCeiling (withZeros C Q) :=
  ⟨by simp only [withZeros, same.labels], same.retainedJoins, by simp only [withZeros, same.domainUses],
    same.derivatives, same.transitions, same.normalizations, same.jetOrder, same.taylorOrder,
    same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant, same.ordinary,
    same.ordinaryDomainRequirements⟩

theorem held_at_items (joins : R.retainedJoins = O.retainedJoins)
    (held : HeldDemandsKept (O.withItems R) Q) : HeldDemandsKept R Q := by
  have previous (j : Fin m) (hj : j ∈ R.retainedJoins) : j ∈ (O.withItems R).retainedJoins := joins ▸ hj
  exact ⟨fun some => held.words (joins ▸ some), ⟨fun j hj => held.items.labels j (previous j hj),
      fun j hj => held.items.uses j (previous j hj), fun j hj => held.items.normalizations j (previous j hj),
      fun j hj => held.items.transitions j (previous j hj), fun j hj => held.items.earlierTransitions j (previous j hj)⟩,
    fun j hj => held.entries j (previous j hj)⟩

#print axioms fixedItems_before
#print axioms held_at_items

end Hilbert16.CleanRoom.JointGrowth
