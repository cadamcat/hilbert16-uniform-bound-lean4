import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Entering prefixes at repeated operands

The old answer may cover more than the demands of a given operand
occurrence. Its extra labels preserve every earlier receipt. Gathering
the finite demands of several occurrences preserves them as well.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:141–158,245–306,417–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {b : Space n} {R Q W : PacketRequest m n k b}

theorem _root_.Hilbert16.Blueprint.HeldEntryPrefixes.gatherInputs {α : Type} (controls base : PacketRequest m n k b)
    (need : α → PacketRequest m n k b) (readers : List α)
    (paid : ∀ i ∈ readers, HeldEntryPrefixes (controls.withItems base) (need i)) :
    HeldEntryPrefixes (controls.withItems base) (gatherDemands base need readers) := by
  induction readers with
  | nil => exact fun _ _ => ⟨fun _ h fresh => (fresh h).elim, fun _ h fresh => (fresh h).elim,
      fun _ h fresh => (fresh h).elim⟩
  | cons i rest ih =>
    exact (paid i List.mem_cons_self).joinInputs (ih fun j hj => paid j (List.mem_cons_of_mem _ hj))

#print axioms HeldEntryPrefixes.ofEarlier
#print axioms HeldEntryPrefixes.gatherInputs

end Hilbert16.CleanRoom.Series
