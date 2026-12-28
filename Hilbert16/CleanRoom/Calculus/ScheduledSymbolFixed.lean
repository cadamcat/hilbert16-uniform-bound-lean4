import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFixedItems
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolGuard
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolReserve
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
/-! # The fixed zero items at a retained symbol

The symbol reservation includes zero labels also at the terminal
depth. The main band labels and all fixed background uses of the
owning tail are consequently available in that reservation.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:141–158,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem withZeros_refines_symbol (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (withZeros C R).Refines (withSymbolZeros C R) := by
  classical
  refine ⟨?_, subset_rfl, subset_rfl, fun _ mem => mem, le_rfl, fun _ => le_rfl, fun _ mem => mem,
    subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ mem => mem⟩
  intro l mem
  apply mem_withZeroLabels.mpr
  rcases Finset.mem_union.mp mem with old | zero
  · exact Or.inl old
  right
  change l ∈ fixedZeroLabels m at zero
  unfold fixedZeroLabels at zero
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp zero)
  obtain ⟨sign, _, used⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp used
  rfl

theorem prepared_symbol_items {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
    (paid : HeldPreparationItems (withZeros C R) Q) : HeldPreparationItems (withSymbolZeros C R) Q :=
  paid.monoEarlier (withZeros_refines_symbol C R) Finset.Subset.rfl

#print axioms withZeros_refines_symbol
#print axioms prepared_symbol_items

end Hilbert16.CleanRoom.Series
