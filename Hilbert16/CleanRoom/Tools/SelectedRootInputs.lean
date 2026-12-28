import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.CleanRoom.Tools.RootInputPrefix
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # The root map of every selected replayed prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U U' V V' : Endpoint source} {s t : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- A selected replay with the same initial root map and the same
actual prefix input map retains the root map on its prefix fields. -/
theorem Earlier.selected_root_input (h : U.Earlier V) (g : U'.Earlier V')
    (first : U.SelectedFields U' s) (last : V.SelectedFields V' t)
    (root : HEq U'.input U.input) (map : HEq (U'.inputAt V' g) (U.inputAt V h)) :
    HEq V'.input V.input := by
  obtain ⟨B',H',rfl,_,_,_⟩ := first
  obtain ⟨C',G',rfl,_,_,_⟩ := last
  rw [g.root_input,h.root_input,eq_of_heq root,eq_of_heq map]

#print axioms Earlier.selected_root_input

end Hilbert16.CleanRoom.Endpoint
