import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.MixedExistence
/-!
# Rooms with state room to spare

A room whose state radius is below a third of the spec's state radius, and
whose parameter slack is at most half the parameter radius, leaves enough
room around its admitted states for passages computed by short steps of
bounded analytic maps.
-/

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

/-- A room with state room to spare and half the parameter radius. -/
structure RoomFit {S : MixedSpec} (M : MixedRoom S) : Prop where
  inRad : M.inRad < S.stateRadius / 3
  pSlack : 2 * M.pSlack ≤ S.parameterRadius

end Hilbert16.TerminalAnnuli
