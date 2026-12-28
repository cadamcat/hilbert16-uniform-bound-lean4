import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Through
/-! # Exact hits inherited through the earlier chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

variable {D E : Endpoint source}

/-- Composition of the original inputs at any earlier stage. -/
theorem Earlier.root_input (h : D.Earlier E) :
    E.input = D.input ∘ D.inputAt E h := h.input_eq

/-- An exact hit of an earlier stage preserves its exact original hit. -/
theorem Earlier.through_of_hit (h : D.Earlier E)
    (hit : ∀ a, D.inputAt E h (E.anchors.point a) = D.anchors.point (D.indexAt E h a))
    (through : D.history.Through) : E.history.Through := by
  intro a
  change E.input (E.anchors.point a) = A.point (E.index a)
  rw [h.root_input, h.index_eq, Function.comp_apply, Function.comp_apply, hit a]
  exact through _

end Endpoint

#print axioms Endpoint.Earlier.through_of_hit

end Hilbert16.CleanRoom
